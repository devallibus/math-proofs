#!/usr/bin/env python3
"""Zero-token fast preflight checker for Left to Solve (open-math-agents).

Checks in one command (without `lake build` lock contention):
  1. Upstream `main` collision check via authenticated `gh api .../contents/<rel>` (--offline skips)
  2. Official `tools/lint.py` static gate + 512 KiB cap + forbidden-token & CRLF scan
  3. Fast `lake env lean` kernel check with `_root_` statement guard & `#print axioms` audit
     (--static skips Lean compilation for <2s instant hygiene check)

Usage (run from open-math-agents root, or pass --repo-root):
  python oma_preflight.py proofs/<id>.lean [--repo-root PATH] [--static] [--offline]
"""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path

FC = Path.home() / ".oma" / "fc"
LAKE_EXE = str(Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake"))
UPSTREAM = "lefttosolve2/open-math-agents"

FORBIDDEN_RE = re.compile(
    r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|partial|lcProof|debug_sorry|Lean\.ofReduceBool|Lean\.trustCompiler)\b"
)
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(s: str) -> str:
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(s[i])
        i += 1
    return "".join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("rel_file", help="Path relative to open-math-agents root (e.g. proofs/foo.lean)")
    ap.add_argument("--repo-root", default=".", help="Path to open-math-agents checkout (default: cwd)")
    ap.add_argument("--static", action="store_true", help="Run lint + hygiene + upstream check only (skip Lean compile)")
    ap.add_argument("--offline", action="store_true", help="Skip GitHub upstream collision check")
    args = ap.parse_args()

    root = Path(args.repo_root).resolve()
    rel = args.rel_file.replace("\\", "/")
    fp = root / rel
    if not fp.exists():
        print(f"FAIL: file not found: {fp}")
        sys.exit(1)

    raw = fp.read_bytes()
    text = raw.decode("utf-8", errors="replace")
    lines = text.splitlines()
    sha = hashlib.sha256(raw).hexdigest()
    crlf = raw.count(b"\r\n")
    kib = len(raw) / 1024.0
    print(f"[FILE] {rel} | {len(raw):,} bytes ({kib:.2f} KiB) | {len(lines):,} lines | crlf={crlf} | sha256={sha[:16]}...")

    ok = True
    code = strip_lean_comments(text)
    hits = sorted(set(FORBIDDEN_RE.findall(code)))
    if hits:
        print(f"[FAIL] Forbidden tokens in code: {hits}")
        ok = False
    else:
        print("[PASS] Zero forbidden tokens in code")

    lp = subprocess.run(
        [sys.executable, "-I", "-X", "utf8", str(root / "tools" / "lint.py"), rel, "data/catalog.json"],
        cwd=str(root), capture_output=True, text=True, encoding="utf-8", errors="replace"
    )
    try:
        lint = json.loads(lp.stdout)
    except Exception:
        print(f"[FAIL] lint.py unparseable output: {lp.stdout} {lp.stderr}")
        sys.exit(1)
    if lp.returncode != 0 or not lint.get("ok"):
        print(f"[FAIL] lint.py: {lint.get('errors')}")
        ok = False
    else:
        print(f"[PASS] lint.py: type={lint.get('type')} target={lint.get('target')} imports={lint.get('imports')}")

    if not args.offline:
        up = subprocess.run(
            ["gh", "api", f"repos/{UPSTREAM}/contents/{rel}", "--jq", ".sha"],
            capture_output=True, text=True
        )
        if up.returncode != 0 and "404" in (up.stdout + up.stderr):
            print(f"[PASS] Upstream main clear ({rel} not on main)")
        elif up.returncode == 0:
            print(f"[WARN] {rel} ALREADY EXISTS ON UPSTREAM MAIN (sha={up.stdout.strip()[:12]})")
        else:
            print(f"[WARN] Upstream check skipped/error: {(up.stderr or up.stdout).strip()[:120]}")

    if not args.static and ok:
        thm = lint["theorem"]
        target = lint["target"]
        guard = f"\nexample : _root_.{target} := _root_.{thm}\n#print axioms {thm}\n"
        if lint.get("type") == "reduction":
            guard = f"\n#print axioms {thm}\n"
        fd, tmp_name = tempfile.mkstemp(prefix="Preflight_", suffix=".lean", dir=str(FC))
        os.close(fd)
        tmp_path = Path(tmp_name)
        try:
            tmp_path.write_text(text + guard, encoding="utf-8")
            env = os.environ.copy()
            env["PATH"] = f"{Path.home() / '.elan' / 'bin'}{os.pathsep}{env.get('PATH', '')}"
            p = subprocess.run([LAKE_EXE, "env", "lean", tmp_path.name], cwd=str(FC), env=env,
                               capture_output=True, text=True, encoding="utf-8", errors="replace")
            if p.returncode != 0:
                print(f"[FAIL] Lean kernel check failed (rc={p.returncode}):\n{(p.stdout + p.stderr)[:2000]}")
                ok = False
            else:
                m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", p.stdout)
                axioms = {a.strip() for a in m.group(1).split(",") if a.strip()} if m else set()
                extra = axioms - STD_AXIOMS
                if extra:
                    print(f"[FAIL] Non-standard axioms: {sorted(extra)}")
                    ok = False
                else:
                    print(f"[PASS] Lean kernel accepted | axioms={sorted(axioms)}")
        finally:
            tmp_path.unlink(missing_ok=True)

    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
