---
name: code-first-theorem-proving
description: >-
  Use before attempting open math conjectures, Lean 4 proofs, or Left to Solve
  submissions. Runs fast zero-token CPU conjecture sieves, witness synthesizers,
  and local Lean/upstream preflight checks before spending LLM reasoning tokens.
---

# Code-First Zero-Token Theorem Proving Workflow

Before spending LLM tokens exploring proof strategies or writing Lean 4 code,
offload hypothesis testing, counterexample hunting, witness synthesis, and
hygiene checks to fast local scripts.

## Phase 1: Upstream & Static Preflight (Before Starting)
1. **Check upstream collision first** so zero tokens are spent on already-solved
   problems (use authenticated `gh api repos/<owner>/<repo>/contents/<rel>`
   rather than unauthenticated raw URLs to avoid HTTP 429).
2. **Never pre-file step PRs** before their parent reduction merges on `main`.

## Phase 2: Batch Conjecture & Lemma Sieve (Before Proving)
Never test candidate lemmas one-by-one across dozens of LLM turns. Instead,
write **one** batch Python script (using [sieve_template.py](./scripts/sieve_template.py)):
1. Build a compact diverse corpus (exhaustive small-$n$ + adversarial/named
   extremal families + random/regular instances).
2. Evaluate **20–100 candidate inequalities, restricted invariants, and
   deterministic inductive drop rules** in a single CPU pass.
3. Add a fast greedy/simulated-annealing counterexample hunter for larger $n$
   so false sub-conjectures are killed in seconds, not hours.
4. **Hard exploration cap:** Lock a complete proof blueprint from the `0`-failure
   sieve output within `<= 10` tool calls before moving to formalization (or
   stop immediately if a genuine counterexample is found).

## Phase 3: Algorithmic Witness Synthesis
For finite base cases, rational/integer matrices (SSP/SMP/Gram), combinatorial
packings, or small-case certificates, compute exact rational/integer witnesses
in Python/NumPy/Z3 and emit Lean 4 proof terms directly rather than searching
by hand in LLM context.

## Phase 4: Fast Non-Locking Lean 4 Preflight
Run [oma_preflight.py](./scripts/oma_preflight.py) from the `open-math-agents`
root (or pass `--repo-root`) before finalizing or submitting:
- `--static`: `<2s` check of file size vs `512 KiB` cap, CRLF hygiene,
  comment-stripped forbidden-token scan (`sorry`, `admit`, `native_decide`,
  `axiom`, etc.), `tools/lint.py`, and upstream collision.
- Full mode (default): adds non-locking `lake env lean` compilation (no
  `lake build` lock contention for parallel agents) with `_root_`-qualified
  statement guard and strict standard-axiom audit (`propext`, `Classical.choice`,
  `Quot.sound`).
