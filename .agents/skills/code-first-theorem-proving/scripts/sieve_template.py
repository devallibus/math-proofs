#!/usr/bin/env python3
"""Reusable zero-token Conjecture & Lemma Sieve harness.

Use BEFORE burning LLM tokens on proof attempts:
  1. Generate a diverse corpus (small exhaustive + adversarial families + random/regular).
  2. Evaluate a dictionary of 20-100 candidate lemmas/inequalities in ONE CPU pass.
  3. Print ONLY the undefeated lemmas (0 failures) and minimal tight witnesses.

Example:
  from sieve_template import run_batch_sieve
  run_batch_sieve(corpus, invariant_fn, candidate_lemmas)
"""
import time


def run_batch_sieve(corpus, invariant_fn, candidates, filter_fn=None, max_examples=3):
    """Evaluate all `candidates` (dict[str, fn(record)->bool]) on `corpus` in one pass."""
    t0 = time.time()
    records = []
    for name, obj in corpus:
        inv = invariant_fn(obj)
        rec = {"name": name, "obj": obj, "inv": inv}
        if filter_fn is None or filter_fn(rec):
            records.append(rec)
    t_inv = time.time() - t0
    print(f"[SIEVE] Evaluated {len(records)}/{len(corpus)} active instances in {t_inv:.2f}s")

    undefeated, refuted = [], []
    for label, pred in candidates.items():
        fails = []
        for rec in records:
            if not pred(rec):
                fails.append(rec["name"])
        if not fails:
            undefeated.append(label)
        else:
            refuted.append((len(fails), label, fails[:max_examples]))

    print(f"\n=== UNDEFEATED LEMMAS ({len(undefeated)}/{len(candidates)}) ===")
    for label in undefeated:
        print(f"  [PASS 0 fails] {label}")

    print(f"\n=== REFUTED LEMMAS ({len(refuted)}/{len(candidates)}) ===")
    for cnt, label, ex in sorted(refuted):
        print(f"  [FAIL {cnt:4d}] {label}  ex={ex}")

    return undefeated, refuted
