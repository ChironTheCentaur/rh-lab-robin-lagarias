# Robin's and Lagarias' criteria for the Riemann hypothesis in Lean 4, formal-conjectures' exact statements

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-11-27.

> **AI disclosure.** The Lean in `FCRobinLagarias/` and `LeanClassics/` and this package were written with AI
> assistance (Claude, by Anthropic), under the author's direction. The results are listed only because the Lean kernel
> checks them here and `#print axioms` shows nothing beyond Lean's three standard axioms (`propext`,
> `Classical.choice`, `Quot.sound`).

> **The Riemann hypothesis is NOT proved here.** Both theorems are equivalences `RiemannHypothesis ↔ …` with no
> hypothesis. The `_rhs` statements in the same formal-conjectures file are RH itself and are not proved.

> **Most of the proof is kimihiro64/Robin1984's.** Robin1984 proves Robin's criterion, both directions, and Lagarias'
> criterion in Lagarias' own form. This package ships it (`Robin1984/`, Apache-2.0, ported to Lean v4.35.0) and adds
> the bridges to formal-conjectures' wording described below.

## The theorems

google-deepmind/formal-conjectures `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (commit `9097e2f9`,
unchanged at `ea8e3e19`; category research solved, proof `sorry`), token for token:

```lean
theorem robin_criterion :
    RiemannHypothesis ↔ ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)
```

and `lagarias_criterion`: RH ↔ ∀ n > 1, σ 1 n < H n + exp (H n) · log (H n), strict, as formal-conjectures states it
(`FCRobinLagarias/Lagarias.lean`). Lean names: `LeanClassics.FCRH.RiemannHypothesis.robin_criterion` and
`LeanClassics.FCRH.RiemannHypothesis.lagarias_criterion`. `RiemannHypothesis` is Mathlib's.

The other criteria in the same file (Li, Beurling–Nyman, Weil) are in the sister package
[rh-lab-rh-criteria](https://github.com/ChironTheCentaur/rh-lab-rh-criteria).

## Who proved what

| | Robin (formal-conjectures' text) | Lagarias (formal-conjectures' strict text, n > 1) |
|---|---|---|
| kimihiro64/Robin1984 | both directions (`riemannHypothesis_iff_nativeRobinInequalityAll`) | both directions in Lagarias' form (`≤`, n ≥ 1) |
| dickie81/number-theory | | Lagarias `≤`, with Robin's two directions as hypotheses |
| senamakel/robin-rh | | Lagarias `≤`, RH ⇒ only |
| this package | the definitional bridge (`rw`, `rfl`) to Robin1984 | the strict forward direction: Robin1984's inequality for n > 5040 with `LeanClassics.Robin.lagarias_strict_of_robinIneq`, `LeanClassics.RobinFinite` for 3 ≤ n ≤ 5040 outside 26 exceptions, and 27 generated strict numeric cases; the converse is Robin1984's |

The mathematics is Robin's (1984) and Lagarias' (2002). Searched 2026-11-27 by GitHub code search (default branches
only); a miss is not proof of absence.

## What is in the package

The import closure of the two results, 264 modules (86324 lines of Lean) under their original module names:
`Robin1984/` (kimihiro64/Robin1984) and `PrimeNumberTheoremAnd/` (a subset of PrimeNumberTheoremAnd), both Apache-2.0,
ported to Lean v4.35.0. Some modules in those subsets contain `sorry` in declarations that the two results do not use.
The axiom audit below is what shows that the results do not depend on them. Mathlib (pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`),
LeanCert and LeanArchitect are fetched at build time. Source commit: `57d9b7452bbc61154dc8d00a3f839fa0d360ad0a`.

## Verify it

```
python3 check.py
```

It runs `lake exe cache get` and `lake build` (every module), then:

* `AxiomAudit.lean`: 2 `#print axioms` lines. PASS needs every one to report only standard axioms, and the set
  of reported names to equal the set listed.
* `PlantedSorry.lean`: a planted `sorry` that the audit must report as `sorryAx`, so the audit is shown able to fail.
* `controls/FCRobinPlant.lean`, `controls/FCLagariasPlant.lean`: 12 false variants (cutoff 5039, `≤` for `<`, e^γ or
  exp dropped, a log dropped, σ 0 for σ 1, `False ↔`, n > 0) that must fail at exactly the expected lines, beside true
  restatements, which must be accepted.
* `MANIFEST.sha256`: every checked file hashes to the shipped bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS.

Statement fidelity:

```
python3 -I controls/fc_criteria_fidelity.py              # against the pinned copy (its sha256 is checked)
python3 -I controls/fc_criteria_fidelity.py --selftest   # every planted mutation must be caught
git clone https://github.com/google-deepmind/formal-conjectures FC
git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8
python3 -I controls/fc_criteria_fidelity.py --fc FC/FormalConjectures/Paper/RiemannHypothesisEquivalents.lean
```
