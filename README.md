# Robin's and Lagarias' criteria for the Riemann hypothesis in Lean 4, formal-conjectures' exact statements

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-11-27 (Palomar packaging updated 2026-12-09).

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

`google-deepmind/formal-conjectures` `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (commit `9097e2f9`,
unchanged at `ea8e3e19`; category research solved, proof `sorry`), token for token:

```lean
theorem robin_criterion :
    RiemannHypothesis ↔ ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)
```

and `lagarias_criterion`: `RH ↔ ∀ n > 1, σ 1 n < H n + exp (H n) · log (H n)`, strict, as formal-conjectures states it
(`FCRobinLagarias/Lagarias.lean`). Lean names: `LeanClassics.FCRH.RiemannHypothesis.robin_criterion` and
`LeanClassics.FCRH.RiemannHypothesis.lagarias_criterion` (re-exported in `Palomar/Solution.lean` as
`RiemannHypothesis.robin_criterion` and `RiemannHypothesis.lagarias_criterion`). `RiemannHypothesis` is Mathlib's.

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

The import closure of the two results plus the Palomar entrypoints and axiom audit (`264` `.lean` files, `86,070` lines):
`Robin1984/` (`kimihiro64/Robin1984`) and `PrimeNumberTheoremAnd/` (a subset of `PrimeNumberTheoremAnd`), both Apache-2.0,
ported to Lean v4.35.0. Some modules in those subsets contain `sorry` in declarations that the two results do not use;
the axiom audit below shows that the proved results do not depend on them.

**Build dependencies (exact `lakefile.toml` / `lake-manifest.json` at this revision):**
Only `mathlib` (pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`) and `LeanArchitect` (pinned at
`9f3bb53916b9d6fa05b7777389e1844f82b1c9a6`), together with their standard transitive Lake dependencies recorded in
`lake-manifest.json`, are fetched at build time. There is no `LeanCert` dependency in this revision.

**Historical provenance:** The initial standalone v0.1.0 snapshot (`dc12df6aaf` of this repository) was originally
extracted from historical `rh-lab` monorepo commit `57d9b7452bbc61154dc8d00a3f839fa0d360ad0a`; subsequent commits in this
repository packaged the proofs for Palomar Registry (`Palomar/Challenge.lean`, `Palomar/Solution.lean`,
`Palomar/comparator.json`, `Palomar/formalization.yaml`) and removed unused dependencies and intentionally failing
negative-control files.

## Verify it

At this submitted revision:

```
python3 check.py
```

It verifies every file listed in `MANIFEST.sha256` against the shipped bytes, runs `lake exe cache get` and
`lake build` (every module in the build closure), and runs `lake env lean AxiomAudit.lean`:

* `AxiomAudit.lean`: 2 `#print axioms` lines matching `AUDIT.txt`. PASS requires every listed declaration to report only
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and the set of reported names to equal the set listed.
* `MANIFEST.sha256`: every shipped Lean source, audit, and Lake manifest/toolchain file hashes to the committed bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS.

### Historical negative-control & statement-fidelity checks

The earlier planted-`sorry` test (`PlantedSorry.lean`), negative-control mutation suite (`controls/FCRobinPlant.lean`,
`controls/FCLagariasPlant.lean`), and standalone fidelity script (`controls/fc_criteria_fidelity.py` against
`controls/fc_pin/RiemannHypothesisEquivalents@9097e2f9.lean`) were executed at the historical pre-Palomar standalone
v0.1.0 commit `dc12df6aaf` of this repository. Those intentionally failing Lean control files were removed when packaging
this repository for Palomar Registry so the submitted tree contains no planted `sorry` or broken control modules; in this
revision, statement comparison against the challenge declarations is mechanically checked via `Palomar/comparator.json`
and `Palomar/Challenge.lean`.
