/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream RH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import FCRobinLagarias
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Unconditional Robin and Lagarias Inequalities via `openai/math` RH

Applies `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` (`openai/math` @
`0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache 2.0, un-peer-reviewed) to `robin_criterion` and `lagarias_criterion`.
-/

namespace LeanClassics.FCRH

open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff

namespace RiemannHypothesis

/-- **Robin's inequality** (`∀ n > 5040, σ(n) < e^γ n log log n`), via `openai/math` RH. -/
theorem robin_criterion_rhs {n : ℕ} (hn : n > 5040) :
    σ 1 n < exp eulerMascheroniConstant * n * log (log n) :=
  robin_criterion.mp OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis n hn

/-- **Lagarias's inequality** (`∀ n > 1, σ(n) < H_n + e^{H_n} log H_n`), via `openai/math` RH. -/
theorem lagarias_criterion_rhs {n : ℕ} (hn : 1 < n) :
    σ 1 n < harmonic n + exp (harmonic n) * log (harmonic n) :=
  lagarias_criterion.mp OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis n hn

end RiemannHypothesis

end LeanClassics.FCRH
