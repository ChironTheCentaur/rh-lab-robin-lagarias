/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: Robin's and Lagarias's Arithmetic Equivalences to the Riemann Hypothesis

Verbatim statements of `RiemannHypothesis.robin_criterion` and
`RiemannHypothesis.lagarias_criterion` from `google-deepmind/formal-conjectures`
(`FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`).
-/

@[expose] public section

open Real
open scoped ArithmeticFunction.sigma

namespace RiemannHypothesis

/-- **Robin's Criterion (1984):** RH is equivalent to `σ(n) < e^γ n log log n` for all `n > 5040`. -/
theorem robin_criterion :
    _root_.RiemannHypothesis ↔ ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n) := by
  sorry

/-- **Lagarias's Criterion (2002):** RH is equivalent to `σ(n) < H_n + e^(H_n) log H_n` for all `n > 1`. -/
theorem lagarias_criterion : _root_.RiemannHypothesis ↔
    ∀ n > 1, σ 1 n < harmonic n + exp (harmonic n) * log (harmonic n) := by
  sorry

end RiemannHypothesis
