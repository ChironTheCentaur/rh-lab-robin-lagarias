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
public import FCRobinLagarias.Robin
public import FCRobinLagarias.Lagarias

/-!
# Solution: Robin's and Lagarias's Arithmetic Equivalences to the Riemann Hypothesis
-/

@[expose] public section

open Real
open scoped ArithmeticFunction.sigma

namespace RiemannHypothesis

theorem robin_criterion :
    _root_.RiemannHypothesis ↔ ∀ n > 5040, σ 1 n < (exp eulerMascheroniConstant) * n * log (log n) :=
  LeanClassics.FCRH.RiemannHypothesis.robin_criterion

theorem lagarias_criterion : _root_.RiemannHypothesis ↔
    ∀ n > 1, σ 1 n < harmonic n + exp (harmonic n) * log (harmonic n) :=
  LeanClassics.FCRH.RiemannHypothesis.lagarias_criterion

end RiemannHypothesis
