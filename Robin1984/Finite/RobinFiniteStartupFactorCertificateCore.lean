module

public import Robin1984.Arithmetic.Definitions




/-!
## Provenance

- Classification: **Primarily project-original**.
- Mathematical source: Robin (1984) supplies the exceptional cutoff and finite proof obligation.
- Formalization note: The rational certificate formats, interval partition, tangent argument, and exact startup verification are primarily project-authored.
- PROVENANCE-END
-/

/-!
# Sound factor certificates for finite Robin startup arithmetic

A row records a prime-power factorization.  Pairwise coprimality is checked
against the complete remaining product, so multiplicativity of `sigma` proves
the represented divisor sum with no divisor enumeration.
-/

@[expose] public section

namespace Robin1984

abbrev StartupPrimePower := Prod Nat Nat

def startupFactorProduct : List StartupPrimePower -> Nat
  | [] => 1
  | pa :: tail => pa.1 ^ pa.2 * startupFactorProduct tail

def startupFactorSigma : List StartupPrimePower -> Nat
  | [] => 1
  | pa :: tail =>
      (Finset.range (pa.2 + 1)).sum (fun exponent => pa.1 ^ exponent) *
        startupFactorSigma tail

def StartupFactorsValid : List StartupPrimePower -> Prop
  | [] => True
  | pa :: tail =>
      And pa.1.Prime
        (And (Nat.Coprime (pa.1 ^ pa.2) (startupFactorProduct tail))
          (StartupFactorsValid tail))

theorem sigmaOneNat_startupFactorProduct_eq_startupFactorSigma
    (factors : List StartupPrimePower)
    (hValid : StartupFactorsValid factors) :
    Robin1984.Core.sigmaOneNat (startupFactorProduct factors) =
      startupFactorSigma factors := by
  induction factors with
  | nil =>
      simp [startupFactorProduct, startupFactorSigma,
        Robin1984.Core.sigmaOneNat,
        ArithmeticFunction.sigma_one]
  | cons pa tail ih =>
      have hp : pa.1.Prime := hValid.1
      have hCoprime :
          Nat.Coprime (pa.1 ^ pa.2) (startupFactorProduct tail) :=
        hValid.2.1
      have hTailValid : StartupFactorsValid tail := hValid.2.2
      have hTail := ih hTailValid
      unfold startupFactorProduct startupFactorSigma
      unfold Robin1984.Core.sigmaOneNat at hTail
      unfold Robin1984.Core.sigmaOneNat
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        hCoprime]
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
      rw [hTail]

def StartupFactorRowsValid
    (first : Nat) : List (List StartupPrimePower) -> Prop
  | [] => True
  | factors :: rows =>
      And (StartupFactorsValid factors)
        (And (startupFactorProduct factors = first)
          (And (35 * startupFactorSigma factors <= 127 * first)
            (StartupFactorRowsValid (first + 1) rows)))

theorem sigmaOneNat_le_127_div_35_of_startupFactorRowsValid
    {first n : Nat} {rows : List (List StartupPrimePower)}
    (hRows : StartupFactorRowsValid first rows)
    (hLower : first <= n) (hUpper : n < first + rows.length) :
    35 * Robin1984.Core.sigmaOneNat n <= 127 * n := by
  induction rows generalizing first n with
  | nil => simp at hUpper; omega
  | cons factors tail ih =>
      by_cases hEq : n = first
      case pos =>
        subst n
        have hSigma :=
          sigmaOneNat_startupFactorProduct_eq_startupFactorSigma
            factors hRows.1
        rw [hRows.2.1] at hSigma
        rw [hSigma]
        exact hRows.2.2.1
      case neg =>
        apply ih hRows.2.2.2
        . omega
        . simp only [List.length_cons] at hUpper
          omega



/-- All primes ≤ 89 (since 90² = 8100 > 8000). -/
def startupSmallPrimes : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

def startupPrimeTrialList (n : Nat) : List Nat → Bool
  | [] => true
  | p :: ps =>
    if n < p * p then true
    else if n % p == 0 then false
    else startupPrimeTrialList n ps

def startupIsPrimeBool (n : Nat) : Bool :=
  (2 ≤ n) && (n ≤ 8000) && startupPrimeTrialList n startupSmallPrimes

private def startupHasTinyFactor (n : Nat) : Bool :=
  [2, 3, 5, 7].any (fun p => p < n && n % p == 0)

private def startupSmallCoveredAux : Nat → Bool
  | 0 => true
  | k + 1 => ((k < 2) || (k ∈ startupSmallPrimes) || startupHasTinyFactor k) && startupSmallCoveredAux k

private theorem startupSmallCoveredAux_true : startupSmallCoveredAux 90 = true := by
  decide +kernel

private theorem startupSmallPrimes_sorted : startupSmallPrimes.Pairwise (· < ·) := by
  decide

private theorem startupSmallCoveredAux_mem {m d : Nat}
    (hm : startupSmallCoveredAux m = true) (hd : d < m) :
    d < 2 ∨ d ∈ startupSmallPrimes ∨ startupHasTinyFactor d = true := by
  induction m with
  | zero => omega
  | succ k ih =>
    unfold startupSmallCoveredAux at hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm
    by_cases hdk : d = k
    · subst hdk
      rcases hm.1 with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · exact ih hm.2 (by omega)

private theorem startupSmallPrimes_complete {d : Nat} (hd : d < 90) (hp : Nat.Prime d) :
    d ∈ startupSmallPrimes := by
  rcases startupSmallCoveredAux_mem startupSmallCoveredAux_true hd with hlt | hmem | hfac
  · have := hp.two_le; omega
  · exact hmem
  · unfold startupHasTinyFactor at hfac
    simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfac
    rcases hfac with ⟨p, hp_mem, hp_lt, hp_mod⟩
    have hp2 : 2 ≤ p := by rcases hp_mem with rfl | rfl | rfl | rfl <;> omega
    have hdvd : p ∣ d := Nat.dvd_of_mod_eq_zero hp_mod
    rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

private theorem startupPrimeTrialList_sound (n : Nat) :
    ∀ {ps : List Nat}, ps.Pairwise (· < ·) → startupPrimeTrialList n ps = true →
      ∀ p ∈ ps, p * p ≤ n → ¬ (p ∣ n)
  | [], _, _, _, hmem, _ => nomatch hmem
  | p :: ps, hsort, htrue, q, hmem, hqle => by
    have hp_lt : ∀ r ∈ ps, p < r := (List.pairwise_cons.mp hsort).1
    have hps_sort : ps.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    unfold startupPrimeTrialList at htrue
    by_cases hlt : n < p * p
    · rcases List.mem_cons.mp hmem with rfl | hq
      · omega
      · have hpq : p < q := hp_lt q hq
        have hsq : p * p < q * q := Nat.mul_lt_mul_of_lt_of_lt hpq hpq
        omega
    · rw [if_neg hlt] at htrue
      by_cases hdvd : n % p == 0
      · rw [if_pos hdvd] at htrue
        exact absurd htrue (by decide)
      · rw [if_neg hdvd] at htrue
        rcases List.mem_cons.mp hmem with rfl | hq
        · exact fun h => hdvd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
        · exact startupPrimeTrialList_sound n hps_sort htrue q hq hqle

private theorem startupIsPrimeBool_sound {n : Nat} (h : startupIsPrimeBool n = true) :
    Nat.Prime n := by
  unfold startupIsPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hn2, hnle⟩, htrial⟩
  have hno := startupPrimeTrialList_sound n startupSmallPrimes_sorted htrial
  by_contra hnp
  have hmin_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hmin_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmin_lt : n.minFac < 90 := by
    by_contra hge
    have h1 : 90 ≤ n.minFac := Nat.not_lt.mp hge
    have h2 : 90 * 90 ≤ n.minFac * n.minFac := Nat.mul_le_mul h1 h1
    omega
  exact hno n.minFac (startupSmallPrimes_complete hmin_lt hmin_prime) hmin_sq (Nat.minFac_dvd n)

def startupPrimePowSum (p : Nat) : Nat → Nat
  | 0 => 1
  | a + 1 => startupPrimePowSum p a + p ^ (a + 1)

private theorem startupPrimePowSum_eq (p : Nat) :
    ∀ a : Nat, startupPrimePowSum p a = (Finset.range (a + 1)).sum (fun e => p ^ e)
  | 0 => by simp [startupPrimePowSum]
  | a + 1 => by
    rw [startupPrimePowSum, startupPrimePowSum_eq p a, ← Finset.sum_range_succ]

def startupFactorSigmaFast : List StartupPrimePower → Nat
  | [] => 1
  | pa :: tail => startupPrimePowSum pa.1 pa.2 * startupFactorSigmaFast tail

private theorem startupFactorSigmaFast_eq :
    ∀ factors : List StartupPrimePower, startupFactorSigmaFast factors = startupFactorSigma factors
  | [] => rfl
  | pa :: tail => by
    unfold startupFactorSigmaFast startupFactorSigma
    rw [startupPrimePowSum_eq, startupFactorSigmaFast_eq tail]

def startupFactorsValidBool : List StartupPrimePower → Bool
  | [] => true
  | pa :: tail =>
    startupIsPrimeBool pa.1 &&
      (Nat.gcd (pa.1 ^ pa.2) (startupFactorProduct tail) == 1) &&
      startupFactorsValidBool tail

private theorem startupFactorsValid_of_bool :
    ∀ {factors : List StartupPrimePower},
      startupFactorsValidBool factors = true → StartupFactorsValid factors
  | [], _ => trivial
  | pa :: tail, h => by
    unfold startupFactorsValidBool at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨startupIsPrimeBool_sound h.1.1, h.1.2, startupFactorsValid_of_bool h.2⟩

def startupFactorRowsValidBool (first : Nat) : List (List StartupPrimePower) → Bool
  | [] => true
  | factors :: rows =>
    startupFactorsValidBool factors &&
      (startupFactorProduct factors == first) &&
      (35 * startupFactorSigmaFast factors ≤ 127 * first) &&
      startupFactorRowsValidBool (first + 1) rows

theorem startupFactorRowsValid_of_bool :
    ∀ {first : Nat} {rows : List (List StartupPrimePower)},
      startupFactorRowsValidBool first rows = true → StartupFactorRowsValid first rows
  | _, [], _ => trivial
  | first, factors :: rows, h => by
    unfold startupFactorRowsValidBool at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨startupFactorsValid_of_bool h.1.1.1, h.1.1.2, ?_, startupFactorRowsValid_of_bool h.2⟩
    rw [← startupFactorSigmaFast_eq]
    exact h.1.2

end Robin1984
