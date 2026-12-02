module

public import Robin1984.Finite.FinitePacketProducts




/-!
## Provenance

- Classification: **Primarily project-original**.
- Mathematical source: Robin's 1984 analytic implication supplies the surrounding mathematical target.
- Formalization note: The exact coefficient normalization, explicit cutoff choices, and proof interfaces in this module are primarily project-authored.
- PROVENANCE-END
-/

/-!
# Bounded exact prime-product certificates

Each numeric block contains at most 1024 integers. The symbolic concatenation
lemma carries the complete prime product to the endpoint without re-running
one monolithic primality computation over the entire prefix.
-/

@[expose] public section

namespace Robin1984

def robinPrimeBlockProduct (start count : Nat) (f : Nat -> Nat) : Nat :=
  (Finset.range count).prod (fun i => if Nat.Prime (start + i) then f (start + i) else 1)

theorem robinPrimeBlockProduct_add (start a b : Nat) (f : Nat -> Nat) :
    robinPrimeBlockProduct start (a + b) f =
      robinPrimeBlockProduct start a f * robinPrimeBlockProduct (start + a) b f := by
  unfold robinPrimeBlockProduct
  rw [Finset.prod_range_add]
  simp only [Nat.add_assoc]

theorem robinPrimeBlockProduct_eq_primesLE (c : Nat) (f : Nat -> Nat) :
    robinPrimeBlockProduct 0 (c + 1) f = (Nat.primesLE c).prod f := by
  simp only [robinPrimeBlockProduct, Nat.primesLE_eq_filter_range, Finset.prod_filter,
    Nat.zero_add]

structure RobinPrimeProductBlock where
  start : Nat
  count : Nat
  numerator : Nat
  denominator : Nat
  baseProduct : Nat

/-- All primes ≤ 317 (since 318² = 101124 > 100000). -/
def robinSmallPrimes : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313, 317]

def robinPrimeTrialList (n : Nat) : List Nat -> Bool
  | [] => true
  | p :: ps =>
    if n < p * p then true
    else if n % p == 0 then false
    else robinPrimeTrialList n ps

def robinIsPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else robinPrimeTrialList n robinSmallPrimes

private theorem robinSmallPrimes_sorted : robinSmallPrimes.Pairwise (· < ·) := by
  decide

private theorem robinSmallPrimes_ge_two : ∀ p ∈ robinSmallPrimes, 2 ≤ p := by
  decide

private def hasTinyFactor (n : Nat) : Bool :=
  [2, 3, 5, 7, 11, 13, 17].any (fun p => p < n && n % p == 0)

private def smallPrimesCoveredAux : Nat → Bool
  | 0 => true
  | k + 1 =>
    ((k < 2) || (k ∈ robinSmallPrimes) || hasTinyFactor k) && smallPrimesCoveredAux k

private theorem smallPrimesCoveredAux_true : smallPrimesCoveredAux 318 = true := by
  decide +kernel

private theorem smallPrimesCoveredAux_mem {m d : Nat}
    (hm : smallPrimesCoveredAux m = true) (hd : d < m) :
    d < 2 ∨ d ∈ robinSmallPrimes ∨ hasTinyFactor d = true := by
  induction m with
  | zero => omega
  | succ k ih =>
    unfold smallPrimesCoveredAux at hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm
    by_cases hdk : d = k
    · subst hdk
      rcases hm.1 with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · exact ih hm.2 (by omega)

private theorem robinSmallPrimes_complete {d : Nat} (hd : d < 318) (hp : Nat.Prime d) :
    d ∈ robinSmallPrimes := by
  rcases smallPrimesCoveredAux_mem smallPrimesCoveredAux_true hd with hlt | hmem | hfac
  · have := hp.two_le; omega
  · exact hmem
  · unfold hasTinyFactor at hfac
    simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfac
    rcases hfac with ⟨p, hp_mem, hp_lt, hp_mod⟩
    have hp2 : 2 ≤ p := by rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hdvd : p ∣ d := Nat.dvd_of_mod_eq_zero hp_mod
    rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

private theorem robinPrimeTrialList_eq_true_iff (n : Nat) :
    ∀ {ps : List Nat}, ps.Pairwise (· < ·) →
      (robinPrimeTrialList n ps = true ↔ ∀ p ∈ ps, p * p ≤ n → ¬ (p ∣ n))
  | [], _ => by simp [robinPrimeTrialList]
  | p :: ps, hsort => by
    have hp_lt : ∀ q ∈ ps, p < q := (List.pairwise_cons.mp hsort).1
    have hps_sort : ps.Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    unfold robinPrimeTrialList
    by_cases hlt : n < p * p
    · rw [if_pos hlt]
      simp only [true_iff, List.mem_cons, forall_eq_or_imp]
      refine ⟨fun h => absurd h (Nat.not_le.mpr hlt), fun q hq hqle => ?_⟩
      have hpq : p < q := hp_lt q hq
      have hsq : p * p < q * q := Nat.mul_lt_mul_of_lt_of_lt hpq hpq
      omega
    · rw [if_neg hlt]
      have hple : p * p ≤ n := Nat.not_lt.mp hlt
      by_cases hdvd : n % p == 0
      · rw [if_pos hdvd]
        have hdiv : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd)
        simp only [Bool.false_eq_true, false_iff, not_forall]
        exact ⟨p, List.mem_cons_self, hple, fun h => h hdiv⟩
      · rw [if_neg hdvd]
        have hndiv : ¬ (p ∣ n) := fun h => hdvd (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
        rw [robinPrimeTrialList_eq_true_iff n hps_sort]
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨fun h => ⟨fun _ => hndiv, h⟩, fun h => h.2⟩

theorem robinIsPrimeBool_iff {n : Nat} (hn : n ≤ 100000) :
    robinIsPrimeBool n = true ↔ Nat.Prime n := by
  unfold robinIsPrimeBool
  by_cases h2 : n < 2
  · rw [if_pos h2]
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega
  · rw [if_neg h2, robinPrimeTrialList_eq_true_iff n robinSmallPrimes_sorted]
    have hn2 : 2 ≤ n := Nat.not_lt.mp h2
    constructor
    · intro h
      by_contra hnp
      have hmin_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hmin_sq : n.minFac * n.minFac ≤ n := by
        have := Nat.minFac_sq_le_self (by omega) hnp
        simpa [sq] using this
      have hmin_lt : n.minFac < 318 := by
        by_contra hge
        have h1 : 318 ≤ n.minFac := Nat.not_lt.mp hge
        have h2 : 318 * 318 ≤ n.minFac * n.minFac := Nat.mul_le_mul h1 h1
        omega
      have hmem : n.minFac ∈ robinSmallPrimes :=
        robinSmallPrimes_complete hmin_lt hmin_prime
      exact h n.minFac hmem hmin_sq (Nat.minFac_dvd n)
    · intro hp p hp_mem hpsq hdvd
      have hp2 : 2 ≤ p := robinSmallPrimes_ge_two p hp_mem
      have hlt_n : p < n := by
        have h1 : p < p * p := lt_mul_of_one_lt_right (by omega) (by omega)
        omega
      rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

def robinBlockTripleAux (start : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, num, den, base => (num, den, base)
  | k + 1, num, den, base =>
    let p := start + k
    if robinIsPrimeBool p then
      robinBlockTripleAux start k ((p * p - 1) * num) ((p * (p - 1)) * den) (p * base)
    else
      robinBlockTripleAux start k num den base

def robinBlockTriple (start count : Nat) : Nat × Nat × Nat :=
  robinBlockTripleAux start count 1 1 1

private theorem robinBlockTripleAux_eq (start : Nat) :
    ∀ (k num den base : Nat), start + k ≤ 100000 →
      robinBlockTripleAux start k num den base =
        (robinPrimeBlockProduct start k (fun p => p ^ 2 - 1) * num,
         robinPrimeBlockProduct start k (fun p => p * (p - 1)) * den,
         robinPrimeBlockProduct start k (fun p => p) * base)
  | 0, num, den, base, _ => by
    simp [robinBlockTripleAux, robinPrimeBlockProduct]
  | k + 1, num, den, base, hk => by
    unfold robinBlockTripleAux
    have hk_le : start + k ≤ 100000 := by omega
    have hprime_iff : robinIsPrimeBool (start + k) = true ↔ Nat.Prime (start + k) :=
      robinIsPrimeBool_iff hk_le
    by_cases h : robinIsPrimeBool (start + k) = true
    · rw [if_pos h, robinBlockTripleAux_eq start k _ _ _ hk_le]
      have hp : Nat.Prime (start + k) := hprime_iff.mp h
      simp only [robinPrimeBlockProduct, Finset.prod_range_succ, if_pos hp, sq, Nat.mul_assoc]
    · rw [if_neg h, robinBlockTripleAux_eq start k _ _ _ hk_le]
      have hnp : ¬ Nat.Prime (start + k) := fun hp => h (hprime_iff.mpr hp)
      simp only [robinPrimeBlockProduct, Finset.prod_range_succ, if_neg hnp, mul_one]

def RobinPrimeProductBlockChecks (b : RobinPrimeProductBlock) : Prop :=
  And (b.count <= 1024)
    (And (b.start + b.count <= 100000)
      (robinBlockTriple b.start b.count = (b.numerator, b.denominator, b.baseProduct)))

instance (b : RobinPrimeProductBlock) : Decidable (RobinPrimeProductBlockChecks b) :=
  inferInstanceAs (Decidable (And _ (And _ _)))

theorem RobinPrimeProductBlockChecks.numerator_eq {b : RobinPrimeProductBlock}
    (h : RobinPrimeProductBlockChecks b) :
    robinPrimeBlockProduct b.start b.count (fun p => p^2 - 1) = b.numerator := by
  have heq := (robinBlockTripleAux_eq b.start b.count 1 1 1 h.2.1).symm.trans h.2.2
  have hf := congrArg Prod.fst heq
  simpa only [mul_one] using hf

theorem RobinPrimeProductBlockChecks.denominator_eq {b : RobinPrimeProductBlock}
    (h : RobinPrimeProductBlockChecks b) :
    robinPrimeBlockProduct b.start b.count (fun p => p * (p - 1)) = b.denominator := by
  have heq := (robinBlockTripleAux_eq b.start b.count 1 1 1 h.2.1).symm.trans h.2.2
  have hf := congrArg (fun x => x.2.1) heq
  simpa only [mul_one] using hf

theorem RobinPrimeProductBlockChecks.baseProduct_eq {b : RobinPrimeProductBlock}
    (h : RobinPrimeProductBlockChecks b) :
    robinPrimeBlockProduct b.start b.count (fun p => p) = b.baseProduct := by
  have heq := (robinBlockTripleAux_eq b.start b.count 1 1 1 h.2.1).symm.trans h.2.2
  have hf := congrArg (fun x => x.2.2) heq
  simpa only [mul_one] using hf

def RobinPrimeBlocksCover (lo hi : Nat) : List RobinPrimeProductBlock -> Prop
  | [] => lo = hi
  | b :: bs => And (lo = b.start) (RobinPrimeBlocksCover (b.start + b.count) hi bs)

instance robinPrimeBlocksCoverDecidable (lo hi : Nat) (bs : List RobinPrimeProductBlock) :
    Decidable (RobinPrimeBlocksCover lo hi bs) :=
  match bs with
  | [] => inferInstanceAs (Decidable (lo = hi))
  | b :: tail => by
    letI := robinPrimeBlocksCoverDecidable (b.start + b.count) hi tail
    exact inferInstanceAs (Decidable (And _ _))

theorem RobinPrimeBlocksCover.product {lo hi : Nat} {bs : List RobinPrimeProductBlock}
    (hCover : RobinPrimeBlocksCover lo hi bs)
    (f : Nat -> Nat) (v : RobinPrimeProductBlock -> Nat)
    (hValues : forall b, Membership.mem bs b -> robinPrimeBlockProduct b.start b.count f = v b) :
    robinPrimeBlockProduct 0 hi f = robinPrimeBlockProduct 0 lo f * (bs.map v).prod := by
  induction bs generalizing lo with
  | nil =>
    change lo = hi at hCover
    subst lo
    simp
  | cons b tail ih =>
    change And (lo = b.start) (RobinPrimeBlocksCover (b.start + b.count) hi tail) at hCover
    have hTail := ih hCover.2 (fun c hc => hValues c (List.mem_cons_of_mem b hc))
    have hFirst := hValues b (by simp)
    rw [hTail, robinPrimeBlockProduct_add, Nat.zero_add, hFirst]
    rw [hCover.1]
    simp only [List.map_cons, List.prod_cons]
    exact mul_assoc _ _ _

theorem RobinPrimeBlocksCover.prime_prefix {c : Nat} {bs : List RobinPrimeProductBlock}
    (hCover : RobinPrimeBlocksCover 0 (c + 1) bs)
    (f : Nat -> Nat) (v : RobinPrimeProductBlock -> Nat)
    (hValues : forall b, Membership.mem bs b -> robinPrimeBlockProduct b.start b.count f = v b) :
    (Nat.primesLE c).prod f = (bs.map v).prod := by
  have h := hCover.product f v hValues
  rw [robinPrimeBlockProduct_eq_primesLE] at h
  simpa only [robinPrimeBlockProduct, Finset.range_zero, Finset.prod_empty, one_mul] using h

theorem robinBoxProduct_cons (c : Nat) (cuts : List Nat) (f : Prod Nat Nat -> Nat) :
    robinBoxProduct (c :: cuts) f = (Nat.primesLE c).prod (fun p => f (p, 1)) *
      robinBoxProduct cuts (fun v => f (v.1, v.2 + 1)) := by
  simp [robinBoxProduct, Finset.prod_range_succ', Nat.add_assoc, mul_comm]

end Robin1984
