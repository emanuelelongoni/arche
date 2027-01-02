import Arche.Lessons.Next.N3Finite.SharedE
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! Three rules and their periods. -/

namespace Arche.Lessons.Next.N3Finite.Memory

open Polynomial LongestSequence SharedE

theorem two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2

/-! ### Step 1: `u (k+4) = u (k+3) + u (k+2) + u (k+1) + u k` over two elements -/

def ruleA : Fin 4 → ZMod 2 := ![1, 1, 1, 1]

theorem polyA : rulePoly ruleA = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  simp [rulePoly, ruleA, Fin.sum_univ_succ]
  linear_combination (-X ^ 3 - X ^ 2 - X - 1) * two_eq_zero

/-- No root, and modulo `X ^ 2 + X + 1` the polynomial becomes `X + 1`. -/
theorem irreducibleA : Irreducible (rulePoly ruleA) := by
  refine irreducible_of (rulePoly_monic _) (Or.inl (rulePoly_natDegree _)) ?_ ?_ ?_
  · rw [polyA]; simp
  · rw [polyA]; simp; decide
  · rw [polyA]
    intro h
    refine not_dvd (r := X + 1) (by simpa using X_add_C_ne_zero (1 : ZMod 2)) (by compute_degree) ?_
    have e : (X + 1 : (ZMod 2)[X]) = (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) -
        (X ^ 2 + X + 1) * (X * (X - 1) + (X - 1) + 1) := by ring
    rw [e]
    exact dvd_sub h (dvd_mul_right _ _)

instance : Fact (Irreducible (rulePoly ruleA)) := ⟨irreducibleA⟩

theorem orderA : orderOf (AdjoinRoot.root (rulePoly ruleA)) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ (by
    simpa using root_pow_ne_one (c := ruleA) (m := 1) le_rfl (by norm_num))
  have h : AdjoinRoot.mk (rulePoly ruleA) (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) = 0 := by
    rw [← polyA]; exact AdjoinRoot.mk_self
  have e : (X ^ 5 - 1 : (ZMod 2)[X]) = (X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by ring
  have := congrArg (AdjoinRoot.mk (rulePoly ruleA)) e
  rw [map_mul, h, mul_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at this
  exact sub_eq_zero.1 this

theorem periodA {u : ℕ → ZMod 2} (hu : Follows ruleA u) (h0 : ∃ k, u k ≠ 0) : LeastPeriod u 5 :=
  orderA ▸ least_period (c := ruleA) (by decide) hu h0

/-! ### Step 2: `u (k+4) = u (k+1) + u k` over two elements -/

def ruleB : Fin 4 → ZMod 2 := ![1, 1, 0, 0]

theorem polyB : rulePoly ruleB = X ^ 4 + X + 1 := by
  simp [rulePoly, ruleB, Fin.sum_univ_succ]
  linear_combination (-X - 1) * two_eq_zero

theorem irreducibleB : Irreducible (rulePoly ruleB) := by
  refine irreducible_of (rulePoly_monic _) (Or.inl (rulePoly_natDegree _)) ?_ ?_ ?_
  · rw [polyB]; simp
  · rw [polyB]; simp; decide
  · rw [polyB]
    intro h
    refine not_dvd one_ne_zero (by simp) ?_
    have e : (1 : (ZMod 2)[X]) = (X ^ 4 + X + 1) - (X ^ 2 + X + 1) * (X * (X - 1)) := by
      linear_combination (-X) * two_eq_zero
    have := dvd_sub h (dvd_mul_right (X ^ 2 + X + 1 : (ZMod 2)[X]) (X * (X - 1)))
    rwa [← e] at this

instance : Fact (Irreducible (rulePoly ruleB)) := ⟨irreducibleB⟩

theorem orderB : orderOf (AdjoinRoot.root (rulePoly ruleB)) = 15 := by
  have h := order_dvd (c := ruleB) (by decide)
  rw [show Nat.card (ZMod 2) ^ 4 - 1 = 15 by simp] at h
  have h3 := root_pow_ne_one (c := ruleB) (m := 3) (by norm_num) (by norm_num)
  have h4 := root_pow ruleB
  have h5 : AdjoinRoot.root (rulePoly ruleB) ^ 5 ≠ 1 := by
    have h4' : AdjoinRoot.root (rulePoly ruleB) ^ 4 = 1 + AdjoinRoot.root (rulePoly ruleB) := by
      rw [h4, Fin.sum_univ_four]
      change (1 : ZMod 2) • _ ^ 0 + (1 : ZMod 2) • _ ^ 1 + (0 : ZMod 2) • _ ^ 2 +
        (0 : ZMod 2) • _ ^ 3 = _
      simp only [one_smul, zero_smul, pow_zero, pow_one, add_zero]
    intro e
    refine mk_ne_zero (c := ruleB) (g := X ^ 2 + X - 1) ?_ ?_ ?_
    · intro z
      have := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) z
      simp [coeff_X, coeff_one] at this
    · have : (X ^ 2 + X - 1 : (ZMod 2)[X]).natDegree ≤ 2 := by compute_degree
      omega
    · rw [map_sub, map_add, map_pow, AdjoinRoot.mk_X, map_one]
      linear_combination e - AdjoinRoot.root (rulePoly ruleB) * h4'
  have hd : orderOf (AdjoinRoot.root (rulePoly ruleB)) ∈ Nat.divisors 15 :=
    Nat.mem_divisors.2 ⟨h, by norm_num⟩
  rw [show Nat.divisors 15 = {1, 3, 5, 15} by decide] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with e | e | e | e
  · exact (h3 (orderOf_dvd_iff_pow_eq_one.1 (by rw [e]; norm_num))).elim
  · exact (h3 (orderOf_dvd_iff_pow_eq_one.1 (by rw [e]))).elim
  · exact (h5 (orderOf_dvd_iff_pow_eq_one.1 (by rw [e]))).elim
  · exact e

theorem periodB {u : ℕ → ZMod 2} (hu : Follows ruleB u) (h0 : ∃ k, u k ≠ 0) : LeastPeriod u 15 :=
  orderB ▸ least_period (c := ruleB) (by decide) hu h0

/-! ### Step 3: `u (k+3) = u (k+1) + 2 u k` over three elements -/

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

def ruleC : Fin 3 → ZMod 3 := ![2, 1, 0]

theorem polyC : rulePoly ruleC = X ^ 3 - X - 2 := by
  have : (C 2 : (ZMod 3)[X]) = 2 := rfl
  simp [rulePoly, ruleC, Fin.sum_univ_succ, this]
  ring

theorem irreducibleC : Irreducible (rulePoly ruleC) := by
  have hd := rulePoly_natDegree ruleC
  rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three (rulePoly_monic ruleC) (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have := (mem_roots'.1 hx).2
  rw [polyC, IsRoot.def] at this
  have e : eval x (X ^ 3 - X - 2 : (ZMod 3)[X]) = x ^ 3 - x - 2 := by simp
  rw [e] at this
  clear e hx hd
  revert x
  decide

instance : Fact (Irreducible (rulePoly ruleC)) := ⟨irreducibleC⟩

theorem three_eq_zero : (3 : AdjoinRoot (rulePoly ruleC)) = 0 := by
  have : AdjoinRoot.of (rulePoly ruleC) 3 = 0 := by
    rw [show (3 : ZMod 3) = 0 from rfl, map_zero]
  exact (map_ofNat (AdjoinRoot.of (rulePoly ruleC)) 3).symm.trans this

theorem cube : AdjoinRoot.root (rulePoly ruleC) ^ 3 = AdjoinRoot.root (rulePoly ruleC) + 2 := by
  have h : AdjoinRoot.mk (rulePoly ruleC) (X ^ 3 - X - 2) = 0 := by
    rw [← polyC]; exact AdjoinRoot.mk_self
  rw [map_sub, map_sub, map_pow, AdjoinRoot.mk_X, map_ofNat] at h
  linear_combination h

/-- `a ^ 9 = a + 1`, `a ^ 12 = a ^ 2 + 2`, `a ^ 13 = 2`. -/
theorem pow_thirteen : AdjoinRoot.root (rulePoly ruleC) ^ 13 = 2 := by
  have h := cube
  have t := three_eq_zero
  set a := AdjoinRoot.root (rulePoly ruleC)
  have h9 : a ^ 9 = a + 1 := by
    calc a ^ 9 = (a ^ 3) ^ 3 := by ring
      _ = (a + 2) ^ 3 := by rw [h]
      _ = a ^ 3 + 2 := by linear_combination (2 * a ^ 2 + 4 * a + 2) * t
      _ = a + 1 := by linear_combination h + t
  have h12 : a ^ 12 = a ^ 2 + 2 := by
    calc a ^ 12 = a ^ 9 * a ^ 3 := by ring
      _ = (a + 1) * (a + 2) := by rw [h9, h]
      _ = a ^ 2 + 2 := by linear_combination a * t
  calc a ^ 13 = a ^ 12 * a := by ring
    _ = a ^ 3 + 2 * a := by rw [h12]; ring
    _ = 2 := by linear_combination h + a * t

theorem orderC : orderOf (AdjoinRoot.root (rulePoly ruleC)) = 26 := by
  have h13 := pow_thirteen
  have h1 : AdjoinRoot.root (rulePoly ruleC) ^ 13 ≠ 1 := by
    rw [h13]
    intro e
    exact one_ne_zero (α := AdjoinRoot (rulePoly ruleC)) (by linear_combination e)
  have h2 := root_pow_ne_one (c := ruleC) (m := 2) (by norm_num) (by norm_num)
  have h26 : AdjoinRoot.root (rulePoly ruleC) ^ 26 = 1 := by
    rw [show 26 = 13 * 2 from rfl, pow_mul, h13]
    linear_combination three_eq_zero
  have hd : orderOf (AdjoinRoot.root (rulePoly ruleC)) ∈ Nat.divisors 26 :=
    Nat.mem_divisors.2 ⟨orderOf_dvd_of_pow_eq_one h26, by norm_num⟩
  rw [show Nat.divisors 26 = {1, 2, 13, 26} by decide] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with e | e | e | e
  · exact (h1 (orderOf_dvd_iff_pow_eq_one.1 (by rw [e]; norm_num))).elim
  · exact (h2 (orderOf_dvd_iff_pow_eq_one.1 (by rw [e]))).elim
  · exact (h1 (orderOf_dvd_iff_pow_eq_one.1 (by rw [e]))).elim
  · exact e

theorem shiftC {u : ℕ → ZMod 3} (hu : Follows ruleC u) (k : ℕ) : u (k + 13) = 2 * u k := by
  obtain ⟨l, hl, -⟩ := linear_form ruleC hu
  rw [hl, hl, pow_add, pow_thirteen]
  have e : AdjoinRoot.root (rulePoly ruleC) ^ k * 2 =
      (2 : ZMod 3) • AdjoinRoot.root (rulePoly ruleC) ^ k := by
    rw [Algebra.smul_def, mul_comm, map_ofNat]
  rw [e, map_smul, smul_eq_mul]

/-! ### Step 4: the zeros -/

theorem termsC {u : ℕ → ZMod 3} (hu : Follows ruleC u) (h0 : u 0 = 0) (h1 : u 1 = 0)
    (h2 : u 2 = 1) : List.ofFn (fun i : Fin 13 => u i) = [0,0,1,0,1,2,1,1,2,0,1,1,1] := by
  have r : ∀ k, u (k + 3) = 2 * u k + u (k + 1) := by
    intro k
    rw [hu k]
    simp [ruleC, Fin.sum_univ_succ]
  have h3 : u 3 = 0 := by rw [r 0, h0, h1]; decide
  have h4 : u 4 = 1 := by rw [r 1, h1, h2]; decide
  have h5 : u 5 = 2 := by rw [r 2, h2, h3]; decide
  have h6 : u 6 = 1 := by rw [r 3, h3, h4]; decide
  have h7 : u 7 = 1 := by rw [r 4, h4, h5]; decide
  have h8 : u 8 = 2 := by rw [r 5, h5, h6]; decide
  have h9 : u 9 = 0 := by rw [r 6, h6, h7]; decide
  have h10 : u 10 = 1 := by rw [r 7, h7, h8]; decide
  have h11 : u 11 = 1 := by rw [r 8, h8, h9]; decide
  have h12 : u 12 = 1 := by rw [r 9, h9, h10]; decide
  simp [List.ofFn_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem zerosC {u : ℕ → ZMod 3} (hu : Follows ruleC u) (h0 : u 0 = 0) (h1 : u 1 = 0)
    (h2 : u 2 = 1) (k : Fin 13) : u k = 0 ↔ k ∈ ({0, 1, 3, 9} : Finset (Fin 13)) := by
  have h : (fun i : Fin 13 => u i) = ![0,0,1,0,1,2,1,1,2,0,1,1,1] :=
    List.ofFn_injective ((termsC hu h0 h1 h2).trans (by decide))
  have e : u k = (![0,0,1,0,1,2,1,1,2,0,1,1,1] : Fin 13 → ZMod 3) k := congrFun h k
  rw [e]
  clear e h h0 h1 h2 hu
  revert k
  decide

/-- Each residue modulo `m` except `0` is exactly once a difference of two elements of `D`. -/
def EachOnce (m : ℕ) (D : Finset (ZMod m)) : Prop :=
  ∀ d : ZMod m, d ≠ 0 → ∃! p : ZMod m × ZMod m, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = d

theorem differences : EachOnce 13 {0, 1, 3, 9} := by
  unfold EachOnce
  have h : ∀ d : ZMod 13, d ≠ 0 → ((({0, 1, 3, 9} : Finset (ZMod 13)) ×ˢ {0, 1, 3, 9}).filter
      fun p => p.1 - p.2 = d).card = 1 := by decide
  intro d hd
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (h d hd)
  have mem : ∀ x : ZMod 13 × ZMod 13, (x.1 ∈ ({0, 1, 3, 9} : Finset (ZMod 13)) ∧
      x.2 ∈ ({0, 1, 3, 9} : Finset (ZMod 13)) ∧ x.1 - x.2 = d) ↔ x = p := by
    intro x
    rw [← Finset.mem_singleton (a := p), ← hp, Finset.mem_filter, Finset.mem_product, and_assoc]
  exact ⟨p, (mem p).2 rfl, fun y hy => (mem y).1 hy⟩

/-- The sequence `0,0,1,0,1,1,1` of the remark, continued with the period `7`. -/
def seven (k : ℕ) : ZMod 2 := [0,0,1,0,1,1,1].getD (k % 7) 0

theorem seven_period : LeastPeriod seven 7 := by
  refine ⟨⟨by norm_num, fun k => by simp [seven]⟩, ?_⟩
  rintro r ⟨hr, h⟩
  by_contra! hlt
  have : ∀ r < 7, 1 ≤ r → ∃ k < 7, seven (k + r) ≠ seven k := by decide
  obtain ⟨k, -, hk⟩ := this r hlt hr
  exact hk (h k)

theorem seven_differences : EachOnce 7 {0, 1, 3} := by
  unfold EachOnce ExistsUnique
  decide

/-- `x.fld.power.memory.solution`. -/
theorem memory :
    -- (a)
    (rulePoly ruleA = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 ∧
      Irreducible (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) ∧
      ∀ u : ℕ → ZMod 2, (∀ k, u (k + 4) = u (k + 3) + u (k + 2) + u (k + 1) + u k) →
        (∀ k, u (k + 5) = u k) ∧ ((∃ k, u k ≠ 0) → LeastPeriod u 5)) ∧
    -- (b)
    (∃ u : ℕ → ZMod 2, (∀ k, u (k + 4) = u (k + 1) + u k) ∧ LeastPeriod u 15) ∧
    -- (c) and (d)
    (∀ u : ℕ → ZMod 3, (∀ k, u (k + 3) = u (k + 1) + 2 * u k) → u 0 = 0 → u 1 = 0 → u 2 = 1 →
      LeastPeriod u 26 ∧ (∀ k, u (k + 13) = 2 * u k) ∧
      List.ofFn (fun i : Fin 13 => u i) = [0,0,1,0,1,2,1,1,2,0,1,1,1] ∧
      ∀ k : Fin 13, u k = 0 ↔ k ∈ ({0, 1, 3, 9} : Finset (Fin 13))) ∧
    EachOnce 13 {0, 1, 3, 9} ∧
    -- the remark on the period 7
    (LeastPeriod seven 7 ∧ (∀ k < 7, seven k = 0 ↔ k = 0 ∨ k = 1 ∨ k = 3) ∧
      EachOnce 7 {0, 1, 3}) := by
  refine ⟨⟨polyA, polyA ▸ irreducibleA, fun u hu => ?_⟩, ?_, fun u hu h0 h1 h2 => ?_, differences,
    seven_period, by decide, seven_differences⟩
  · have hf : Follows ruleA u := by
      intro k
      rw [hu k]
      simp [ruleA, Fin.sum_univ_succ]
      ring
    refine ⟨?_, periodA hf⟩
    by_cases h : ∃ k, u k ≠ 0
    · exact (periodA hf h).1.2
    · push Not at h
      intro k
      rw [h, h]
  · obtain ⟨u, hu, h⟩ := exists_nonzero ruleB
    refine ⟨u, fun k => ?_, periodB hu h⟩
    rw [hu k]
    simp [ruleB, Fin.sum_univ_succ, add_comm]
  · have hf : Follows ruleC u := by
      intro k
      rw [hu k]
      simp [ruleC, Fin.sum_univ_succ, add_comm]
    exact ⟨orderC ▸ least_period (c := ruleC) (by decide) hf ⟨2, by rw [h2]; decide⟩, shiftC hf,
      termsC hf h0 h1 h2, zerosC hf h0 h1 h2⟩

end Arche.Lessons.Next.N3Finite.Memory
