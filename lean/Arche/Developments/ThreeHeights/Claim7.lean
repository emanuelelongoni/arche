import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.ThreeHeights.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.dual.basis.three-heights`: the dual vectors of the
binomial polynomials are the repeated differences at 0.
-/

open Polynomial Module

/-- The polynomial `c_k = x (x - 1) ... (x - k + 1) / k!`. -/
noncomputable def c (k : ℕ) : ℝ[X] :=
  C ((k.factorial : ℝ)⁻¹) * ∏ i ∈ Finset.range k, (X - C (i : ℝ))

/-- The linear map `D` that sends `p` to `p(x + 1) - p(x)`. Its power `D ^ k` is `D` done `k`
times. -/
noncomputable def D : ℝ[X] →ₗ[ℝ] ℝ[X] := taylor 1 - LinearMap.id

theorem D_apply (p : ℝ[X]) : D p = p.comp (X + 1) - p := by
  simp [D, taylor_apply]

theorem eval_D (p : ℝ[X]) (x : ℝ) : (D p).eval x = p.eval (x + 1) - p.eval x := by
  simp [D_apply, eval_comp]

theorem eval_c (k : ℕ) (x : ℝ) :
    (c k).eval x = (∏ i ∈ Finset.range k, (x - i)) / k.factorial := by
  simp [c, eval_prod, div_eq_inv_mul]

theorem c_zero : c 0 = 1 := by simp [c]

/-- `D` is 0 on constants. -/
theorem D_C (a : ℝ) : D (C a) = 0 := by simp [D_apply]

/-- `D` walks down the list. -/
theorem D_c_succ (k : ℕ) : D (c (k + 1)) = c k := by
  refine Polynomial.funext fun x => ?_
  rw [eval_D, eval_c, eval_c, eval_c, Finset.prod_range_succ', Finset.prod_range_succ]
  have h : ∀ i ∈ Finset.range k, x + 1 - ((i + 1 : ℕ) : ℝ) = x - i := fun i _ => by
    push_cast; ring
  rw [Finset.prod_congr rfl h, Nat.factorial_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- At 0 all members except the first are 0. -/
theorem eval_zero_c_succ (k : ℕ) : (c (k + 1)).eval 0 = 0 := by
  rw [eval_c, Finset.prod_range_succ']
  simp

/-- At a whole number `m ≥ 0` the value of `c_k` is the number of ways to choose `k` out of `m`. -/
theorem eval_c_nat (m : ℕ) : ∀ k : ℕ, (c k).eval (m : ℝ) = m.choose k := by
  induction m with
  | zero =>
    rintro (_ | k)
    · simp [c_zero]
    · simp [eval_zero_c_succ]
  | succ m ih =>
    rintro (_ | k)
    · simp [c_zero]
    · have h := eval_D (c (k + 1)) m
      rw [D_c_succ, ih, ih] at h
      rw [Nat.choose_succ_succ]
      push_cast
      linear_combination -h

/-- The repeated differences of the `c_k` at 0 are 1 and 0. -/
theorem eval_zero_pow_D_c (j : ℕ) : ∀ k : ℕ, ((D ^ j) (c k)).eval 0 = if k = j then 1 else 0 := by
  induction j with
  | zero =>
    rintro (_ | k)
    · simp [c_zero]
    · simp [eval_zero_c_succ]
  | succ j ih =>
    rintro (_ | k)
    · rw [pow_succ, mul_apply_eq_comp, c_zero, ← C_1, D_C]
      simp
    · rw [pow_succ, mul_apply_eq_comp, D_c_succ, ih]
      simp

/-- A difference has a smaller degree. -/
theorem natDegree_D_le {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d + 1) : (D p).natDegree ≤ d := by
  by_cases h0 : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0, D_C]
    simp
  · have hne : p ≠ 0 := by
      rintro rfl
      simp at h0
    have ht : D p = taylor 1 p - p := by simp [D]
    have hn : (taylor 1 p) ≠ 0 := fun h => h0 (by rw [← natDegree_taylor p 1, h, natDegree_zero])
    have hd : (taylor 1 p).degree = p.degree := by
      rw [degree_eq_natDegree hn, degree_eq_natDegree hne, natDegree_taylor]
    have hlt := degree_sub_lt_left hd hn (by rw [leadingCoeff_taylor])
    rw [← ht, hd] at hlt
    by_cases hz : D p = 0
    · simp [hz]
    · have := natDegree_lt_natDegree hz hlt
      omega

/-- Two polynomials with the same difference and the same value at 0 are equal. -/
theorem eq_of_D_eq {p q : ℝ[X]} (hd : D p = D q) (h0 : p.eval 0 = q.eval 0) : p = q := by
  refine eq_of_infinite_eval_eq p q
    (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℝ)) Nat.cast_injective
      fun n => ?_)
  change p.eval (n : ℝ) = q.eval (n : ℝ)
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h1 := eval_D p n
    have h2 := eval_D q n
    rw [hd] at h1
    push_cast
    linear_combination h2 - h1 + ih

/-- The coordinates of `p` with respect to the `c_k` are its repeated differences at 0. -/
theorem eq_sum_c (d : ℕ) : ∀ p : ℝ[X], p.natDegree ≤ d →
    p = ∑ k ∈ Finset.range (d + 1), ((D ^ k) p).eval 0 • c k := by
  induction d with
  | zero =>
    intro p hp
    obtain ⟨a, rfl⟩ : ∃ a, p = C a := ⟨_, eq_C_of_natDegree_le_zero hp⟩
    simp [c_zero, smul_eq_C_mul]
  | succ d ih =>
    intro p hp
    apply eq_of_D_eq
    · rw [map_sum, Finset.sum_range_succ', map_smul, c_zero, ← C_1, D_C, smul_zero, add_zero]
      simp only [map_smul, D_c_succ, pow_succ, mul_apply_eq_comp]
      exact ih _ (natDegree_D_le hp)
    · rw [Finset.sum_range_succ', eval_add, eval_finsetSum]
      simp [eval_zero_c_succ, c_zero]

theorem natDegree_c_le (k : ℕ) : (c k).natDegree ≤ k := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp only [natDegree_X_sub_C]
  simp

/-- `c_k` lies in the space of the polynomials of degree at most `n` if `k ≤ n`. -/
theorem c_mem {n : ℕ} (k : Fin (n + 1)) : c k ∈ degreeLE ℝ n :=
  mem_degreeLE.2 (natDegree_le_iff_degree_le.1 ((natDegree_c_le k).trans (by omega)))

/-- `c_0, ..., c_n` as a basis of the polynomials of degree at most `n`; the coordinates are the
repeated differences at 0. -/
noncomputable def basis (n : ℕ) : Basis (Fin (n + 1)) ℝ (degreeLE ℝ n) :=
  Basis.ofEquivFun
    { toFun := fun p k => ((D ^ (k : ℕ)) p.1).eval 0
      invFun := fun a => ∑ k, a k • ⟨c k, c_mem k⟩
      map_add' := fun p q => by
        ext k
        simp
      map_smul' := fun a p => by
        ext k
        simp
      left_inv := fun p => by
        refine Subtype.ext ?_
        have h := eq_sum_c n p.1 (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 p.2))
        rw [← Fin.sum_univ_eq_sum_range (fun k => ((D ^ k) p.1).eval 0 • c k)] at h
        simpa using h.symm
      right_inv := fun a => by
        ext j
        simp [eval_finsetSum, eval_zero_pow_D_c, Fin.val_inj] }

/-- A real number that is a whole number. -/
def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = z

/-- If `p` has whole values at all whole numbers `m ≥ 0`, then so has every repeated
difference. -/
theorem whole_pow_D (k : ℕ) : ∀ p : ℝ[X], (∀ m : ℕ, Whole (p.eval (m : ℝ))) →
    ∀ m : ℕ, Whole (((D ^ k) p).eval (m : ℝ)) := by
  induction k with
  | zero => intro p hp m; simpa using hp m
  | succ k ih =>
    intro p hp
    rw [pow_succ]
    refine ih (D p) fun m => ?_
    obtain ⟨y, hy⟩ := hp (m + 1)
    obtain ⟨z, hz⟩ := hp m
    refine ⟨y - z, ?_⟩
    rw [eval_D, hz]
    push_cast at hy ⊢
    rw [hy]

/-- Whole values at all `m ≥ 0`, and whole coordinates, are the same condition. -/
theorem whole_iff (p : ℝ[X]) :
    (∀ m : ℕ, Whole (p.eval (m : ℝ))) ↔ ∀ k : ℕ, Whole (((D ^ k) p).eval 0) := by
  constructor
  · intro h k
    simpa using whole_pow_D k p h 0
  · intro h m
    choose z hz using h
    refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), z k * (m.choose k : ℤ), ?_⟩
    conv_lhs => rw [eq_sum_c p.natDegree p le_rfl]
    rw [eval_finsetSum]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [eval_smul, eval_c_nat, hz, smul_eq_mul]

/-- The claim `m7`. -/
theorem certificate :
    -- what `c_k` and `D` are
    (∀ (k : ℕ) (x : ℝ), (c k).eval x = (∏ i ∈ Finset.range k, (x - i)) / k.factorial) ∧
    (∀ m k : ℕ, (c k).eval (m : ℝ) = m.choose k) ∧
    (∀ p : ℝ[X], D p = p.comp (X + 1) - p) ∧
    -- `D` walks down the list
    (∀ k : ℕ, 1 ≤ k → D (c k) = c (k - 1)) ∧ D (c 0) = 0 ∧
    -- `c_0, ..., c_n` are a basis of the polynomials of degree at most `n`, with the dual vectors
    -- `p ↦ (D^k p)(0)`
    (∀ n : ℕ, ∃ b : Basis (Fin (n + 1)) ℝ (degreeLE ℝ n),
      (∀ k, (b k : ℝ[X]) = c k) ∧ ∀ k p, b.coord k p = ((D ^ (k : ℕ)) (p : ℝ[X])).eval 0) ∧
    -- the cubes and their sums
    (X ^ 3 : ℝ[X]) = c 1 + 6 * c 2 + 6 * c 3 ∧
    (∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 3 = (m * (m + 1) / 2) ^ 2) ∧
    -- whole values at all whole numbers `m ≥ 0` mean whole coordinates
    (∀ p : ℝ[X], (∀ m : ℕ, Whole (p.eval (m : ℝ))) ↔ ∀ k : ℕ, Whole (((D ^ k) p).eval 0)) ∧
    -- `c_2` has whole values there, but not only whole coefficients
    (∀ m : ℕ, Whole ((c 2).eval (m : ℝ))) ∧ ¬ ∀ i : ℕ, Whole ((c 2).coeff i) := by
  refine ⟨eval_c, eval_c_nat, D_apply, fun k hk => ?_, ?_, fun n => ⟨basis n, fun k => ?_,
    fun k p => ?_⟩, ?_, fun m => ?_, whole_iff, fun m => ⟨m.choose 2, by simp [eval_c_nat]⟩,
    fun h => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact D_c_succ k
  · rw [c_zero, ← C_1, D_C]
  · rw [basis, Basis.coe_ofEquivFun]
    simp [Pi.single_apply]
  · simp [basis]
  · refine Polynomial.funext fun x => ?_
    simp only [eval_add, eval_mul, eval_c, eval_pow, eval_X, eval_ofNat, Finset.prod_range_succ,
      Finset.prod_range_zero, Nat.factorial]
    push_cast
    ring
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  · obtain ⟨z, hz⟩ := h 2
    have h2 : c 2 = C (1 / 2) * X ^ 2 - C (1 / 2) * X := by
      refine Polynomial.funext fun x => ?_
      simp only [eval_c, eval_sub, eval_mul, eval_C, eval_pow, eval_X, Finset.prod_range_succ,
        Finset.prod_range_zero, Nat.factorial]
      push_cast
      ring
    have h3 : (c 2).coeff 2 = 1 / 2 := by
      rw [h2]
      simp
    rw [h3] at hz
    have h4 : (1 : ℤ) = 2 * z := by
      have : (1 : ℝ) = 2 * z := by linarith
      exact_mod_cast this
    omega

end Arche.Developments.ThreeHeights.Claim7
