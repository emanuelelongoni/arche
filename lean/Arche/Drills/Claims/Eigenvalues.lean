import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/invariant.yaml` assert. -/

namespace Arche.Drills.Claims.Eigenvalues

open Polynomial

/-! ### Until it repeats -/

section Repeats

variable {p : ℕ} [Fact p.Prime]

/-- Assignment `until-it-repeats`, the introduction and part 2. If the determinant of `A` is not zero
modulo `p`, then some power `A ^ m` with `m ≥ 1` is the identity. -/
theorem some_power_eq_one (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : A.det ≠ 0) :
    ∃ m, 1 ≤ m ∧ A ^ m = 1 := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det A).2 h.isUnit
  exact ⟨orderOf u, orderOf_pos u, by
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]⟩

/-- A polynomial that the characteristic polynomial divides is zero at the matrix. -/
theorem aeval_eq_zero_of_dvd (A : Matrix (Fin 2) (Fin 2) (ZMod p)) {f : (ZMod p)[X]}
    (h : A.charpoly ∣ f) : aeval A f = 0 := by
  obtain ⟨g, rfl⟩ := h
  rw [map_mul, Matrix.aeval_self_charpoly, zero_mul]

/-- The number `0` is not a root of the characteristic polynomial if the determinant is not zero. -/
theorem root_ne_zero (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : A.det ≠ 0) {a : ZMod p}
    (ha : A.charpoly.IsRoot a) : a ≠ 0 := by
  rintro rfl
  apply h
  simpa [Matrix.charpoly_fin_two] using ha

/-- The three cases of part 3 are all cases: the characteristic polynomial has two different roots, or it is
`(X - a) ^ 2`, or it has no root. -/
theorem three_cases (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (∃ a b, a ≠ b ∧ A.charpoly.IsRoot a ∧ A.charpoly.IsRoot b) ∨
      (∃ a, A.charpoly = (X - C a) ^ 2) ∨ ∀ a, ¬A.charpoly.IsRoot a := by
  by_cases h : ∃ a, A.charpoly.IsRoot a
  · obtain ⟨a, ha⟩ := h
    have hf : A.charpoly = (X - C a) * (X - C (A.trace - a)) := by
      have e : a ^ 2 - A.trace * a + A.det = 0 := by
        simpa [Matrix.charpoly_fin_two] using ha
      rw [Matrix.charpoly_fin_two, show A.det = a * (A.trace - a) by linear_combination e]
      simp only [C_mul, C_sub]
      ring
    by_cases hab : a = A.trace - a
    · exact .inr (.inl ⟨a, by rw [hf, ← hab, sq]⟩)
    · exact .inl ⟨a, _, hab, ha, by simp [hf]⟩
  · exact .inr (.inr (not_exists.1 h))

/-- Assignment `until-it-repeats`, parts 3 and 4, two different roots: `A ^ (p - 1)` is the identity. -/
theorem pow_of_two_roots (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : A.det ≠ 0) {a b : ZMod p}
    (hab : a ≠ b) (ha : A.charpoly.IsRoot a) (hb : A.charpoly.IsRoot b) : A ^ (p - 1) = 1 := by
  have hc : IsCoprime (X - C a) (X - C b) := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit
  have hf : A.charpoly = (X - C a) * (X - C b) := by
    symm
    refine eq_of_monic_of_associated ((monic_X_sub_C a).mul (monic_X_sub_C b)) A.charpoly_monic ?_
    refine associated_of_dvd_of_natDegree_le (hc.mul_dvd (dvd_iff_isRoot.2 ha) (dvd_iff_isRoot.2 hb))
      A.charpoly_monic.ne_zero ?_
    rw [Matrix.charpoly_natDegree_eq_dim, natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)]
    simp
  have hd : ∀ {c : ZMod p}, A.charpoly.IsRoot c → X - C c ∣ X ^ (p - 1) - 1 := fun hr =>
    dvd_iff_isRoot.2 (by simp [ZMod.pow_card_sub_one_eq_one (root_ne_zero A h hr)])
  have := aeval_eq_zero_of_dvd A (hf ▸ hc.mul_dvd (hd ha) (hd hb))
  simpa [sub_eq_zero] using this

/-- Assignment `until-it-repeats`, parts 3 and 4, a double root: `A ^ (p * (p - 1))` is the identity. No basis
of eigenvectors is assumed. -/
theorem pow_of_double_root (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : A.det ≠ 0) {a : ZMod p}
    (ha : A.charpoly = (X - C a) ^ 2) : A ^ (p * (p - 1)) = 1 := by
  have ha0 : a ≠ 0 := root_ne_zero A h (by simp [ha])
  have h1 : A.charpoly ∣ X ^ p - C a := by
    have : (X - C a) ^ p = X ^ p - C a := by
      rw [sub_pow_char, ← C_pow, ZMod.pow_card]
    rw [ha, ← this]
    exact pow_dvd_pow _ (Fact.out : p.Prime).two_le
  have h2 : A ^ p = algebraMap (ZMod p) _ a := by
    simpa [sub_eq_zero] using aeval_eq_zero_of_dvd A h1
  rw [pow_mul, h2, ← map_pow, ZMod.pow_card_sub_one_eq_one ha0, map_one]

/-- Assignment `until-it-repeats`, part 3, no root modulo `p`: `A ^ (p ^ 2 - 1)` is the identity. -/
theorem pow_of_no_root (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : A.det ≠ 0)
    (hr : ∀ a, ¬A.charpoly.IsRoot a) : A ^ (p ^ 2 - 1) = 1 := by
  have hd : A.charpoly.natDegree = 2 := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hi : Irreducible A.charpoly :=
    irreducible_of_degree_le_three_of_not_isRoot (by simp [hd]) hr
  have h1 : A.charpoly ∣ X ^ p ^ 2 - X := by
    have := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := 2)).1 (by rw [hd])
    simpa using this
  have h2 : A ^ p ^ 2 = A := by simpa [sub_eq_zero] using aeval_eq_zero_of_dvd A h1
  have hp : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel (Nat.pos_of_neZero _)
  refine ((Matrix.isUnit_iff_isUnit_det A).2 h.isUnit).mul_right_cancel ?_
  rw [← pow_succ, hp, h2, one_mul]

/-- A step for part 4 that needs no larger field: if the characteristic polynomial has no root, then every
matrix `x I + y A` other than zero has a determinant that is not zero. -/
theorem combination_det_ne_zero (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hr : ∀ a, ¬A.charpoly.IsRoot a) (x y : ZMod p) (hxy : x ≠ 0 ∨ y ≠ 0) :
    (x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • A).det ≠ 0 := by
  intro h0
  have e : x ^ 2 + x * y * A.trace + y ^ 2 * A.det = 0 := by
    rw [← h0]
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]
    ring
  by_cases hy : y = 0
  · subst hy
    simp_all
  · apply hr (-x / y)
    simp only [Matrix.charpoly_fin_two, IsRoot.def, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_C]
    field_simp
    linear_combination e

end Repeats

/-- The matrix of part 1. -/
def fib (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 1, 1]

/-- The number `m` is the smallest one with `m ≥ 1` for which `A ^ m` is the identity. -/
def IsSmallest {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) : Prop :=
  IsLeast {m | 1 ≤ m ∧ A ^ m = 1} m

/-- To find the smallest `m` it is enough to try the numbers below it. -/
theorem isSmallest_of {p m : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (h1 : 1 ≤ m) (h2 : A ^ m = 1)
    (h3 : ∀ k < m, 1 ≤ k → A ^ k ≠ 1) : IsSmallest A m :=
  ⟨⟨h1, h2⟩, fun k hk => not_lt.1 fun hlt => h3 k hlt hk.1 hk.2⟩

/-- Assignment `until-it-repeats`, part 1 and its note. For the matrix with the rows `(0, 1)` and `(1, 1)`
the smallest `m` is `3` modulo `2`, `8` modulo `3`, `20` modulo `5`, `16` modulo `7` and `10` modulo
`11`. -/
theorem fib_smallest : IsSmallest (fib 2) 3 ∧ IsSmallest (fib 3) 8 ∧ IsSmallest (fib 5) 20 ∧
    IsSmallest (fib 7) 16 ∧ IsSmallest (fib 11) 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact isSmallest_of _ (by norm_num) (by decide +kernel) (by decide +kernel)

/-! ### Beads on a string -/

section Beads

open Real

/-- The matrix of size `n` with `1` beside the diagonal and `0` elsewhere. -/
def path (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

/-- The angle `k π / (n + 1)`. The index `k : Fin n` begins with `0` and stands for the number `k + 1`, so
that the numbers `1, …, n` are meant. -/
noncomputable def angle {n : ℕ} (k : Fin n) : ℝ := ((k : ℕ) + 1 : ℝ) * π / (n + 1)

/-- The vector with the entries `sin (k π j / (n + 1))` for `j = 1, …, n`. -/
noncomputable def swing {n : ℕ} (k : Fin n) : Fin n → ℝ := fun j => sin (angle k * ((j : ℕ) + 1))

theorem angle_pos {n : ℕ} (k : Fin n) : 0 < angle k := by
  unfold angle
  positivity

theorem angle_lt_pi {n : ℕ} (k : Fin n) : angle k < π := by
  have : ((k : ℕ) : ℝ) < n := by exact_mod_cast k.2
  rw [angle, div_lt_iff₀ (by positivity)]
  nlinarith [pi_pos]

/-- One row of the matrix times a list `f` that is zero at both walls: the sum of the two neighbours. -/
theorem path_row {n : ℕ} (f : ℕ → ℝ) (h0 : f 0 = 0) (h1 : f (n + 1) = 0) (i : Fin n) :
    (path n).mulVec (fun j => f (j + 1)) i = f i + f (i + 2) := by
  have hs : ∀ j : Fin n, path n i j * f (j + 1) =
      (if (j : ℕ) + 1 = i then f i else 0) + if (j : ℕ) = i + 1 then f (i + 2) else 0 := by
    intro j
    by_cases a : (j : ℕ) + 1 = i
    · have b : ¬(j : ℕ) = i + 1 := by omega
      simp [path, a, b]
    · by_cases b : (j : ℕ) = i + 1
      · have c : ¬(i : ℕ) + 1 + 1 = i := by omega
        simp [path, b, c]
      · have c : ¬(i : ℕ) + 1 = j := fun h => b h.symm
        simp [path, a, b, c]
  simp only [Matrix.mulVec, dotProduct, hs, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : (i : ℕ) = 0
    · simp [hi, h0]
    · rw [Finset.sum_eq_single ⟨i - 1, by omega⟩]
      · simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
      · intro j _ hj
        exact ite_eq_right fun h => hj (Fin.ext (by simp; omega))
      · simp
  · by_cases hi : (i : ℕ) + 1 = n
    · rw [show (i : ℕ) + 2 = n + 1 by omega, h1]
      simp
    · rw [Finset.sum_eq_single ⟨i + 1, by omega⟩]
      · simp
      · intro j _ hj
        exact ite_eq_right fun h => hj (Fin.ext h)
      · simp

/-- Assignment `beads-on-a-string`, parts 1 and 2. For `k = 1, …, n` the vector with the entries
`sin (k π j / (n + 1))` is not zero, and the matrix multiplies it by `2 cos (k π / (n + 1))`. -/
theorem swing_eigenvector {n : ℕ} (k : Fin n) :
    swing k ≠ 0 ∧ (path n).mulVec (swing k) = (2 * cos (angle k)) • swing k := by
  constructor
  · intro h
    have := congrFun h ⟨0, k.pos⟩
    simp only [swing, Nat.cast_zero, zero_add, mul_one, Pi.zero_apply] at this
    exact (sin_pos_of_pos_of_lt_pi (angle_pos k) (angle_lt_pi k)).ne' this
  · have h1 : sin (angle k * ((n + 1 : ℕ) : ℝ)) = 0 := by
      have : angle k * ((n + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * π := by
        unfold angle
        push_cast
        field_simp
      rw [this, sin_nat_mul_pi]
    ext i
    have := path_row (fun j => sin (angle k * (j : ℝ))) (by simp) h1 i
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at this
    change (path n).mulVec (fun j => sin (angle k * ((j : ℕ) + 1))) i = _
    rw [this, Pi.smul_apply, smul_eq_mul, swing,
      show angle k * (i : ℕ) = angle k * ((i : ℕ) + 1) - angle k by ring,
      show angle k * ((i : ℕ) + 2) = angle k * ((i : ℕ) + 1) + angle k by ring, sin_sub, sin_add]
    ring

/-- Assignment `beads-on-a-string`, part 3. The `n` numbers `2 cos (k π / (n + 1))` are different. -/
theorem eigenvalues_injective (n : ℕ) : Function.Injective fun k : Fin n => 2 * cos (angle k) := by
  intro k l h
  have h1 := injOn_cos ⟨(angle_pos k).le, (angle_lt_pi k).le⟩ ⟨(angle_pos l).le, (angle_lt_pi l).le⟩
    (mul_left_cancel₀ two_ne_zero h)
  unfold angle at h1
  field_simp at h1
  exact Fin.ext (by exact_mod_cast add_right_cancel h1)

/-- The `n` vectors are a basis: they are independent, and every vector is a combination of them. -/
theorem swings_basis (n : ℕ) : LinearIndependent ℝ (swing (n := n)) ∧
    Submodule.span ℝ (Set.range (swing (n := n))) = ⊤ := by
  have h : LinearIndependent ℝ (swing (n := n)) :=
    Module.End.eigenvectors_linearIndependent' (path n).mulVecLin (fun k => 2 * cos (angle k))
      (eigenvalues_injective n) _ fun k =>
        ⟨Module.End.mem_eigenspace_iff.2 (swing_eigenvector k).2, (swing_eigenvector k).1⟩
  exact ⟨h, h.span_eq_top_of_card_eq_finrank' (by simp)⟩

/-- Assignment `beads-on-a-string`, part 3. There are no other eigenvalues: a number `μ` belongs to a vector
other than zero exactly if it is one of the `n` numbers `2 cos (k π / (n + 1))`. -/
theorem eigenvalue_iff {n : ℕ} (μ : ℝ) :
    (∃ v : Fin n → ℝ, v ≠ 0 ∧ (path n).mulVec v = μ • v) ↔ ∃ k : Fin n, μ = 2 * cos (angle k) := by
  constructor
  · rintro ⟨v, hv, e⟩
    by_contra hne
    push Not at hne
    -- otherwise there are `n + 1` independent vectors
    have := Module.End.eigenvectors_linearIndependent' (path n).mulVecLin
      (fun o : Option (Fin n) => o.elim μ fun k => 2 * cos (angle k))
      (by
        rintro (_ | k) (_ | l) h
        · rfl
        · exact absurd h (hne l)
        · exact absurd h.symm (hne k)
        · exact congrArg some (eigenvalues_injective n h))
      (fun o => o.elim v swing)
      (by
        rintro (_ | k)
        · exact ⟨Module.End.mem_eigenspace_iff.2 e, hv⟩
        · exact ⟨Module.End.mem_eigenspace_iff.2 (swing_eigenvector k).2, (swing_eigenvector k).1⟩)
    simpa using this.fintype_card_le_finrank
  · rintro ⟨k, rfl⟩
    exact ⟨swing k, swing_eigenvector k⟩

/-- Assignment `beads-on-a-string`, part 3. Every eigenvector is a multiple of one of the `n` vectors, so
these are all pure swings. -/
theorem eigenvector_eq_smul {n : ℕ} (k : Fin n) (v : Fin n → ℝ)
    (e : (path n).mulVec v = (2 * cos (angle k)) • v) : ∃ c : ℝ, v = c • swing k := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    ((swings_basis n).2 ▸ Submodule.mem_top : v ∈ Submodule.span ℝ (Set.range swing))
  have h0 : ∑ l, (c l * (2 * cos (angle l) - 2 * cos (angle k))) • swing l = 0 := by
    have e' : (path n).mulVecLin (∑ l, c l • swing l) = (2 * cos (angle k)) • ∑ l, c l • swing l := e
    rw [map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e'
    rw [← e']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Matrix.mulVecLin_apply, (swing_eigenvector l).2, smul_smul, smul_smul, ← sub_smul]
    ring_nf
  have h1 := Fintype.linearIndependent_iff.1 (swings_basis n).1 _ h0
  refine ⟨c k, Finset.sum_eq_single k (fun l _ hl => ?_) (by simp)⟩
  have := (mul_eq_zero.1 (h1 l)).resolve_right
    (sub_ne_zero.2 fun h => hl (eigenvalues_injective n h))
  rw [this, zero_smul]

/-- Assignment `beads-on-a-string`, its note, `n = 2`: the eigenvalues are `1` and `-1`. -/
theorem eigenvalues_two (μ : ℝ) :
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (path 2).mulVec v = μ • v) ↔ μ = 1 ∨ μ = -1 := by
  have h0 : 2 * cos (angle (0 : Fin 2)) = 1 := by
    rw [show angle (0 : Fin 2) = π / 3 by norm_num [angle], cos_pi_div_three]
    norm_num
  have h1 : 2 * cos (angle (1 : Fin 2)) = -1 := by
    rw [show angle (1 : Fin 2) = π - π / 3 by norm_num [angle]; ring, cos_pi_sub, cos_pi_div_three]
    norm_num
  rw [eigenvalue_iff, Fin.exists_fin_two, h0, h1]

/-- Assignment `beads-on-a-string`, its note, `n = 3`: the eigenvalues are `0`, `√2` and `-√2`. -/
theorem eigenvalues_three (μ : ℝ) :
    (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ (path 3).mulVec v = μ • v) ↔ μ = 0 ∨ μ = √2 ∨ μ = -√2 := by
  have h0 : 2 * cos (angle (0 : Fin 3)) = √2 := by
    rw [show angle (0 : Fin 3) = π / 4 by norm_num [angle], cos_pi_div_four]
    ring
  have h1 : 2 * cos (angle (1 : Fin 3)) = 0 := by
    rw [show angle (1 : Fin 3) = π / 2 by norm_num [angle]; ring, cos_pi_div_two, mul_zero]
  have h2 : 2 * cos (angle (2 : Fin 3)) = -√2 := by
    rw [show angle (2 : Fin 3) = π - π / 4 by norm_num [angle]; ring, cos_pi_sub, cos_pi_div_four]
    ring
  rw [eigenvalue_iff, Fin.exists_fin_succ, Fin.exists_fin_two]
  change (μ = 2 * cos (angle (0 : Fin 3)) ∨ μ = 2 * cos (angle (1 : Fin 3)) ∨
    μ = 2 * cos (angle (2 : Fin 3))) ↔ _
  rw [h0, h1, h2]
  tauto

end Beads

end Arche.Drills.Claims.Eigenvalues
