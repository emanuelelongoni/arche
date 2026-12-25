import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! Certificates for claims on the page of `lin.exterior.determinant`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.DeterminantPageC

open MeasureTheory

/-- `lin.exterior.determinant#neighbours`: the map `x ↦ Ax` of `ℝⁿ` multiplies the volume of every
set by `|det A|`; the determinant of an upper or lower triangular matrix is the product of its
diagonal; `det (I + I)` is not `det I + det I` for 2 by 2 real matrices; the matrix `(1/10) I` of
size 100 has the determinant `10⁻¹⁰⁰` and the inverse `10 I`. -/
theorem neighbours :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (X : Set (Fin n → ℝ)),
      volume ((fun x => A.mulVec x) '' X) = ENNReal.ofReal |A.det| * volume X) ∧
    (∀ {R : Type*} [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      ((∀ i j, j < i → A i j = 0) ∨ (∀ i j, i < j → A i j = 0)) → A.det = ∏ i, A i i) ∧
    ((1 + 1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det + (1 : Matrix (Fin 2) (Fin 2) ℝ).det) ∧
    (((1 / 10 : ℝ) • (1 : Matrix (Fin 100) (Fin 100) ℝ)).det = (10 : ℝ) ^ (-100 : ℤ) ∧
      ((1 / 10 : ℝ) • (1 : Matrix (Fin 100) (Fin 100) ℝ)) * ((10 : ℝ) • 1) = 1 ∧
      ((10 : ℝ) • (1 : Matrix (Fin 100) (Fin 100) ℝ)) * ((1 / 10 : ℝ) • 1) = 1) := by
  refine ⟨fun n A X => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := Measure.addHaar_image_linearMap (volume : Measure (Fin n → ℝ)) A.mulVecLin X
    rw [Matrix.det_mulVecLin] at h
    exact h
  · rintro R _ n A (h | h)
    · exact Matrix.det_of_isUpperTriangular fun i j hij => h i j hij
    · exact Matrix.det_of_isLowerTriangular A fun i j hij => h i j hij
  · rw [Matrix.det_fin_two]
    norm_num [Matrix.add_apply]
  · rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, one_div, inv_pow, zpow_neg]
    norm_cast
  · rw [smul_mul_smul_comm, mul_one]
    norm_num
  · rw [smul_mul_smul_comm, mul_one]
    norm_num

/-- Two sides `u`, `v` of a triangle with three equal sides `s` satisfy
`|u₀v₁ - u₁v₀| / 2 = (√3 / 4) s²`. -/
theorem equal_sides_area (u v : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (hu : ‖u‖ = s) (hv : ‖v‖ = s) (huv : ‖u - v‖ = s) :
    |u 0 * v 1 - u 1 * v 0| / 2 = √3 / 4 * s ^ 2 := by
  have h₁ := EuclideanSpace.real_norm_sq_eq u
  have h₂ := EuclideanSpace.real_norm_sq_eq v
  have h₃ := EuclideanSpace.real_norm_sq_eq (u - v)
  simp only [hu, hv, huv, Fin.sum_univ_two, PiLp.sub_apply] at h₁ h₂ h₃
  have hd : u 0 * v 0 + u 1 * v 1 = s ^ 2 / 2 := by linarith
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : |u 0 * v 1 - u 1 * v 0| = √3 / 2 * s ^ 2 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    calc (u 0 * v 1 - u 1 * v 0) ^ 2
        = (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) - (u 0 * v 0 + u 1 * v 1) ^ 2 := by ring
      _ = 3 / 4 * s ^ 4 := by rw [← h₁, ← h₂, hd]; ring
      _ = (√3 / 2 * s ^ 2) ^ 2 := by rw [mul_pow, div_pow, h3]; ring
  rw [key]
  ring

/-- `lin.exterior.determinant#lattice-triangle`: for corners `P`, `Q`, `R` with integer coordinates
half of `|ad - bc|` is half of an integer, where `(a, b) = Q - P` and `(c, d) = R - P`; no three
such points have three equal distances `s > 0`; and a triangle with three equal sides `s` has
`|ad - bc| / 2 = (√3 / 4) s²`. -/
theorem lattice_triangle :
    (∀ P Q R : EuclideanSpace ℝ (Fin 2),
      (∀ i, ∃ z : ℤ, P i = z) → (∀ i, ∃ z : ℤ, Q i = z) → (∀ i, ∃ z : ℤ, R i = z) →
      ∃ m : ℤ, |(Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)| / 2 = (m : ℝ) / 2) ∧
    (¬ ∃ (P Q R : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      (∀ i, ∃ z : ℤ, P i = z) ∧ (∀ i, ∃ z : ℤ, Q i = z) ∧ (∀ i, ∃ z : ℤ, R i = z) ∧
      0 < s ∧ dist P Q = s ∧ dist Q R = s ∧ dist R P = s) ∧
    (∀ (u v : EuclideanSpace ℝ (Fin 2)) (s : ℝ), ‖u‖ = s → ‖v‖ = s → ‖u - v‖ = s →
      |u 0 * v 1 - u 1 * v 0| / 2 = √3 / 4 * s ^ 2) := by
  have half : ∀ P Q R : EuclideanSpace ℝ (Fin 2),
      (∀ i, ∃ z : ℤ, P i = z) → (∀ i, ∃ z : ℤ, Q i = z) → (∀ i, ∃ z : ℤ, R i = z) →
      ∃ m : ℤ, |(Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)| / 2 = (m : ℝ) / 2 := by
    intro P Q R hP hQ hR
    choose p hp using hP
    choose q hq using hQ
    choose r hr using hR
    refine ⟨|(q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)|, ?_⟩
    simp only [hp, hq, hr]
    push_cast
    rfl
  refine ⟨half, ?_, equal_sides_area⟩
  rintro ⟨P, Q, R, s, hP, hQ, hR, hs, h₁, h₂, h₃⟩
  obtain ⟨m, hm⟩ := half P Q R hP hQ hR
  have hu : ‖Q - P‖ = s := by rw [← dist_eq_norm, dist_comm, h₁]
  have area := equal_sides_area (Q - P) (R - P) s hu (by rw [← dist_eq_norm, h₃])
    (by rw [sub_sub_sub_cancel_right, ← dist_eq_norm, h₂])
  simp only [PiLp.sub_apply] at area
  rw [hm] at area
  have hn : ∃ k : ℤ, s ^ 2 = k := by
    have h := EuclideanSpace.real_norm_sq_eq (Q - P)
    obtain ⟨p₀, hp₀⟩ := hP 0
    obtain ⟨p₁, hp₁⟩ := hP 1
    obtain ⟨q₀, hq₀⟩ := hQ 0
    obtain ⟨q₁, hq₁⟩ := hQ 1
    refine ⟨(q₀ - p₀) ^ 2 + (q₁ - p₁) ^ 2, ?_⟩
    rw [← hu, h, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply, hp₀, hp₁, hq₀, hq₁]
    push_cast
    rfl
  obtain ⟨k, hk⟩ := hn
  have hk0 : (k : ℝ) ≠ 0 := hk ▸ (pow_pos hs 2).ne'
  have irr : Irrational √3 := by simpa using Nat.prime_three.irrational_sqrt
  refine irr ⟨2 * m / k, ?_⟩
  push_cast
  rw [hk] at area
  field_simp
  linarith

/-- `lin.exterior.determinant#zeros-block`: if the rows in `R` meet the columns in `S` only in
zeros and `|R| + |S| > n`, the determinant is `0`; if `|R| + |S| ≤ n`, some integer matrix has these
zeros and the determinant `1` or `-1`; for the first `r` rows and the last `s` columns with
`r + s ≤ n` the identity matrix has these zeros, and its determinant is `1`. -/
theorem zeros_block (n : ℕ) :
    (∀ {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K) (R S : Finset (Fin n)),
      (∀ i ∈ R, ∀ j ∈ S, A i j = 0) → n < R.card + S.card → A.det = 0) ∧
    (∀ R S : Finset (Fin n), R.card + S.card ≤ n →
      ∃ A : Matrix (Fin n) (Fin n) ℤ,
        (∀ i ∈ R, ∀ j ∈ S, A i j = 0) ∧ (A.det = 1 ∨ A.det = -1)) ∧
    (∀ r s : ℕ, r + s ≤ n →
      (∀ i j : Fin n, (i : ℕ) < r → n - s ≤ (j : ℕ) →
        (1 : Matrix (Fin n) (Fin n) ℤ) i j = 0) ∧
      (1 : Matrix (Fin n) (Fin n) ℤ).det = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ A R S h hn
    rw [Matrix.det_apply']
    refine Finset.sum_eq_zero fun σ _ => ?_
    obtain ⟨j, hj, hσ⟩ : ∃ j ∈ S, σ j ∈ R := by
      by_contra hc
      push Not at hc
      have h₁ : S.map σ.toEmbedding ⊆ Rᶜ := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hx
        exact Finset.mem_compl.2 (hc j hj)
      have h₂ := Finset.card_le_card h₁
      rw [Finset.card_map, Finset.card_compl, Fintype.card_fin] at h₂
      have h₃ := R.card_le_univ
      rw [Fintype.card_fin] at h₃
      omega
    have h₀ : ∏ i, A (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (h _ hσ _ hj)
    exact (congrArg _ h₀).trans (mul_zero _)
  · intro R S hn
    obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (s := Rᶜ) (n := S.card)
      (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    let σ : Equiv.Perm (Fin n) := (Finset.equivOfCardEq hc.symm).extendSubtype
    have hσ : ∀ j ∈ S, σ j ∉ R := fun j hj =>
      Finset.mem_compl.1 (hT (Equiv.extendSubtype_mem (Finset.equivOfCardEq hc.symm) j hj))
    refine ⟨(σ.permMatrix ℤ).transpose, fun i hi j hj => ?_, ?_⟩
    · have : σ j ≠ i := fun e => hσ j hj (e ▸ hi)
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, this]
    · rw [Matrix.det_transpose, Matrix.det_permutation]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · refine fun r s h => ⟨fun i j hi hj => Matrix.one_apply_ne fun e => ?_, Matrix.det_one⟩
    subst e
    omega

end Arche.Drills.Claims.DeterminantPageC
