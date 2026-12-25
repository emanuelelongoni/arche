import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! Certificates for claims on the page of `lin.exterior.determinant`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.DeterminantPageA

open MeasureTheory

/-- The number `[P, Q] = x y' - x' y` for `P = (x, y)` and `Q = (x', y')`. -/
def br {R : Type*} [CommRing R] (P Q : R × R) : R :=
  P.1 * Q.2 - Q.1 * P.2

/-- The sum of `[P, Q]` over the sides of the closed path through the `n` points
`P 0, …, P (n - 1)`; after the last point comes the first. -/
def around {R : Type*} [CommRing R] (n : ℕ) (P : ℕ → R × R) : R :=
  ∑ i ∈ Finset.range n, br (P i) (P ((i + 1) % n))

/-- The side from the last point to the first, written separately. -/
theorem around_succ {R : Type*} [CommRing R] (m : ℕ) (P : ℕ → R × R) :
    around (m + 1) P = ∑ i ∈ Finset.range m, br (P i) (P (i + 1)) + br (P m) (P 0) := by
  rw [around, Finset.sum_range_succ, Nat.mod_self]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.1 hi; omega)]

/-- `lin.exterior.determinant#walk`: `[P, Q]` is linear in both arguments and `[P, P] = 0`; the sum
round a closed path does not change under a shift; if the path is cut from the first point to the
`k`-th, the sums for the two parts add up to the sum for the whole. The points are numbered from
`0`, so the `k`-th point is `P (k - 1)`. -/
theorem walk {R : Type*} [CommRing R] :
    (∀ (a b : R) (P P' Q : R × R), br (a • P + b • P') Q = a * br P Q + b * br P' Q) ∧
    (∀ (a b : R) (P Q Q' : R × R), br P (a • Q + b • Q') = a * br P Q + b * br P Q') ∧
    (∀ P : R × R, br P P = 0) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (P : ℕ → R × R) (c : R × R),
      around n (fun i => P i + c) = around n P) ∧
    (∀ (n k : ℕ), 1 < k → k ≤ n → ∀ P : ℕ → R × R,
      around k P + around (n - k + 2) (fun i => if i = 0 then P 0 else P (k - 2 + i)) =
        around n P) := by
  refine ⟨fun a b P P' Q => ?_, fun a b P Q Q' => ?_, fun P => ?_, ?_, ?_⟩
  · simp only [br, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · simp only [br, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · simp only [br]; ring
  · intro n hn P c
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have key : ∀ A B : R × R, br (A + c) (B + c) = br A B - (br B c - br A c) := fun A B => by
      simp only [br, Prod.fst_add, Prod.snd_add]; ring
    simp only [around_succ, key, Finset.sum_sub_distrib,
      Finset.sum_range_sub fun i => br (P i) c]
    ring
  · intro n k hk hn P
    obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 + 1 := ⟨k - 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = a + 1 + b + 1 := ⟨n - (a + 2), by omega⟩
    rw [show a + 1 + b + 1 - (a + 1 + 1) + 2 = b + 1 + 1 by omega, around_succ, around_succ,
      around_succ, Finset.sum_range_succ' _ b, Finset.sum_range_add _ (a + 1) b]
    have e : ∀ i, a + 1 + 1 - 2 + (i + 1) = a + 1 + i := fun i => by omega
    simp only [Nat.succ_ne_zero, ite_false, ite_true, e, ← add_assoc, add_zero, zero_add]
    simp only [br]
    ring

/-- The area on the plane does not change under shifts. -/
instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The linear map `(s, t) ↦ s P + t Q` of the plane. -/
def span2 (P Q : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight P + (LinearMap.snd ℝ ℝ ℝ).smulRight Q

/-- What `span2` does to a pair. -/
theorem span2_apply (P Q z : ℝ × ℝ) : span2 P Q z = z.1 • P + z.2 • Q := rfl

/-- The determinant of `(s, t) ↦ s P + t Q` is `[P, Q]`. -/
theorem det_span2 (P Q : ℝ × ℝ) : LinearMap.det (span2 P Q) = br P Q := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, span2_apply, br]

/-- The triangle with the corners `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
def corner : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

/-- That triangle has the area one half. -/
theorem volume_corner : volume corner = ENNReal.ofReal (1 / 2) := by
  have hc : IsClosed corner := by
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have slice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' corner) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have : Prod.mk x ⁻¹' corner = Set.Icc 0 (1 - x) := by
        ext y
        simp only [corner, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
      rw [this, Real.volume_Icc, Set.indicator_of_mem hx, sub_zero]
    · have : Prod.mk x ⁻¹' corner = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun y h => hx ⟨h.1, ?_⟩
        have h1 : 0 ≤ y := h.2.1
        have h2 : x + y ≤ 1 := h.2.2
        linarith
      rw [this, measure_empty, Set.indicator_of_notMem hx]
  rw [Measure.volume_eq_prod, Measure.prod_apply hc.measurableSet]
  simp only [slice]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _), integral_id]
    norm_num
  · exact (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx => sub_nonneg.2 hx.2)

/-- A triangle is a shifted image of the triangle `corner` under a linear map. -/
theorem triangle_eq (P Q R : ℝ × ℝ) :
    convexHull ℝ {P, Q, R} = (fun z => P + z) '' (span2 (Q - P) (R - P) '' corner) := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ (rfl | rfl | rfl)
      · exact ⟨_, ⟨(0, 0), by simp [corner], rfl⟩, by simp [span2_apply]⟩
      · exact ⟨_, ⟨(1, 0), by simp [corner], rfl⟩, by simp [span2_apply]⟩
      · exact ⟨_, ⟨(0, 1), by simp [corner], rfl⟩, by simp [span2_apply]⟩
    · refine Convex.translate (Convex.linear_image ?_ _) P
      rintro x ⟨h1, h2, h3⟩ y ⟨k1, k2, k3⟩ a b ha hb hab
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · positivity
      · positivity
      · nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left k3 hb]
  · rintro _ ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    have h := (convex_convexHull ℝ ({P, Q, R} : Set (ℝ × ℝ))).sum_mem (t := Finset.univ)
      (w := ![1 - z.1 - z.2, z.1, z.2]) (z := ![P, Q, R])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val]; ring)
      (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
    convert h using 1
    simp only [Fin.sum_univ_three, span2_apply, Matrix.cons_val]
    module

/-- `lin.exterior.determinant#field`: the four numbers for the field and their sum; the area of the
parallelogram with the sides `P` and `Q` is `|[P, Q]|`; the area of the triangle with the corners
`P`, `Q`, `R` is half of `|[P, Q] + [Q, R] + [R, P]|`. -/
theorem field :
    (br ((1, 1) : ℤ × ℤ) (5, 2) = -3 ∧ br ((5, 2) : ℤ × ℤ) (4, 5) = 17 ∧
      br ((4, 5) : ℤ × ℤ) (2, 4) = 6 ∧ br ((2, 4) : ℤ × ℤ) (1, 1) = -2 ∧
      (-3 + 17 + 6 + -2 : ℤ) = 18) ∧
    (∀ P Q : ℝ × ℝ,
      volume {z | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ z = s • P + t • Q} =
        ENNReal.ofReal |br P Q|) ∧
    (∀ P Q R : ℝ × ℝ,
      volume (convexHull ℝ {P, Q, R}) =
        ENNReal.ofReal (|br P Q + br Q R + br R P| / 2)) := by
  refine ⟨by simp [br], fun P Q => ?_, fun P Q R => ?_⟩
  · have : {z | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ z = s • P + t • Q} =
        span2 P Q '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      ext z
      constructor
      · rintro ⟨s, t, h1, h2, h3, h4, rfl⟩
        exact ⟨(s, t), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
      · rintro ⟨⟨s, t⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨s, t, h1, h2, h3, h4, rfl⟩
    rw [this, Measure.addHaar_image_linearMap, det_span2, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc]
    simp
  · rw [triangle_eq, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
      det_span2, volume_corner, ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]
    congr 3
    simp only [br, Prod.fst_sub, Prod.snd_sub]
    ring

/-- The sum of the definition with the number `c σ` in place of the sign of `σ`. -/
def weighted {K : Type*} [Field K] {n : ℕ} (c : Equiv.Perm (Fin n) → K)
    (A : Matrix (Fin n) (Fin n) K) : K :=
  ∑ σ, c σ * ∏ j, A (σ j) j

/-- The same sum as a function of the columns, linear in each of them. -/
def columns {K : Type*} [Field K] {n : ℕ} (c : Equiv.Perm (Fin n) → K) :
    MultilinearMap (RingHom.id K) (fun _ : Fin n => Fin n → K) K :=
  ∑ σ, c σ • (MultilinearMap.mkPiAlgebra K (Fin n) K).compLinearMap
    fun j => LinearMap.proj (σ j)

/-- `columns` takes the columns of `A`, that is, the rows of the transposed matrix. -/
theorem columns_apply {K : Type*} [Field K] {n : ℕ} (c : Equiv.Perm (Fin n) → K)
    (v : Fin n → Fin n → K) : columns c v = weighted c (Matrix.of v).transpose := by
  simp [columns, weighted]

/-- `lin.exterior.determinant#one-rule`: if the sum with any numbers in place of the signs respects
products, it is `0` everywhere or it is the determinant. -/
theorem one_rule {K : Type*} [Field K] {n : ℕ} (c : Equiv.Perm (Fin n) → K)
    (h : ∀ A B : Matrix (Fin n) (Fin n) K,
      ∑ σ, c σ * ∏ j, (A * B) (σ j) j =
        (∑ σ, c σ * ∏ j, A (σ j) j) * ∑ σ, c σ * ∏ j, B (σ j) j) :
    (∀ A : Matrix (Fin n) (Fin n) K, ∑ σ, c σ * ∏ j, A (σ j) j = 0) ∨
      ∀ A : Matrix (Fin n) (Fin n) K, ∑ σ, c σ * ∏ j, A (σ j) j = A.det := by
  change ∀ A B, weighted c (A * B) = weighted c A * weighted c B at h
  change (∀ A, weighted c A = 0) ∨ ∀ A, weighted c A = A.det
  by_cases h0 : ∀ A, weighted c A = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨A₀, hA₀⟩ := h0
  have one : weighted c 1 = 1 := by
    have := h 1 A₀
    rw [one_mul] at this
    exact (mul_eq_right₀ hA₀).1 this.symm
  have alt : ∀ (v : Fin n → Fin n → K) (i j : Fin n), v i = v j → i ≠ j → columns c v = 0 := by
    intro v i j hv hij
    rw [columns_apply]
    set A := (Matrix.of v).transpose
    have unit : weighted c (Matrix.transvection i j (-1)) *
        weighted c (Matrix.transvection i j 1) = 1 := by
      rw [← h, Matrix.transvection_mul_transvection_same _ _ hij, neg_add_cancel,
        Matrix.transvection_zero, one]
    have zero : weighted c (A * Matrix.transvection i j (-1)) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
      rw [Matrix.mul_transvection_apply_same]
      simp only [A, Matrix.transpose_apply, Matrix.of_apply, hv]
      ring
    rw [h] at zero
    exact (mul_eq_zero.1 zero).resolve_right (left_ne_zero_of_mul_eq_one unit)
  let f : (Fin n → K) [⋀^Fin n]→ₗ[K] K :=
    { columns c with map_eq_zero_of_eq' := alt }
  have hf : ∀ A, f A.transpose = weighted c A := fun A => columns_apply c A.transpose
  intro A
  have e := congrArg (fun g => g A.transpose) (f.eq_smul_basis_det (Pi.basisFun K (Fin n)))
  have e1 : f (Pi.basisFun K (Fin n)) = 1 := by
    rw [← one, ← hf 1, Matrix.transpose_one]
    congr 1
    ext i j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [← hf, e]
  rw [e1, one_smul]
  exact (Pi.basisFun_det_apply _).trans (Matrix.det_transpose A)

end Arche.Drills.Claims.DeterminantPageA
