import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Triangles in the plane: barycentric coordinates, area, and sets on the two sides of a line. -/

noncomputable section
namespace Arche.Lessons.LatticePolytopes.SharedPlane
open Set MeasureTheory Function Pointwise

/-- The plane, with the Lebesgue measure as area. -/
abbrev V := Fin 2 → ℝ

/-- The points of the lattice. -/
abbrev Z := Fin 2 → ℤ

/-- A lattice point as a point of the plane. -/
def real (z : Z) : V := fun i => z i

lemma real_inj : Injective real := fun x y h => by
  funext i; exact Int.cast_injective (congrFun h i)

/-- The triangle with the vertices `v 0`, `v 1`, `v 2`; it may be degenerate. -/
def tri (v : Fin 3 → V) : Set V := convexHull ℝ (range v)

/-- The determinant of two sides; its absolute value is twice the area. -/
def D (v : Fin 3 → V) : ℝ :=
  (v 1 0 - v 0 0) * (v 2 1 - v 0 1) - (v 2 0 - v 0 0) * (v 1 1 - v 0 1)

lemma mem_tri (v : Fin 3 → V) (p : V) :
    p ∈ tri v ↔ ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = p := by
  constructor
  · let S : Set V := {p | ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = p}
    have conv : Convex ℝ S := by
      rintro _ ⟨w, h0, h1, rfl⟩ _ ⟨u, k0, k1, rfl⟩ s t hs ht hst
      refine ⟨s • w + t • u, fun i => ?_, ?_, ?_⟩
      · exact add_nonneg (mul_nonneg hs (h0 i)) (mul_nonneg ht (k0 i))
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1, k1, hst]
      · simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    refine fun hp => convexHull_min (t := S) ?_ conv hp
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h],
      by simp, by simp [Pi.single_apply, ite_smul]⟩
  · rintro ⟨w, h0, h1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1
      fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩

lemma vertex_mem (v : Fin 3 → V) (i : Fin 3) : v i ∈ tri v := subset_convexHull ℝ _ ⟨i, rfl⟩

/-! ### Barycentric coordinates -/

lemma D_weights (v : Fin 3 → V) (w : Fin 3 → ℝ) (h : ∑ i, w i = 1) (i : Fin 3) :
    D (update v i (∑ j, w j • v j)) = w i * D v := by
  rw [Fin.sum_univ_three] at h
  have h0 : w 0 = 1 - w 1 - w 2 := by linarith
  fin_cases i <;> simp [D, Fin.sum_univ_three, h0] <;> ring

/-- The barycentric coordinate of `p` for the vertex `i`. -/
def b (v : Fin 3 → V) (i : Fin 3) (p : V) : ℝ := D (update v i p) / D v

lemma b_weights {v : Fin 3 → V} (hv : D v ≠ 0) (w : Fin 3 → ℝ) (h : ∑ i, w i = 1) (i : Fin 3) :
    b v i (∑ j, w j • v j) = w i := by
  rw [b, D_weights v w h, mul_div_cancel_right₀ _ hv]

lemma b_sum {v : Fin 3 → V} (hv : D v ≠ 0) (p : V) : ∑ i, b v i p = 1 := by
  simp only [b, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hv]
  simp [D, Fin.sum_univ_three]; ring

lemma b_point {v : Fin 3 → V} (hv : D v ≠ 0) (p : V) : ∑ i, b v i p • v i = p := by
  have : ∑ i, D (update v i p) • v i = D v • p := by
    funext k
    fin_cases k <;> simp [D, Fin.sum_univ_three] <;> ring
  simp only [b, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  rw [this, smul_smul, inv_mul_cancel₀ hv, one_smul]

lemma b_vertex {v : Fin 3 → V} (hv : D v ≠ 0) (i j : Fin 3) :
    b v i (v j) = if i = j then 1 else 0 := by
  have := b_weights hv (Pi.single j 1) (by simp) i
  simpa [Pi.single_apply, ite_smul] using this

lemma mem_tri_iff {v : Fin 3 → V} (hv : D v ≠ 0) (p : V) : p ∈ tri v ↔ ∀ i, 0 ≤ b v i p := by
  rw [mem_tri]
  constructor
  · rintro ⟨w, h0, h1, rfl⟩ i
    rw [b_weights hv w h1]; exact h0 i
  · exact fun h => ⟨fun i => b v i p, h, b_sum hv p, b_point hv p⟩

lemma b_move (v : Fin 3 → V) (i : Fin 3) (p x y : V) (t : ℝ) :
    b v i (p + t • (x - y)) = b v i p + t * (b v i x - b v i y) := by
  simp only [b, ← sub_div, ← mul_div_assoc, ← add_div]
  congr 1
  fin_cases i <;> simp [D] <;> ring

/-! ### Area -/

/-- The standard triangle has the area 1/2. -/
lemma standard : volume {z : V | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1} = ENNReal.ofReal (1 / 2) := by
  let S : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
  have cl : IsClosed S := by
    refine (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have pre := (volume_preserving_finTwoArrow ℝ).measure_preimage cl.measurableSet.nullMeasurableSet
  have e : (MeasurableEquiv.finTwoArrow : V ≃ᵐ ℝ × ℝ) ⁻¹' S
      = {z : V | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1} := rfl
  rw [← e, pre, Measure.volume_eq_prod, Measure.prod_apply cl.measurableSet]
  have slice (x : ℝ) : volume (Prod.mk x ⁻¹' S)
      = (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have : Prod.mk x ⁻¹' S = Icc 0 (1 - x) := by
        ext y
        simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc]
        exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
      rw [this, Real.volume_Icc, indicator_of_mem hx, sub_zero]
    · have : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
      rw [this, indicator_of_notMem hx, measure_empty]
  rw [lintegral_congr slice, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num [integral_id]
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa using hx.2

/-- The area of a triangle, also of a degenerate one. -/
lemma area (v : Fin 3 → V) : volume (tri v) = ENNReal.ofReal (|D v| / 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![v 1 0 - v 0 0, v 2 0 - v 0 0; v 1 1 - v 0 1, v 2 1 - v 0 1]
  have e : tri v = v 0 +ᵥ A.mulVecLin '' {z : V | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1} := by
    have calcu (z : V) : v 0 +ᵥ A.mulVecLin z
        = ∑ i, (![1 - z 0 - z 1, z 0, z 1] : Fin 3 → ℝ) i • v i := by
      funext k
      fin_cases k <;> simp [A, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
    ext p
    rw [mem_tri]
    constructor
    · rintro ⟨w, h0, h1, rfl⟩
      rw [Fin.sum_univ_three] at h1
      refine ⟨_, ⟨![w 1, w 2], ⟨h0 1, h0 2, by simp; linarith [h0 0]⟩, rfl⟩, ?_⟩
      change v 0 +ᵥ _ = _
      rw [calcu]
      congr 1; funext i
      fin_cases i <;> simp
      rw [show 1 - w 1 - w 2 = w 0 by linarith]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨![1 - z 0 - z 1, z 0, z 1], ?_, ?_, (calcu z).symm⟩
      · intro i; fin_cases i
        · simp; linarith [hz.2.2]
        · exact hz.1
        · exact hz.2.1
      · simp [Fin.sum_univ_three]; ring
  rw [e, measure_vadd, Measure.addHaar_image_linearMap, standard, Matrix.det_mulVecLin,
    Matrix.det_fin_two_of, ← ENNReal.ofReal_mul (abs_nonneg _), D]
  congr 1
  ring

/-! ### The two sides of a line -/

/-- Two sets on different sides of a line have disjoint interiors. The line is given by a function
`f` that has the slope `c ≠ 0` in some direction `n`. -/
lemma sides {A B : Set V} (f : V → ℝ) (n : V) (c : ℝ) (hc : c ≠ 0)
    (hf : ∀ x t, f (x + t • n) = f x + t * c) (hA : ∀ x ∈ A, f x ≤ 0) (hB : ∀ x ∈ B, 0 ≤ f x) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro x xA xB
  have cont : Filter.Tendsto (fun t : ℝ => x + t • n) (nhds 0) (nhds x) := by
    have : Continuous fun t : ℝ => x + t • n := by fun_prop
    simpa using this.tendsto 0
  have near := cont.eventually ((isOpen_interior.inter isOpen_interior).mem_nhds ⟨xA, xB⟩)
  obtain ⟨ε, h0, hε⟩ := Metric.eventually_nhds_iff.mp near
  have h := hε (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have z (y : V) (h : y ∈ interior A ∩ interior B) : f y = 0 :=
    le_antisymm (hA y (interior_subset h.1)) (hB y (interior_subset h.2))
  have := z _ h
  rw [hf, z x ⟨xA, xB⟩, zero_add] at this
  exact (mul_ne_zero (by positivity) hc) this

/-- A convex hull lies in every half-plane that contains the points. -/
lemma hull_side {S : Set V} (f : V → ℝ)
    (hf : ∀ (x y : V) (s t : ℝ), s + t = 1 → f (s • x + t • y) = s * f x + t * f y)
    (h : ∀ x ∈ S, f x ≤ 0) : ∀ x ∈ convexHull ℝ S, f x ≤ 0 := by
  have : Convex ℝ {x | f x ≤ 0} := by
    intro x hx y hy s t hs ht hst
    rw [mem_ofPred_eq, hf x y s t hst]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hx) (mul_nonpos_of_nonneg_of_nonpos ht hy)
  exact fun x hx => convexHull_min (t := {x | f x ≤ 0}) h this hx

end Arche.Lessons.LatticePolytopes.SharedPlane
