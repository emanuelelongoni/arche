import Arche.Lessons.Sheaves.Cech
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-! Auxiliary for the certificates of this folder: three open arcs, each a little longer than a third
of the circle, that cover it, meet in pairs in arcs and have no common point. -/

namespace Arche.Lessons.Sheaves.Arcs
open TopologicalSpace

/-- The scalar products with the three vertices `w_0 = 1, w_1, w_2` of a regular triangle. -/
noncomputable def L : Fin 3 → ℂ → ℝ :=
  ![fun v => v.re, fun v => -v.re / 2 + √3 / 2 * v.im, fun v => -v.re / 2 - √3 / 2 * v.im]

lemma three : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma L_add (j) (v w : ℂ) : L j (v + w) = L j v + L j w := by
  fin_cases j <;> simp [L] <;> ring

lemma L_smul (j) (t : ℝ) (v : ℂ) : L j (t • v) = t * L j v := by
  fin_cases j <;> simp [L] <;> ring

lemma L_continuous (j) : Continuous (L j) := by
  fin_cases j
  · exact Complex.continuous_re
  · exact (Complex.continuous_re.neg.div_const _).add (continuous_const.mul Complex.continuous_im)
  · exact (Complex.continuous_re.neg.div_const _).sub (continuous_const.mul Complex.continuous_im)

/-- The arc of all points whose scalar product with `w_j` is more than `2/5`: about `133` degrees,
with the middle `w_j`. -/
noncomputable def arc (j : Fin 3) : Opens Circle :=
  ⟨{z | 2 / 5 < L j z}, isOpen_lt continuous_const ((L_continuous j).comp continuous_subtypeVal)⟩

lemma mem_arc {j : Fin 3} {z : Circle} : z ∈ arc j ↔ 2 / 5 < L j z := Iff.rfl

lemma L_sum (v : ℂ) : L 0 v + L 1 v + L 2 v = 0 := by simp [L]; ring

lemma normSq_eq (z : Circle) : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  rw [← Complex.normSq_apply, Circle.normSq_coe]

/-- The arcs cover the circle. -/
lemma arc_cover : ⨆ j, arc j = ⊤ := by
  refine top_le_iff.1 fun z _ => Opens.mem_iSup.2 ?_
  by_contra h
  simp only [not_exists, mem_arc, not_lt] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have hs := L_sum z
  have hp : L 0 z * L 1 z + L 1 z * L 2 z + L 0 z * L 2 z = -(3 / 4) := by
    have := normSq_eq z
    have h3 := three
    simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-(3 / 4)) * this - ((z : ℂ).im * (z : ℂ).im) / 4 * h3
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h2)]

/-- The three arcs have no common point. -/
lemma arc_triple (z : Circle) : ¬ ∀ j, z ∈ arc j := by
  intro h
  have h0 := mem_arc.1 (h 0); have h1 := mem_arc.1 (h 1); have h2 := mem_arc.1 (h 2)
  have := L_sum z
  linarith

/-- The point opposite to `w_c` lies in the two other arcs. -/
lemma exists_opposite (c : Fin 3) : ∃ z : Circle, ∀ j, j ≠ c → z ∈ arc j := by
  have h3 := three
  have hp : ∀ x y : ℝ, x * x + y * y = 1 → ∃ z : Circle, (z : ℂ) = ⟨x, y⟩ := fun x y h =>
    ⟨⟨⟨x, y⟩, by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow]
      exact h⟩, rfl⟩
  fin_cases c
  · obtain ⟨z, hz⟩ := hp (-1) 0 (by norm_num)
    refine ⟨z, fun j hj => mem_arc.2 ?_⟩
    rw [hz]
    fin_cases j <;> simp [L] at hj ⊢ <;> norm_num
  · obtain ⟨z, hz⟩ := hp (1 / 2) (-(√3 / 2)) (by linear_combination h3 / 4)
    refine ⟨z, fun j hj => mem_arc.2 ?_⟩
    rw [hz]
    fin_cases j <;> simp [L] at hj ⊢ <;> nlinarith
  · obtain ⟨z, hz⟩ := hp (1 / 2) (√3 / 2) (by linear_combination h3 / 4)
    refine ⟨z, fun j hj => mem_arc.2 ?_⟩
    rw [hz]
    fin_cases j <;> simp [L] at hj ⊢ <;> nlinarith

/-- Every intersection of the arcs is empty or connected: it is the radial projection of a convex
cone. -/
lemma arc_preconnected {n : ℕ} (i : Fin n → Fin 3) (hn : 0 < n) :
    IsPreconnected (inter arc i : Set Circle) := by
  let S : Set ℂ := {v | ∀ k, 2 / 5 * ‖v‖ < L (i k) v}
  have hS : Convex ℝ S := by
    intro v hv w hw a b ha hb hab k
    have h1 := hv k
    have h2 := hw k
    have h3 : ‖a • v + b • w‖ ≤ a * ‖v‖ + b * ‖w‖ := (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    rw [L_add, L_smul, L_smul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this
      linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 ha, mul_le_mul_of_nonneg_left h2.le hb]
  have h0 : ∀ v ∈ S, v ≠ 0 := by
    rintro v hv rfl
    have := hv ⟨0, hn⟩
    have h : L (i ⟨0, hn⟩) 0 = 0 := by simpa using L_smul (i ⟨0, hn⟩) 0 0
    rw [h] at this
    simp at this
  have e : ((↑) : Circle → ℂ) '' (inter arc i : Set Circle) = (fun v : ℂ => ‖v‖⁻¹ • v) '' S := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
      refine ⟨z, fun k => ?_, by simp only [h1, inv_one, one_smul]⟩
      have := mem_arc.1 (mem_inter.1 hz k)
      rw [h1, mul_one]
      exact this
    · rintro ⟨v, hv, rfl⟩
      have hv0 := norm_pos_iff.2 (h0 v hv)
      refine ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 <| by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']⟩,
        mem_inter.2 fun k => mem_arc.2 ?_, rfl⟩
      change _ < L (i k) (‖v‖⁻¹ • v)
      rw [L_smul, inv_mul_eq_div, lt_div_iff₀ hv0]
      exact hv k
  refine (Topology.IsInducing.isPreconnected_image
    (f := ((↑) : Circle → ℂ)) Topology.IsInducing.subtypeVal).1 ?_
  refine e ▸ hS.isPreconnected.image _ ?_
  exact ContinuousOn.smul (continuousOn_id.norm.inv₀ fun v hv => norm_ne_zero_iff.2 (h0 v hv))
    continuousOn_id

end Arche.Lessons.Sheaves.Arcs
