import Mathlib
open Set MeasureTheory Metric Real Filter
open scoped Topology ENNReal
open scoped NNReal
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField2.Factor
noncomputable section

abbrev P := Fin 2 → ℝ

def scales (F : P → P) (p : P) (k : ℝ) : Prop :=
  |(fderiv ℝ F p).det| = k ∧
  ∀ a b : ℝ≥0, (a:ℝ) < k → k < b →
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      a * volume (ball p r) ≤ volume (F '' ball p r) ∧
      volume (F '' ball p r) ≤ b * volume (ball p r)

private lemma pair {f g : P → ℝ} {A B : P →L[ℝ] ℝ} {p : P} {k : ℝ}
    (hf : HasStrictFDerivAt f A p) (hg : HasStrictFDerivAt g B p)
    (hd : |A (Pi.single 0 1) * B (Pi.single 1 1) - A (Pi.single 1 1) * B (Pi.single 0 1)| = k) :
    scales (fun x => ![f x, g x]) p k := by
  let D := ContinuousLinearMap.pi (![A,B] : Fin 2 → P →L[ℝ] ℝ)
  have h : HasStrictFDerivAt (fun x => ![f x,g x]) D p := by
    have hh := (hasStrictFDerivAt_pi (φ := ![f,g]) (φ' := ![A,B]) (x := p)).mpr
      (by intro i; fin_cases i; exact hf; exact hg)
    convert hh using 1
    ext x i
    fin_cases i <;> rfl
  have he : |D.det| = k := by
    change |LinearMap.det D.toLinearMap| = k
    rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
    exact hd
  refine ⟨by rw [h.hasFDerivAt.fderiv, he], ?_⟩
  intro a b ha hb
  have lo := mul_le_addHaar_image_of_lt_det volume D (m := a) (by
    rw [he, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff (a.coe_nonneg.trans_lt ha) |>.mpr ha)
  have hi := addHaar_image_le_mul_of_det_lt volume D (m := b) (by
    rw [he, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_lt_ofReal_iff ((a.coe_nonneg.trans_lt ha).trans hb) |>.mpr hb)
  obtain ⟨δ, ⟨hl, hu⟩, hδ⟩ := ((lo.and hi).and self_mem_nhdsWithin).exists
  obtain ⟨s, hs, hs'⟩ := h.approximates_deriv_on_nhds (Or.inr hδ)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with u hu'
  have sub : ball p u ⊆ s := (ball_subset_ball hu'.le).trans hr'
  have hsub : ApproximatesLinearOn (fun x => ![f x, g x]) D (ball p u) δ :=
    fun x hx y hy => hs' x (sub hx) y (sub hy)
  exact ⟨hl _ _ hsub, hu _ _ hsub⟩

theorem factorAtAPoint :
    scales (fun z => ![3*z 0 + 2*z 1, z 0 + 3*z 1]) ![0,0] 7 ∧
    scales (fun z => ![z 0 ^ 2 - z 1 ^ 2, 2*z 0*z 1]) ![1,1] 8 ∧
    scales (fun z => ![z 1, 5*z 0 + sin (z 1)]) ![2,1] 5 := by
  have a (p : P) := hasStrictFDerivAt_apply (𝕜 := ℝ) 0 p
  have b (p : P) := hasStrictFDerivAt_apply (𝕜 := ℝ) 1 p
  refine ⟨pair (((a _).const_mul 3).add ((b _).const_mul 2)) ((a _).add ((b _).const_mul 3)) ?_,
    pair (((a _).pow 2).sub ((b _).pow 2)) (((a _).const_mul 2).mul (b _)) ?_,
    pair (b _) (((a _).const_mul 5).add (b _).sin) ?_⟩ <;> norm_num [Pi.single_apply]
