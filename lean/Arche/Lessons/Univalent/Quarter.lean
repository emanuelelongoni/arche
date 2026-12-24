import Arche.Lessons.Univalent.Bieberbach

/-! ana.univalent.koebe: the quarter theorem. -/

open Set Metric Filter Topology Complex
noncomputable section
namespace Arche.Lessons.Univalent.Quarter

open Arche.Lessons.Univalent.Defs Arche.Lessons.Univalent.Operations

variable {f h : ℂ → ℂ} {w : ℂ}

/-- An omitted value: both `a₂` and `a₂ + 1/w` are at most `2`. -/
lemma two_bounds (hf : S f) (hw : ∀ z ∈ D, f z ≠ w) : 1 / ‖w‖ ≤ 2 + ‖coeff f 2‖ := by
  obtain ⟨m, e⟩ := omitted hf hw
  have b := (Bieberbach.bieberbachTwo m).1
  rw [e] at b
  have t := norm_sub_le (coeff f 2 + 1/w) (coeff f 2)
  rw [add_sub_cancel_left, norm_div, norm_one] at t
  linarith

/-- Step 1. Omitted values are not small. -/
lemma omitted_large (hf : S f) (hw : ∀ z ∈ D, f z ≠ w) : 1/4 ≤ ‖w‖ := by
  have w0 : w ≠ 0 := fun e => hw 0 zero_mem (hf.zero.trans e.symm)
  have p := norm_pos_iff.mpr w0
  have b := (two_bounds hf hw).trans (add_le_add_right (Bieberbach.bieberbachTwo hf).1 2)
  rw [div_le_iff₀ p] at b
  linarith

lemma covers (hf : S f) (hw : ‖w‖ < 1/4) : ∃ z ∈ D, f z = w := by
  by_contra! no
  exact absurd (omitted_large hf no) (not_le.mpr hw)

/-- Step 2. The case of equality. -/
lemma equality (hf : S f) (hw : ∀ z ∈ D, f z ≠ w) (n : ‖w‖ = 1/4) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, f z = z / (1 - c * z)^2 := by
  have b := two_bounds hf hw
  have t := Bieberbach.bieberbachTwo hf
  rw [n] at b
  exact t.2.mp (le_antisymm t.1 (by norm_num at b; linarith))

/-- The normalisation of an injective holomorphic function on the disc. -/
lemma normalise (d : DifferentiableOn ℂ h D) (inj : InjOn h D) :
    deriv h 0 ≠ 0 ∧ S (fun z => (h z - h 0) / deriv h 0) := by
  have ne := (Conformal.Injective.injective open_D d inj).1 0 zero_mem
  refine ⟨ne, (d.sub_const _).div_const _, fun x hx y hy e => ?_, by simp, ?_⟩
  · exact inj hx hy (sub_left_inj.mp ((div_left_inj₀ ne).mp e))
  · rw [(((d.differentiableAt (nhds_D zero_mem)).hasDerivAt.sub_const (h 0)).div_const _).deriv,
      div_self ne]

lemma image_ball (d : DifferentiableOn ℂ h D) (inj : InjOn h D) :
    ball (h 0) (1/4 * ‖deriv h 0‖) ⊆ h '' D := by
  intro w hw
  obtain ⟨ne, m⟩ := normalise d inj
  rw [mem_ball, dist_eq_norm] at hw
  obtain ⟨z, hz, e⟩ := covers m (w := (w - h 0) / deriv h 0) (by
    rwa [norm_div, div_lt_iff₀ (norm_pos_iff.mpr ne)])
  exact ⟨z, hz, sub_left_inj.mp ((div_left_inj₀ ne).mp e)⟩

/-- ana.univalent.koebe.proof. The disc of radius `1/4` is covered; the Koebe function belongs
to `S` and omits `-1/4`, so no greater number works; an omitted value of absolute value `1/4`
occurs only for rotations of the Koebe function; and the version for an arbitrary injective
holomorphic function on the disc. -/
theorem quarter :
    (∀ f : ℂ → ℂ, S f → ∀ w : ℂ, ‖w‖ < 1/4 → ∃ z ∈ D, f z = w) ∧
    (S koebe ∧ (∀ z ∈ D, koebe z ≠ -(1/4)) ∧
      ∀ ρ : ℝ, (∀ f : ℂ → ℂ, S f → ∀ w : ℂ, ‖w‖ < ρ → ∃ z ∈ D, f z = w) → ρ ≤ 1/4) ∧
    (∀ f : ℂ → ℂ, S f → ∀ w : ℂ, ‖w‖ = 1/4 → (∀ z ∈ D, f z ≠ w) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, f z = z / (1 - c * z)^2) ∧
    (∀ h : ℂ → ℂ, DifferentiableOn ℂ h D → InjOn h D →
      ball (h 0) (1/4 * ‖deriv h 0‖) ⊆ h '' D) := by
  refine ⟨fun f hf w => covers hf, ⟨koebe_mem, fun z => koebe_omits, fun ρ H => ?_⟩,
    fun f hf w n hw => equality hf hw n, fun h => image_ball⟩
  by_contra! lt
  obtain ⟨z, hz, e⟩ := H koebe koebe_mem (-(1/4)) (by rw [norm_neg]; norm_num; linarith)
  exact koebe_omits hz e

end Arche.Lessons.Univalent.Quarter
