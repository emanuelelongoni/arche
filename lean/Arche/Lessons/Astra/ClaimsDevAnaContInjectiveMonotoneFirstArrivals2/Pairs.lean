import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals2.Pairs

open Set unitInterval

/-- The interval cases and the two counterexamples in the key. -/
theorem which_force_monotone :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → InjOn f (Icc 0 1) →
      StrictMonoOn f (Icc 0 1) ∨ StrictAntiOn f (Icc 0 1)) ∧
    (∀ f : ℝ → ℝ, Continuous f → Function.Injective f → StrictMono f ∨ StrictAnti f) ∧
    (let s : Set ℝ := {0}ᶜ
     let g : ℝ → ℝ := fun x => x⁻¹
     ContinuousOn g s ∧ InjOn g s ∧ ¬ StrictMonoOn g s ∧ ¬ StrictAntiOn g s) ∧
    (let f := Equiv.swap (0 : ℝ) 1
     InjOn f (Icc 0 1) ∧ ¬ StrictMonoOn f (Icc 0 1) ∧ ¬ StrictAntiOn f (Icc 0 1)) := by
  refine ⟨fun _ => ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one,
    fun _ => Continuous.strictMono_of_inj, ?_, ?_⟩
  · intro s g
    refine ⟨continuousOn_id.inv₀ (fun _ hx => hx), inv_injective.injOn, ?_, ?_⟩
    · intro h
      have := h (a := 1) (b := 2) (by simp [s]) (by simp [s]) (by norm_num)
      norm_num [g] at this
    · intro h
      have := h (a := -1) (b := 1) (by simp [s]) (by simp [s]) (by norm_num)
      norm_num [g] at this
  · intro f
    refine ⟨f.injective.injOn, ?_, ?_⟩
    · intro h
      have := h (a := 0) (b := 1) (by simp) (by simp) zero_lt_one
      norm_num [f] at this
    · intro h
      have := h (a := 1/3) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
      norm_num [f, Equiv.swap_apply_def] at this

local instance : Fact (0 < (360 : ℝ)) := ⟨by norm_num⟩
abbrev Wheel := AddCircle (360 : ℝ)

noncomputable def p (t : I) : Wheel := ((180 * (t : ℝ) : ℝ) : Wheel)
noncomputable def q (t : I) : Wheel := p t + ((180 : ℝ) : Wheel)
noncomputable def angle (x : Wheel) : ℝ := (AddCircle.equivIco (360 : ℝ) 0 x).val
noncomputable def gap (f : Wheel → ℝ) (t : I) := f (q t) - f (p t)

/-- The first two lines hold even for the injective principal angle, whose
difference never vanishes. Continuity would force the third line. -/
theorem line_of_the_moving_pair :
    (∀ t, p t ≠ q t) ∧ q 0 = p 1 ∧ q 1 = p 0 ∧
    (∀ f : Wheel → ℝ, Function.Injective f →
      (∀ t, gap f t ≠ 0) ∧ gap f 1 = -gap f 0) ∧
    (∀ f : Wheel → ℝ, Continuous f → ∃ t, gap f t = 0) ∧
    Function.Injective angle ∧ (∀ x, angle x ∈ Ico 0 360) ∧
    ¬ (∃ t, gap angle t = 0) ∧ ¬ Continuous angle := by
  have hp : Continuous p :=
    (AddCircle.continuous_mk' (360 : ℝ)).comp (continuous_const.mul continuous_subtypeVal)
  have hq : Continuous q := hp.add continuous_const
  have apart (t : I) : p t ≠ q t := by
    intro he
    have hz : ((180 : ℝ) : Wheel) = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
    have bad := congrArg angle hz
    change angle ((180 : ℝ) : Wheel) = angle ((0 : ℝ) : Wheel) at bad
    unfold angle at bad
    rw [AddCircle.equivIco_coe_eq (show (180 : ℝ) ∈ Ico 0 (0+360) by norm_num),
        AddCircle.equivIco_coe_eq (show (0 : ℝ) ∈ Ico 0 (0+360) by norm_num)] at bad
    norm_num at bad
  have h0 : q 0 = p 1 := by simp [q, p]
  have h1 : q 1 = p 0 := by
    change ((180 * 1 : ℝ) : Wheel) + ((180 : ℝ) : Wheel) = ((180 * 0 : ℝ) : Wheel)
    rw [mul_one, mul_zero]
    rw [← AddCircle.coe_add, show (180 : ℝ) + 180 = 360 by norm_num, AddCircle.coe_period]
    rfl
  have signs (f : Wheel → ℝ) : gap f 1 = -gap f 0 := by simp [gap, h0, h1]
  have nz (f : Wheel → ℝ) (hi : Function.Injective f) (t : I) : gap f t ≠ 0 :=
    sub_ne_zero.mpr (hi.ne (apart t).symm)
  have hit (f : Wheel → ℝ) (hf : Continuous f) : ∃ t, gap f t = 0 := by
    have hc : Continuous (gap f) := (hf.comp hq).sub (hf.comp hp)
    have := signs f
    rcases le_total (gap f 0) 0 with l | l
    · exact intermediate_value_univ 0 1 hc ⟨l, by linarith⟩
    · exact intermediate_value_univ 1 0 hc ⟨by linarith, l⟩
  have inj : Function.Injective angle := Subtype.val_injective.comp
    (AddCircle.equivIco (360 : ℝ) 0).injective
  have miss : ¬ ∃ t, gap angle t = 0 := fun ⟨t, h⟩ => nz _ inj t h
  exact ⟨apart, h0, h1, fun f hi => ⟨nz f hi, signs f⟩, hit, inj,
    fun x => by simpa [angle] using (AddCircle.equivIco (360 : ℝ) 0 x).property,
    miss, fun h => miss (hit _ h)⟩

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals2.Pairs
