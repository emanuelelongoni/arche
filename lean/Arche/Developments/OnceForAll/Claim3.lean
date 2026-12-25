import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit false

namespace Arche.Developments.OnceForAll.Claim3
open Real

/-!
Certificate for the claim `m3` of `dev.alg.structures.first.once-for-all`, stated in the subsection
"Where the theorem ends". The interval and the circle carry the topology of the line and of the
plane, a quotient carries the quotient topology.
-/

/-- The interval of all `t` with `0 ≤ t < 1`. -/
abbrev Interval : Type := Set.Ico (0 : ℝ) 1

/-- The unit circle in the plane. -/
abbrev UnitCircle : Type := {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

/-- The interval, wound once round the circle: `t ↦ (cos 2πt, sin 2πt)`. -/
noncomputable def wind (t : Interval) : UnitCircle :=
  ⟨(cos (2 * π * t), sin (2 * π * t)), cos_sq_add_sin_sq _⟩

theorem wind_continuous : Continuous wind := by
  unfold wind
  fun_prop

theorem wind_injective : Function.Injective wind := by
  rintro ⟨s, hs0, hs1⟩ ⟨t, ht0, ht1⟩ h
  have h' : (cos (2 * π * s), sin (2 * π * s)) = (cos (2 * π * t), sin (2 * π * t)) :=
    congrArg Subtype.val h
  obtain ⟨hc, hs⟩ := Prod.mk.inj h'
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  -- the angles differ by whole turns, and so `s - t` is an integer between -1 and 1
  have e : s - t = k := by
    have hpi : (2 * π) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    linarith
  have h1 : (k : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < k := by linarith
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  have h0 : k = 0 := by omega
  rw [h0, Int.cast_zero] at e
  exact Subtype.ext (by linarith)

theorem wind_surjective : Function.Surjective wind := by
  rintro ⟨⟨x, y⟩, h⟩
  -- take the angle of the point, in turns, and drop the whole turns
  have hz : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, show x ^ 2 + y ^ 2 = 1 from h, sqrt_one]
  have hz0 : (⟨x, y⟩ : ℂ) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; exact zero_ne_one hz
  set a := Complex.arg ⟨x, y⟩ with ha
  have hc : cos a = x := by rw [ha, Complex.cos_arg hz0, hz, div_one]
  have hs : sin a = y := by rw [ha, Complex.sin_arg, hz, div_one]
  have e : 2 * π * Int.fract (a / (2 * π)) = a - ⌊a / (2 * π)⌋ * (2 * π) := by
    rw [Int.fract]
    field_simp
  refine ⟨⟨Int.fract (a / (2 * π)), Int.fract_nonneg _, Int.fract_lt_one _⟩, Subtype.ext ?_⟩
  change (cos (2 * π * Int.fract (a / (2 * π))), sin (2 * π * Int.fract (a / (2 * π)))) = (x, y)
  rw [e, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi, hc, hs]

/-- The circle is closed and bounded, so it is compact. -/
theorem circle_compact : CompactSpace UnitCircle := by
  suffices h : IsCompact {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} from isCompact_iff_compactSpace.1 h
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    (isClosed_eq (by fun_prop) continuous_const) ?_
  rintro ⟨x, y⟩ (h : x ^ 2 + y ^ 2 = 1)
  exact ⟨abs_le.1 ((sq_le_one_iff_abs_le_one x).1 (by nlinarith [sq_nonneg y])),
    abs_le.1 ((sq_le_one_iff_abs_le_one y).1 (by nlinarith [sq_nonneg x]))⟩

/-- The interval is not closed in the line, so it is not compact. -/
theorem interval_not_compact : ¬ CompactSpace Interval := by
  intro h
  have hc := (isCompact_iff_compactSpace.2 h).isClosed.closure_eq
  rw [closure_Ico zero_ne_one] at hc
  exact lt_irrefl (1 : ℝ) (hc ▸ Set.right_mem_Icc.2 zero_le_one : (1 : ℝ) ∈ Set.Ico 0 1).2

/-- The interval and the circle are not the same space. -/
theorem not_homeomorphic : IsEmpty (Interval ≃ₜ UnitCircle) :=
  ⟨fun e => interval_not_compact (@Homeomorph.compactSpace _ _ _ _ circle_compact e.symm)⟩

/-- The claim `m3`. -/
theorem certificate :
    -- the map is continuous, one to one, and reaches the whole circle
    (∀ t : Interval, (wind t).1 = (cos (2 * π * t), sin (2 * π * t))) ∧
    Continuous wind ∧ Function.Bijective wind ∧
    -- its inverse exists and is not continuous
    (∃ k : UnitCircle → Interval, Function.LeftInverse k wind ∧ Function.RightInverse k wind) ∧
    (∀ k : UnitCircle → Interval, Function.LeftInverse k wind → Function.RightInverse k wind →
      ¬ Continuous k) ∧
    -- its kernel is equality, and dividing by it changes nothing
    (∀ s t, Setoid.ker wind s t ↔ s = t) ∧
    (∃ p : Interval ≃ₜ Quotient (Setoid.ker wind), ∀ t, p t = Quotient.mk _ t) ∧
    -- the induced map from the quotient to the image is continuous and bijective, and it is no
    -- homeomorphism
    (∃ F : Quotient (Setoid.ker wind) → Set.range wind, (∀ t, (F (Quotient.mk _ t)).1 = wind t) ∧
      Continuous F ∧ Function.Bijective F ∧ ¬ IsHomeomorph F) ∧
    -- the image is the whole circle, and there is no other homeomorphism either
    Set.range wind = Set.univ ∧ IsEmpty (Interval ≃ₜ UnitCircle) := by
  have bij : Function.Bijective wind := ⟨wind_injective, wind_surjective⟩
  have kern : ∀ s t, Setoid.ker wind s t ↔ s = t := fun s t => wind_injective.eq_iff
  -- the projection is a homeomorphism: its inverse is the identity, read on the classes
  let p : Interval ≃ₜ Quotient (Setoid.ker wind) :=
    { toFun := Quotient.mk _
      invFun := Quotient.lift id fun s t h => (kern s t).1 h
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨t⟩; rfl
      continuous_toFun := continuous_quotient_mk'
      continuous_invFun := continuous_id.quotient_lift _ }
  refine ⟨fun _ => rfl, wind_continuous, bij, Function.bijective_iff_has_inverse.1 bij,
    fun k hl hr hk => ?_, kern, ⟨p, fun _ => rfl⟩, ?_, wind_surjective.range_eq, not_homeomorphic⟩
  · exact not_homeomorphic.false ⟨⟨wind, k, hl, hr⟩, wind_continuous, hk⟩
  · refine ⟨Quotient.lift (fun t => ⟨wind t, t, rfl⟩) fun s t h => Subtype.ext h, fun _ => rfl,
      ?_, ⟨?_, ?_⟩, fun h => ?_⟩
    · exact (wind_continuous.subtype_mk _).quotient_lift _
    · rintro ⟨s⟩ ⟨t⟩ h
      exact Quotient.sound (congrArg Subtype.val h : wind s = wind t)
    · rintro ⟨_, t, rfl⟩
      exact ⟨Quotient.mk _ t, rfl⟩
    · exact not_homeomorphic.false ((p.trans h.homeomorph).trans
        ((Homeomorph.setCongr wind_surjective.range_eq).trans (Homeomorph.Set.univ _)))

end Arche.Developments.OnceForAll.Claim3
