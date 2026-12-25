import Arche.Lessons.First.W5Linearise.Growth
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for `ana.linearise.antiderivatives.proof` and `ana.linearise.false-zero.witness`.

In the first part a map `f : U → W` is a function on the subtype `U`. Its derivative at `x ∈ U` is
that of its extension by `0` to `V`. As `U` is open, every other extension has the same derivative
(`hasDerivativeAt_iff`).
-/

namespace Arche.Lessons.First.W5Linearise.Antiderivatives

open Set Filter Topology
open Arche.Lessons.First.W5Linearise.Growth (Connected connected_of_isPreconnected part_c)

section
variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {U : Set V}

/-- The map `f : U → W`, extended by `0`. -/
noncomputable def extension (f : U → W) : V → W := Function.extend Subtype.val f 0

omit [NormedAddCommGroup V] in
theorem extension_apply (f : U → W) (x : U) : extension f x = f x :=
  Subtype.val_injective.extend_apply f 0 x

/-- The set `P` of all maps `f : U → W` that are differentiable at every point with `Df = g`. -/
def P (g : U → V →L[𝕜] W) : Set (U → W) := {f | ∀ x : U, HasFDerivAt (extension f) (g x) (x : V)}

/-- The derivative at a point of the open set `U` does not depend on the extension. -/
theorem hasDerivativeAt_iff (hU : IsOpen U) {f : U → W} {F : V → W} (h : ∀ x : U, F x = f x)
    {A : V →L[𝕜] W} (x : U) : HasFDerivAt (extension f) A (x : V) ↔ HasFDerivAt F A (x : V) := by
  apply Filter.EventuallyEq.hasFDerivAt_iff
  filter_upwards [hU.mem_nhds x.2] with y hy
  rw [extension_apply f ⟨y, hy⟩, h ⟨y, hy⟩]

/-- The map `f + w`. -/
def shift (f : U → W) (w : W) : U → W := fun x => f x + w

variable {g : U → V →L[𝕜] W}

/-- Step 1: `f + w` has the derivative `g x + 0`. -/
theorem shift_mem (hU : IsOpen U) {f : U → W} (hf : f ∈ P g) (w : W) : shift f w ∈ P g := by
  intro x
  rw [hasDerivativeAt_iff hU (F := fun y => extension f y + w)
    (fun y => by rw [extension_apply]; rfl)]
  have h := (hf x).add (hasFDerivAt_const w (x : V))
  rwa [add_zero] at h

/-- Step 1: the difference of two members of `P` has the derivative `0`, so it is constant. -/
theorem difference_constant (hU : IsOpen U) (hc : Connected U) {f₁ f₂ : U → W}
    (h₁ : f₁ ∈ P g) (h₂ : f₂ ∈ P g) (x y : U) : f₂ x - f₁ x = f₂ y - f₁ y := by
  have hzero : ∀ z ∈ U, HasFDerivAt (fun v => extension f₂ v - extension f₁ v)
      (0 : V →L[𝕜] W) z := by
    intro z hz
    have h := (h₂ ⟨z, hz⟩).sub (h₁ ⟨z, hz⟩)
    rwa [sub_self] at h
  -- `ana.linearise.growth` (c)
  have key := part_c hU hc hzero y y.2 x x.2
  simpa only [extension_apply] using key

/-- Step 1: between two members of `P` there is exactly one shift. -/
theorem exists_unique_shift (hU : IsOpen U) (hc : Connected U) (hne : U.Nonempty) {f₁ f₂ : U → W}
    (h₁ : f₁ ∈ P g) (h₂ : f₂ ∈ P g) : ∃! w : W, f₂ = shift f₁ w := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨f₂ ⟨x₀, hx₀⟩ - f₁ ⟨x₀, hx₀⟩, ?_, ?_⟩
  · funext x
    rw [shift, ← difference_constant hU hc h₁ h₂ x ⟨x₀, hx₀⟩, add_sub_cancel]
  · -- `w = f₂ x - f₁ x` is determined
    intro w hw
    rw [hw, shift, add_sub_cancel_left]

omit [NormedAddCommGroup V] in
theorem shift_zero (f : U → W) : shift f 0 = f := funext fun x => add_zero (f x)

omit [NormedAddCommGroup V] in
theorem shift_shift (f : U → W) (w w' : W) : shift (shift f w) w' = shift f (w + w') :=
  funext fun x => add_assoc (f x) w w'

/-- Part (a) in Mathlib's language: `P` is an affine space with the direction `W`. The point
`w +ᵥ f` is `f + w`. -/
@[reducible] noncomputable def affineSpace (hU : IsOpen U) (hc : Connected U) (hne : U.Nonempty)
    (hP : (P g).Nonempty) : AddTorsor W (P g) where
  vadd w f := ⟨shift f.1 w, shift_mem hU f.2 w⟩
  zero_vadd f := Subtype.ext (shift_zero f.1)
  add_vadd w w' f := Subtype.ext (by
    change shift f.1 (w + w') = shift (shift f.1 w') w
    rw [shift_shift, add_comm])
  vsub f₂ f₁ := (exists_unique_shift hU hc hne f₁.2 f₂.2).choose
  nonempty := hP.to_subtype
  vsub_vadd' f₂ f₁ :=
    Subtype.ext (exists_unique_shift hU hc hne f₁.2 f₂.2).choose_spec.1.symm
  vadd_vsub' w f := ((exists_unique_shift hU hc hne f.2 (shift_mem hU f.2 w)).choose_spec.2 w
    rfl).symm

/-- Step 2: part (b). -/
theorem part_b (hU : IsOpen U) (hc : Connected U) (hne : U.Nonempty) (hP : (P g).Nonempty)
    (a : U) (w₀ : W) : ∃! f, f ∈ P g ∧ f a = w₀ := by
  obtain ⟨f₁, h₁⟩ := hP
  -- the condition `f₁ a + w = w₀` has the one solution `w = w₀ - f₁ a`
  refine ⟨shift f₁ (w₀ - f₁ a), ⟨shift_mem hU h₁ _, add_sub_cancel (f₁ a) w₀⟩, ?_⟩
  rintro f ⟨hf, hfa⟩
  obtain ⟨w, hw, -⟩ := exists_unique_shift hU hc hne h₁ hf
  have hsol : f₁ a + w = w₀ := by rw [← hfa, hw]; rfl
  rw [hw, ← hsol, add_sub_cancel_left]

/-- Step 2: part (c). The constant cancels. -/
theorem part_c' (hU : IsOpen U) (hc : Connected U) (hne : U.Nonempty) {f₁ f₂ : U → W}
    (h₁ : f₁ ∈ P g) (h₂ : f₂ ∈ P g) (x y : U) : f₂ y - f₂ x = f₁ y - f₁ x := by
  obtain ⟨w, hw, -⟩ := exists_unique_shift hU hc hne h₁ h₂
  rw [hw, shift, shift, add_sub_add_right_eq_sub]

end

section interval
variable {U : Set ℝ} {g : ℝ → ℝ}

/-- For a real function, `f ∈ P` says that `f' = g` on `U`. -/
theorem mem_P_iff {f : U → ℝ} :
    f ∈ P (fun x : U => ContinuousLinearMap.toSpanSingleton ℝ (g x)) ↔
      ∀ x : U, HasDerivAt (extension f) (g x) (x : ℝ) := by
  simp only [P, Set.mem_ofPred_eq, hasDerivAt_iff_hasFDerivAt]

/-- Step 3: on an open interval, bounded or not, the function `x ↦ ∫ t in c..x, g t` is an
antiderivative of the continuous `g`. -/
theorem integral_mem (hU : IsOpen U) (hI : U.OrdConnected) (hg : ContinuousOn g U) {c : ℝ}
    (hc : c ∈ U) : (fun x : U => ∫ t in c..(x : ℝ), g t) ∈
      P (fun x : U => ContinuousLinearMap.toSpanSingleton ℝ (g x)) := by
  rw [mem_P_iff]
  intro x
  rw [hasDerivAt_iff_hasFDerivAt,
    hasDerivativeAt_iff hU (F := fun y => ∫ t in c..y, g t) (fun _ => rfl),
    ← hasDerivAt_iff_hasFDerivAt]
  -- `ana.integral.fundamental-one` on the closed interval between `c` and `x`
  have hint : IntervalIntegrable g MeasureTheory.volume c x :=
    (hg.mono (hI.uIcc_subset hc x.2)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hg.stronglyMeasurableAtFilter hU x x.2) (hg.continuousAt (hU.mem_nhds x.2))

/-- Step 3: the difference of two values is the integral. -/
theorem integral_eq (hI : U.OrdConnected) (hg : ContinuousOn g U) {f : U → ℝ}
    (hf : f ∈ P (fun x : U => ContinuousLinearMap.toSpanSingleton ℝ (g x))) (x y : U) :
    f y - f x = ∫ t in (x : ℝ)..y, g t := by
  have hsub := hI.uIcc_subset x.2 y.2
  -- `ana.integral.fundamental-two`
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => mem_P_iff.1 hf ⟨t, hsub ht⟩) (hg.mono hsub).intervalIntegrable
  rw [key, extension_apply, extension_apply]

end interval

/-- `ana.linearise.antiderivatives.proof`. Parts (a), (b), (c) and the case of an interval. -/
theorem antiderivatives {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] {U : Set V} (hU : IsOpen U) (hc : Connected U)
    (hne : U.Nonempty) (g : U → V →L[𝕜] W) :
    ((P g).Nonempty →
    -- (a) shifts stay in `P`, with the two laws of an affine space
    ((∀ f ∈ P g, ∀ w, shift f w ∈ P g) ∧
      (∀ f ∈ P g, shift f 0 = f ∧ ∀ w w', shift (shift f w) w' = shift f (w + w')) ∧
      ∀ f₁ ∈ P g, ∀ f₂ ∈ P g, ∃! w : W, f₂ = shift f₁ w) ∧
    -- (b)
    (∀ (a : U) (w₀ : W), ∃! f, f ∈ P g ∧ f a = w₀) ∧
    -- (c)
    (∀ x y : U, ∀ f₁ ∈ P g, ∀ f₂ ∈ P g, f₂ y - f₂ x = f₁ y - f₁ x)) ∧
    -- one real variable; the interval is `(α, β)`, a half-line or the line
    (∀ (I : Set ℝ), IsOpen I → I.OrdConnected → I.Nonempty → ∀ G : ℝ → ℝ, ContinuousOn G I →
      Connected I ∧
      (P (fun x : I => ContinuousLinearMap.toSpanSingleton ℝ (G x))).Nonempty ∧
      ∀ f ∈ P (fun x : I => ContinuousLinearMap.toSpanSingleton ℝ (G x)),
        ∀ x y : I, x ≤ y → f y - f x = ∫ t in (x : ℝ)..y, G t) :=
  ⟨fun hP => ⟨⟨fun _ hf w => shift_mem hU hf w, fun f _ => ⟨shift_zero f, shift_shift f⟩,
      fun _ h₁ _ h₂ => exists_unique_shift hU hc hne h₁ h₂⟩,
    part_b hU hc hne hP,
    fun x y _ h₁ _ h₂ => part_c' hU hc hne h₁ h₂ x y⟩,
    fun _ hI ho ⟨_, hx⟩ _ hG => ⟨connected_of_isPreconnected ho.isPreconnected,
      ⟨_, integral_mem hI ho hG hx⟩, fun _ hf x y _ => integral_eq ho hG hf x y⟩⟩

/-! ### The witness: a step over a gap -/

/-- The function with the value `0` for `x < 0` and `1` for `x > 0`. -/
noncomputable def step (x : ℝ) : ℝ := if x < 0 then 0 else 1

/-- Around every `x ≠ 0` there is an interval on which `step` is constant. -/
theorem step_locally_constant {x : ℝ} (hx : x ≠ 0) :
    ∃ α β, x ∈ Ioo α β ∧ Ioo α β ⊆ {y : ℝ | y ≠ 0} ∧ ∀ y ∈ Ioo α β, step y = step x := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨x - 1, 0, ⟨by linarith, h⟩, fun y hy => ne_of_lt hy.2, fun y hy => ?_⟩
    rw [step, step, ite_eq_left hy.2, ite_eq_left h]
  · refine ⟨0, x + 1, ⟨h, by linarith⟩, fun y hy => ne_of_gt hy.1, fun y hy => ?_⟩
    rw [step, step, ite_eq_right (not_lt.2 hy.1.le), ite_eq_right (not_lt.2 h.le)]

theorem step_derivative {x : ℝ} (hx : x ≠ 0) : HasDerivAt step 0 x := by
  obtain ⟨α, β, hmem, -, hconst⟩ := step_locally_constant hx
  refine (hasDerivAt_const x (step x)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy using hconst y hy

/-- No path leads from `-1` to `1` through `U`. -/
theorem no_path (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = -1) (h1 : γ 1 = 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t = 0 :=
  intermediate_value_Icc zero_le_one hγ (by rw [h0, h1]; constructor <;> norm_num)

/-- `ln |x|` has the derivative `1 / x`. -/
theorem log_derivative {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun x => Real.log |x|) (1 / x) x := by
  simpa only [Real.log_abs, one_div] using Real.hasDerivAt_log hx

/-- Two antiderivatives of `1 / x` differ by a constant on each connected open piece. -/
theorem piece {F : ℝ → ℝ} (hF : ∀ x : ℝ, x ≠ 0 → HasDerivAt F (1 / x) x) {S : Set ℝ}
    (hS : IsOpen S) (hc : IsPreconnected S) (h0 : ∀ x ∈ S, x ≠ 0) {a : ℝ} (ha : a ∈ S) :
    ∀ x ∈ S, F x = Real.log |x| + (F a - Real.log |a|) := by
  have hzero : ∀ x ∈ S, HasFDerivAt (fun x => F x - Real.log |x|) (0 : ℝ →L[ℝ] ℝ) x := by
    intro x hx
    have h := (hF x (h0 x hx)).sub (log_derivative (h0 x hx))
    rw [sub_self] at h
    refine h.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  intro x hx
  have key := part_c hS (connected_of_isPreconnected hc) hzero a ha x hx
  linarith

/-- `ana.linearise.false-zero.witness`. The claim is false, with the remark on paths and the remark
on the antiderivatives of `1 / x`. -/
theorem false_zero :
    -- the function on `U = {x ≠ 0}`
    (IsOpen {x : ℝ | x ≠ 0} ∧ (∀ x ∈ {x : ℝ | x ≠ 0}, HasDerivAt step 0 x) ∧ step (-1) ≠ step 1) ∧
    -- so the claim is false
    (¬ ∀ U : Set ℝ, IsOpen U → ∀ f : ℝ → ℝ, (∀ x ∈ U, HasDerivAt f 0 x) →
      ∀ x ∈ U, ∀ y ∈ U, f x = f y) ∧
    -- no path in `U` from `-1` to `1`
    (¬ ∃ γ : ℝ → ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = -1 ∧ γ 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ {x : ℝ | x ≠ 0}) ∧
    -- `ln |x|` and `ln |x| + f x` have the derivative `1 / x`, but do not differ by one constant
    ((∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => Real.log |x|) (1 / x) x) ∧
      (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => Real.log |x| + step x) (1 / x) x) ∧
      ¬ ∃ c : ℝ, ∀ x : ℝ, x ≠ 0 → Real.log |x| + step x = Real.log |x| + c) ∧
    -- the antiderivatives of `1 / x` on `U` have two constants, one for each piece
    (∀ F : ℝ → ℝ, (∀ x : ℝ, x ≠ 0 → HasDerivAt F (1 / x) x) ↔
      ∃ c d : ℝ, (∀ x < 0, F x = Real.log |x| + c) ∧ ∀ x > 0, F x = Real.log |x| + d) := by
  have hopen : IsOpen {x : ℝ | x ≠ 0} := isOpen_ne
  have hval : step (-1) ≠ step 1 := by norm_num [step]
  refine ⟨⟨hopen, fun x hx => step_derivative hx, hval⟩, ?_, ?_, ⟨fun x hx => log_derivative hx,
    ?_, ?_⟩, ?_⟩
  · intro h
    exact hval (h _ hopen step (fun x hx => step_derivative hx) (-1) (by norm_num) 1 (by norm_num))
  · rintro ⟨γ, hγ, h0, h1, hU⟩
    obtain ⟨t, ht, hzero⟩ := no_path γ hγ h0 h1
    exact hU t ht hzero
  · intro x hx
    have h := (log_derivative hx).add (step_derivative hx)
    rwa [add_zero] at h
  · rintro ⟨c, hc⟩
    exact hval ((add_left_cancel (hc (-1) (by norm_num))).trans
      (add_left_cancel (hc 1 one_ne_zero)).symm)
  · intro F
    constructor
    · intro hF
      exact ⟨_, _, piece hF isOpen_Iio isPreconnected_Iio (fun x hx => ne_of_lt hx)
          (show (-1 : ℝ) ∈ Iio 0 by norm_num),
        piece hF (isOpen_Ioi (a := 0)) isPreconnected_Ioi (fun x hx => ne_of_gt hx)
          (show (1 : ℝ) ∈ Ioi 0 by norm_num)⟩
    · rintro ⟨c, d, hneg, hpos⟩ x hx
      rcases lt_or_gt_of_ne hx with h | h
      · refine ((log_derivative hx).add_const c).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Iio.mem_nhds h] with y hy using hneg y hy
      · refine ((log_derivative hx).add_const d).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioi (a := 0)).mem_nhds h] with y hy using hpos y hy

end Arche.Lessons.First.W5Linearise.Antiderivatives
