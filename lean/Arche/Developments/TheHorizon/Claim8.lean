import Arche.Developments.NowhereToMeet.Claim8
import Arche.Lessons.First.W5Near.Completion

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.ana.near.completion.the-horizon`, stated in the exercise
"Maps move along".

A completion is a map into a complete metric space that preserves distances and has a dense image.
The interval `J` of all `u` with `-1 < u < 1`, the map `back` from the line to it, which is
`h(x) = x/(1+|x|)`, and its inverse `k(u) = u/(1-|u|)` come from the certificate of `m8` of
`dev.ana.near.nested.nowhere-to-meet`.
-/

namespace Arche.Developments.TheHorizon.Claim8

open Arche.Lessons.First.W5Near
open Arche.Lessons.First.W5Near.SameLimits
open Arche.Developments.NowhereToMeet.Claim8

universe u v u' v' u'' v''

/-- `i : X → Y` is a completion of `X`. -/
structure IsCompletion {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] (i : X → Y) :
    Prop where
  complete : CompleteSpace Y
  isometry : Isometry i
  dense : DenseRange i

/-- `F` is continuous and continues `f`: `F(i(x)) = i'(f(x))`. -/
def Continues {X : Type u} {Y : Type v} {X' : Type u'} {Y' : Type v'} [MetricSpace Y]
    [MetricSpace Y'] (i : X → Y) (i' : X' → Y') (f : X → X') (F : Y → Y') : Prop :=
  Continuous F ∧ ∀ x, F (i x) = i' (f x)

section General

variable {X : Type u} {Y : Type v} {X' : Type u'} {Y' : Type v'} {X'' : Type u''} {Y'' : Type v''}
  [MetricSpace X] [MetricSpace Y] [MetricSpace X'] [MetricSpace Y'] [MetricSpace X'']
  [MetricSpace Y''] {i : X → Y} {i' : X' → Y'} {i'' : X'' → Y''}

/-- Part 1. The map `i' ∘ f` is uniformly continuous and goes into a complete space. -/
theorem exactly_one (hi : IsCompletion i) (hi' : IsCompletion i') {f : X → X'}
    (hf : UniformContinuous f) : ∃! F : Y → Y', Continues i i' f F := by
  have := hi'.complete
  obtain ⟨F, cF, eF, _, uF⟩ := Completion.exists_extension hi.isometry hi.dense
    (hi'.isometry.uniformContinuous.comp hf)
  exact ⟨F, ⟨cF, congrFun eF⟩, fun G hG => uF G hG.1 (funext hG.2)⟩

omit [MetricSpace X] [MetricSpace X'] [MetricSpace X''] in
/-- Two maps in a row continue two maps in a row. -/
theorem in_a_row {f : X → X'} {g : X' → X''} {F : Y → Y'} {G : Y' → Y''}
    (hF : Continues i i' f F) (hG : Continues i' i'' g G) : Continues i i'' (g ∘ f) (G ∘ F) :=
  ⟨hG.1.comp hF.1, fun x => by simp only [Function.comp_apply, hF.2, hG.2]⟩

/-- Part 2. Both maps continue `g ∘ f`, and there is only one that does. -/
theorem composite (hi : IsCompletion i) (hi'' : IsCompletion i'') {f : X → X'} {g : X' → X''}
    (hf : UniformContinuous f) (hg : UniformContinuous g) {F : Y → Y'} {G : Y' → Y''} {H : Y → Y''}
    (hF : Continues i i' f F) (hG : Continues i' i'' g G) (hH : Continues i i'' (g ∘ f) H) :
    H = G ∘ F :=
  (exactly_one hi hi'' (hg.comp hf)).unique hH (in_a_row hF hG)

omit [MetricSpace X'] in
/-- One side of part 3. If `g` undoes `f`, then `G` undoes `F`. -/
theorem undoes (hi : IsCompletion i) {f : X → X'} {g : X' → X} (hgf : g ∘ f = id)
    {F : Y → Y'} {G : Y' → Y} (hF : Continues i i' f F) (hG : Continues i' i g G) :
    G ∘ F = id := by
  have h := in_a_row hF hG
  rw [hgf] at h
  exact (exactly_one hi hi uniformContinuous_id).unique h ⟨continuous_id, fun _ => rfl⟩

/-- Part 3. -/
theorem bijective (hi : IsCompletion i) (hi' : IsCompletion i') {f : X → X'} {g : X' → X}
    (hg : UniformContinuous g) (hgf : g ∘ f = id) (hfg : f ∘ g = id) {F : Y → Y'}
    (hF : Continues i i' f F) : Function.Bijective F := by
  obtain ⟨G, hG, _⟩ := exactly_one hi' hi hg
  exact Function.bijective_iff_has_inverse.2
    ⟨G, congrFun (undoes hi hgf hF hG), congrFun (undoes hi' hfg hG hF)⟩

end General

/-- The interval with its two ends. -/
abbrev Closed : Type := Set.Icc (-1 : ℝ) 1

/-- The interval inside the interval with its ends. -/
def incl (u : J) : Closed := ⟨u, Set.Ioo_subset_Icc_self u.2⟩

/-- `[-1,1]` is a completion of the interval without its ends. -/
theorem incl_completion : IsCompletion incl where
  complete := isClosed_Icc.completeSpace_coe
  isometry := Isometry.of_dist_eq fun _ _ => rfl
  dense := by
    intro y
    rw [closure_subtype, ← Set.range_comp]
    have e : Set.range ((Subtype.val : Closed → ℝ) ∘ incl) = Set.Ioo (-1) 1 := Subtype.range_coe
    rw [e, closure_Ioo (by norm_num)]
    exact y.2

theorem id_completion : IsCompletion (id : ℝ → ℝ) :=
  ⟨inferInstance, isometry_id, denseRange_id⟩

/-- `h` does not increase distances. -/
theorem squeeze_le (x y : ℝ) : |squeeze x - squeeze y| ≤ |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  have m : squeeze y ≤ squeeze x := squeeze_strictMono.monotone h
  rw [abs_of_nonneg (sub_nonneg.2 m), abs_of_nonneg (sub_nonneg.2 h)]
  have px : 0 < 1 + |x| := by positivity
  have py : 0 < 1 + |y| := by positivity
  rw [squeeze, squeeze, div_sub_div _ _ px.ne' py.ne', div_le_iff₀ (mul_pos px py)]
  have more : 0 ≤ (x - y) * (|x| + |y| + |x| * |y|) :=
    mul_nonneg (sub_nonneg.2 h) (by positivity)
  rcases abs_cases x with ⟨hx, x0⟩ | ⟨hx, x0⟩ <;> rcases abs_cases y with ⟨hy, y0⟩ | ⟨hy, y0⟩ <;>
    rw [hx, hy] at more ⊢
  · linarith
  · have p : 0 ≤ (x - y) * (x * -y) := mul_nonneg (by linarith) (mul_nonneg x0 (by linarith))
    linarith [sq_nonneg x, sq_nonneg y]
  · linarith
  · linarith

/-- The claim `m8`. -/
theorem certificate :
    (∀ (X : Type u) (Y : Type v) (X' : Type u') (Y' : Type v') [MetricSpace X] [MetricSpace Y]
      [MetricSpace X'] [MetricSpace Y'] (i : X → Y) (i' : X' → Y'),
      IsCompletion i → IsCompletion i' → ∀ f : X → X', UniformContinuous f →
        -- 1. there is exactly one continuous map that continues `f`
        (∃! F : Y → Y', Continues i i' f F) ∧
        -- 2. the map of `g ∘ f` is the composite of the maps
        (∀ (X'' : Type u'') (Y'' : Type v'') [MetricSpace X''] [MetricSpace Y''] (i'' : X'' → Y''),
          IsCompletion i'' → ∀ g : X' → X'', UniformContinuous g →
            ∀ (F : Y → Y') (G : Y' → Y'') (H : Y → Y''), Continues i i' f F →
              Continues i' i'' g G → Continues i i'' (g ∘ f) H → H = G ∘ F) ∧
        -- 3. if `f` has a uniformly continuous inverse, the map is bijective
        ∀ g : X' → X, UniformContinuous g → Function.LeftInverse g f →
          Function.RightInverse g f → ∀ F : Y → Y', Continues i i' f F → Function.Bijective F) ∧
    -- `h` from the line to the interval is bijective, with a continuous inverse, and does not
    -- increase distances
    ((∀ x, (back x : ℝ) = x / (1 + |x|)) ∧ Function.LeftInverse k back ∧
      Function.RightInverse k back ∧ Continuous k ∧
      (∀ x y : ℝ, |(back x : ℝ) - back y| ≤ |x - y|) ∧ UniformContinuous back) ∧
    -- the line is its own completion, `[-1,1]` is one of the interval, and the continued map is
    -- not onto
    IsCompletion (id : ℝ → ℝ) ∧ IsCompletion incl ∧
    (∃! F : ℝ → Closed, Continues id incl back F) ∧
    ∀ F : ℝ → Closed, Continues id incl back F → ¬ Function.Surjective F := by
  have uc : UniformContinuous back :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      rw [NNReal.coe_one, one_mul]
      exact squeeze_le x y).uniformContinuous
  refine ⟨fun X Y X' Y' _ _ _ _ i i' hi hi' f hf => ⟨exactly_one hi hi' hf,
      fun X'' Y'' _ _ i'' hi'' g hg F G H hF hG hH => composite hi hi'' hf hg hF hG hH,
      fun g hg hgf hfg F hF => bijective hi hi' hg (funext hgf) (funext hfg) hF⟩,
    ⟨fun _ => rfl, k_back, back_k, ?_, squeeze_le, uc⟩, id_completion, incl_completion,
    exactly_one id_completion incl_completion uc, fun F hF onto => ?_⟩
  · exact continuous_iff_continuousAt.2 fun u =>
      (unsqueeze_continuousAt (abs_lt.2 u.2)).comp continuous_subtypeVal.continuousAt
  · -- the end 1 is not a value
    obtain ⟨x, hx⟩ := onto ⟨1, by norm_num, le_rfl⟩
    have h : (back x : ℝ) = 1 := congrArg Subtype.val ((hF.2 x).symm.trans hx)
    exact (back x).2.2.ne h

end Arche.Developments.TheHorizon.Claim8
