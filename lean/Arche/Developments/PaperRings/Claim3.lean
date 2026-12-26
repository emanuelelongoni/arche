import Arche.Lessons.LocalChoices.Torsor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

namespace Arche.Developments.PaperRings.Claim3

open TopologicalSpace Arche.Lessons.Sheaves Arche.Lessons.LocalChoices

/-!
Certificate for the claim `m3` of `dev.top.choices.classes.paper-rings`, stated in the section
"A problem and its solutions". Torsors are those of the atom `top.choices.torsor`, and
`constantSheaf ℝ ℝ` is the sheaf of the real functions on open sets of the line that are constant
near each point.
-/

/-- The function `g` on `U`, continued by `0` outside of `U`. Near a point of the open set `U` this
changes nothing, so it does not matter for derivatives there. -/
noncomputable def extend {U : Opens ℝ} (g : U → ℝ) : ℝ → ℝ := Function.extend Subtype.val g 0

theorem extend_apply {U : Opens ℝ} (g : U → ℝ) (x : U) : extend g x = g x :=
  Subtype.val_injective.extend_apply g 0 x

/-- The function `g` on the open set `U` has the derivative `f` at each point of `U`. -/
def Solves (f : ℝ → ℝ) {U : Opens ℝ} (g : U → ℝ) : Prop :=
  ∀ x : U, HasDerivAt (extend g) (f x) x

/-- The functions on `U` with the derivative `f`. -/
def Solutions (f : ℝ → ℝ) (U : Opens ℝ) : Type := {g : U → ℝ // Solves f g}

variable {f : ℝ → ℝ}

/-- Only the values near the point matter for the derivative. -/
theorem hasDerivAt_congr {U V : Opens ℝ} {g : U → ℝ} {g' : V → ℝ} {W : Opens ℝ} {x : ℝ}
    (hx : x ∈ W) (hU : W ≤ U) (hV : W ≤ V)
    (h : ∀ y (hy : y ∈ W), g ⟨y, hU hy⟩ = g' ⟨y, hV hy⟩) {d : ℝ} (hd : HasDerivAt (extend g) d x) :
    HasDerivAt (extend g') d x := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [W.2.mem_nhds hx] with y hy
  exact (extend_apply g' ⟨y, hV hy⟩).trans ((h y hy).symm.trans (extend_apply g ⟨y, hU hy⟩).symm)

theorem Solves.res {U V : Opens ℝ} (h : V ≤ U) {g : U → ℝ} (hg : Solves f g) :
    Solves f fun x : V => g ⟨x.1, h x.2⟩ := fun x =>
  hasDerivAt_congr x.2 h le_rfl (fun _ _ => rfl) (hg ⟨x.1, h x.2⟩)

/-- A function that has the derivative `f` near each point of `U` has it on `U`. -/
theorem Solves.glue {U : Opens ℝ} {g : U → ℝ} (H : ∀ x ∈ U, ∃ (V : Opens ℝ) (_ : x ∈ V) (h : V ≤ U),
    Solves f fun y : V => g ⟨y.1, h y.2⟩) : Solves f g := fun x => by
  obtain ⟨V, hx, h, hg⟩ := H x.1 x.2
  exact hasDerivAt_congr hx le_rfl h (fun _ _ => rfl) (hg ⟨x.1, hx⟩)

/-- Adding a function that is constant near each point does not change the derivative. -/
theorem Solves.add {U : Opens ℝ} {g a : U → ℝ} (hg : Solves f g) (ha : IsLocallyConstant a) :
    Solves f fun x => g x + a x := fun x => by
  have h := (hg x).add_const (a x)
  refine h.congr_of_eventuallyEq ?_
  obtain ⟨V, hV, hx, hVa⟩ := (IsLocallyConstant.iff_exists_open a).1 ha x
  filter_upwards [(U.2.isOpenMap_subtypeVal V hV).mem_nhds ⟨x, hx, rfl⟩]
  rintro _ ⟨y, hy, rfl⟩
  change extend _ y.1 = extend g y.1 + a x
  rw [extend_apply, extend_apply, hVa y hy]

/-- Two functions with the same derivative differ by one that is constant near each point. -/
theorem sub_locallyConstant {U : Opens ℝ} {g g' : U → ℝ} (hg : Solves f g) (hg' : Solves f g') :
    IsLocallyConstant fun x => g' x - g x := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 U.2 x.1 x.2
  refine ⟨Subtype.val ⁻¹' Metric.ball x.1 r, Metric.isOpen_ball.preimage continuous_subtypeVal,
    Metric.mem_ball_self hr, fun y hy => ?_⟩
  have hd (z) (hz : z ∈ Metric.ball x.1 r) :
      HasDerivAt (fun z => extend g' z - extend g z) 0 z := by
    simpa using (hg' ⟨z, hb hz⟩).fun_sub (hg ⟨z, hb hz⟩)
  have h := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x.1 r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv)
    hy (Metric.mem_ball_self hr)
  simpa only [extend_apply] using h

/-- On the whole line there is a solution, the integral of `f` from `0`. -/
theorem exists_solution (hf : Continuous f) : ∃ g : (⊤ : Opens ℝ) → ℝ, Solves f g := by
  refine ⟨fun x => ∫ t in (0 : ℝ)..x.1, f t, fun x => ?_⟩
  have h : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x.1) x.1 :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact extend_apply (U := ⊤) (fun x => ∫ t in (0 : ℝ)..x.1, f t) ⟨y, trivial⟩

/-- The functions with the derivative `f`, as a presheaf of sets. -/
def solutions (f : ℝ → ℝ) : SetPresheaf ℝ where
  sec := Solutions f
  res h g := ⟨fun x => g.1 ⟨x.1, h x.2⟩, g.2.res h⟩
  res_self _ _ := rfl
  res_res _ _ _ := rfl

/-- They are a sheaf. -/
theorem solutions_isSheaf (f : ℝ → ℝ) : (solutions f).IsSheaf := by
  intro ι W U hW hU s hs
  have hc : ∀ x : U, ∃ i, x.1 ∈ W i := fun x => by simpa using hU x.2
  choose c hc using hc
  have key : ∀ (x : U) (i) (hi : x.1 ∈ W i), (s (c x)).1 ⟨x.1, hc x⟩ = (s i).1 ⟨x.1, hi⟩ :=
    fun x i hi => congrFun (congrArg Subtype.val (hs (c x) i)) ⟨x.1, hc x, hi⟩
  refine ⟨⟨fun x => (s (c x)).1 ⟨x.1, hc x⟩, Solves.glue fun x hx =>
    ⟨W (c ⟨x, hx⟩), hc ⟨x, hx⟩, hW _, ?_⟩⟩, fun i => ?_, fun t ht => ?_⟩
  · convert (s (c ⟨x, hx⟩)).2 using 1
    funext y
    exact key ⟨y.1, hW _ y.2⟩ _ y.2
  · exact Subtype.ext (funext fun x => key ⟨x.1, hW i x.2⟩ i x.2)
  · exact Subtype.ext (funext fun x =>
      congrFun (congrArg Subtype.val (ht (c x))) ⟨x.1, hc x⟩)

/-- The torsor of the functions with the derivative `f`. -/
noncomputable def torsor (hf : Continuous f) : Torsor (constantSheaf ℝ ℝ) where
  toSetPresheaf := solutions f
  isSheaf := solutions_isSheaf f
  act g a := ⟨fun x => g.1 x + a.1 x, g.2.add a.2⟩
  act_zero g := Subtype.ext (funext fun x => add_zero (g.1 x))
  act_act g a b := Subtype.ext (funext fun x => add_assoc (g.1 x) (a.1 x) (b.1 x))
  res_act _ _ _ := rfl
  exists_diff g g' := ⟨⟨fun x => g'.1 x - g.1 x, sub_locallyConstant g.2 g'.2⟩,
    Subtype.ext (funext fun x => (add_sub_cancel (g.1 x) (g'.1 x)).symm), fun _ ha =>
      Subtype.ext (funext fun x => eq_sub_of_add_eq' (congrFun (congrArg Subtype.val ha) x).symm)⟩
  cover _ := ⟨⊤, trivial, (exists_solution hf).elim fun g hg => ⟨⟨g, hg⟩⟩⟩

/-- The claim `m3`. -/
theorem certificate (f : ℝ → ℝ) (hf : Continuous f) :
    -- a solution stays one if a function that is constant near each point is added, and any two
    -- solutions over the same `U` differ by exactly one such function
    (∀ (U : Opens ℝ) (g a : U → ℝ), Solves f g → IsLocallyConstant a →
      Solves f fun x => g x + a x) ∧
    (∀ (U : Opens ℝ) (g g' : U → ℝ), Solves f g → Solves f g' →
      ∃! a : U → ℝ, IsLocallyConstant a ∧ ∀ x, g' x = g x + a x) ∧
    -- near each point there is a solution
    (∀ x : ℝ, ∃ U : Opens ℝ, x ∈ U ∧ ∃ g : U → ℝ, Solves f g) ∧
    -- restrictions of solutions are solutions, and solutions over the members of a family of open
    -- sets that agree wherever two of the sets meet come from exactly one solution over the union
    (∀ (U V : Opens ℝ) (h : V ≤ U) (g : U → ℝ), Solves f g →
      Solves f fun x : V => g ⟨x.1, h x.2⟩) ∧
    (∀ (ι : Type) (W : ι → Opens ℝ) (g : ∀ i, W i → ℝ), (∀ i, Solves f (g i)) →
      (∀ i j x (hi : x ∈ W i) (hj : x ∈ W j), g i ⟨x, hi⟩ = g j ⟨x, hj⟩) →
      ∃! t : ↥(⨆ i, W i) → ℝ, Solves f t ∧
        ∀ i x (hi : x ∈ W i), t ⟨x, le_iSup W i hi⟩ = g i ⟨x, hi⟩) ∧
    -- all together: there is a torsor under the sheaf of the functions that are constant near each
    -- point whose sections over `U` are the solutions over `U`, with the usual restriction, and on
    -- which this sheaf acts by addition
    ∃ (T : Torsor (constantSheaf ℝ ℝ)) (e : ∀ U, T.sec U ≃ Solutions f U),
      (∀ (U V : Opens ℝ) (h : V ≤ U) (t : T.sec U) (x : V),
        (e V (T.res h t)).1 x = (e U t).1 ⟨x.1, h x.2⟩) ∧
      ∀ (U : Opens ℝ) (t : T.sec U) (a : (constantSheaf ℝ ℝ).sec U) (x : U),
        (e U (T.act t a)).1 x = (e U t).1 x + a.1 x := by
  refine ⟨fun U g a hg ha => hg.add ha, fun U g g' hg hg' => ?_,
    fun x => ⟨⊤, trivial, exists_solution hf⟩, fun U V h g hg => hg.res h,
    fun ι W g hg h => ?_, torsor hf, fun U => Equiv.refl _, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩
  · exact ⟨fun x => g' x - g x, ⟨sub_locallyConstant hg hg', fun x => by ring⟩,
      fun a ha => funext fun x => by linarith [ha.2 x]⟩
  · obtain ⟨t, ht, ht'⟩ := solutions_isSheaf f ι W (⨆ i, W i) (le_iSup W) le_rfl
      (fun i => ⟨g i, hg i⟩) fun i j => Subtype.ext (funext fun x => h i j x.1 x.2.1 x.2.2)
    refine ⟨t.1, ⟨t.2, fun i x hi => congrFun (congrArg Subtype.val (ht i)) ⟨x, hi⟩⟩,
      fun t' h' => congrArg Subtype.val (ht' ⟨t', h'.1⟩ fun i =>
        Subtype.ext (funext fun x => h'.2 i x.1 x.2))⟩

end Arche.Developments.PaperRings.Claim3
