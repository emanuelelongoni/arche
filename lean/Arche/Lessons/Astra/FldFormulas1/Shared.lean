import Arche.Lessons.EntirePaths.Monodromy
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Local representatives of analytic continuations. A representative is used only
as a germ at the current point of the path. The equivalence below restores the
centred discs in the library definition of continuation. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Shared
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.EntirePaths.Shared
open Arche.Lessons.EntirePaths.Monodromy (onePath)

abbrev Fn := ℂ → ℂ
abbrev Family := I → Fn

/-- Count the isolated zeros by intersecting with compact subdiscs. -/
theorem countableZeros {c : ℂ} {r : ℝ} {f : Fn}
    (hf : AnalyticOnNhd ℂ f (ball c r)) (hn : ¬ EqOn f 0 (ball c r)) :
    {z ∈ ball c r | f z = 0}.Countable := by
  have h := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_ball c r).isPreconnected).resolve_left hn
  let Z (q : ℚ) := closedBall c (q : ℝ) \ {z | f z ≠ 0}
  have fin (q : ℚ) (hq : (q : ℝ) < r) : (Z q).Finite :=
    (isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono (closedBall_subset_ball hq) h)
  refine ((Set.to_countable {q : ℚ | (q : ℝ) < r}).biUnion
    (t := fun q _ => Z q) fun q hq => (fin q hq).countable).mono ?_
  rintro z ⟨hz, hzero⟩
  obtain ⟨q, hq, hr⟩ := exists_rat_btwn (mem_ball.mp hz)
  exact mem_iUnion₂.mpr ⟨q, hr, mem_closedBall.mpr hq.le, fun hne => hne hzero⟩

/-- The locally coherent germs along a path. -/
structure Follows (γ : I → ℂ) (F : Family) : Prop where
  analytic : ∀ t, AnalyticAt ℂ (F t) (γ t)
  near : ∀ t, ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s)] F t

variable {γ : I → ℂ} {F G : Family} {f g h : Fn} {a b c : ℂ}
  {p : Path a b} {q : Path b c}

theorem follows_iff (hc : Continuous γ) :
    (Follows γ F ∧ F 0 =ᶠ[𝓝 (γ 0)] f) ↔ ∃ r, Continuation f γ F r := by
  constructor
  · rintro ⟨H, e⟩
    choose r hr an using fun t =>
      Metric.eventually_nhds_iff_ball.mp (H.analytic t).eventually_analyticAt
    exact ⟨r, hr, fun t z hz => (an t z hz).differentiableAt.differentiableWithinAt, e,
      fun t => (hc.continuousAt.eventually (ball_mem_nhds _ (hr t))).and (H.near t)⟩
  · rintro ⟨r, H⟩
    exact ⟨⟨fun t => (H.hol t).analyticOnNhd isOpen_ball _ (mem_ball_self (H.pos t)),
      fun t => (H.near t).mono fun _ e => e.2⟩, H.start⟩

theorem Follows.reparam (H : Follows γ F) {w : I → I} (hw : Continuous w) :
    Follows (γ ∘ w) (F ∘ w) :=
  ⟨fun t => H.analytic (w t), fun t => hw.continuousAt.eventually (H.near (w t))⟩

/-- Continue the germ of f at a to the germ of g at b. -/
def Along (p : Path a b) (f g : Fn) : Prop :=
  ∃ F : Family, Follows p F ∧ F 0 =ᶠ[𝓝 a] f ∧ F 1 =ᶠ[𝓝 b] g

theorem along_iff :
    Along p f g ↔ ∃ F r, Continuation f p F r ∧ F 1 =ᶠ[𝓝 b] g := by
  constructor
  · rintro ⟨F, H, e, k⟩
    obtain ⟨r, hr⟩ := (follows_iff p.continuous).mp
      (show Follows p F ∧ F 0 =ᶠ[𝓝 (p 0)] f from ⟨H, by rwa [p.source]⟩)
    exact ⟨F, r, hr, k⟩
  · rintro ⟨F, r, H, k⟩
    obtain ⟨hF, h0⟩ := (follows_iff p.continuous).mpr ⟨r, H⟩
    rw [p.source] at h0
    exact ⟨F, hF, h0, k⟩

theorem Along.unique (H : Along p f g) (K : Along p f h) : g =ᶠ[𝓝 b] h := by
  obtain ⟨_, _, hF, e⟩ := along_iff.mp H
  obtain ⟨_, _, hG, k⟩ := along_iff.mp K
  have m := onePath hF hG
  rw [p.target] at m
  exact e.symm.trans (m.trans k)

theorem Along.symm (H : Along p f g) : Along p.symm g f := by
  obtain ⟨F, hF, e, k⟩ := H
  refine ⟨F ∘ unitInterval.symm, hF.reparam (by fun_prop), ?_, ?_⟩
  · simpa using k
  · simpa using e

theorem Along.trans (H : Along p f g) (K : Along q g h) : Along (p.trans q) f h := by
  obtain ⟨F, hF, e₀, e₁⟩ := H
  obtain ⟨G, hG, k₀, k₁⟩ := K
  let l : I → I := fun t => projIcc 0 1 zero_le_one (2 * t.1)
  let r : I → I := fun t => projIcc 0 1 zero_le_one (2 * t.1 - 1)
  let J : Family := fun t => if t.1 ≤ 1/2 then F (l t) else G (r t)
  have cl : Continuous l := by unfold l; fun_prop
  have cr : Continuous r := by unfold r; fun_prop
  have left {t : I} (ht : t.1 ≤ 1/2) : p.trans q t = p (l t) := by
    simp only [Path.trans, Path.coe_mk_mk, Function.comp_apply, ht, ite_true]
    rfl
  have right {t : I} (ht : ¬ t.1 ≤ 1/2) : p.trans q t = q (r t) := by
    simp only [Path.trans, Path.coe_mk_mk, Function.comp_apply, ht, ite_false]
    rfl
  refine ⟨J, ⟨fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
  · by_cases ht : t.1 ≤ 1/2
    · simp only [J, ht, ite_true, left ht]; exact hF.analytic _
    · simp only [J, ht, ite_false, right ht]; exact hG.analytic _
  · rcases lt_trichotomy t.1 (1/2) with ht | ht | ht
    · have low : ∀ᶠ s : I in 𝓝 t, s.1 < 1/2 :=
        (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds ht
      filter_upwards [low, cl.continuousAt.eventually (hF.near (l t))] with s hs k
      simp only [J, hs.le, ht.le, ite_true, left hs.le]; exact k
    · have hl : l t = 1 := by ext; simp [l, ht]
      have hr : r t = 0 := by ext; simp [r, ht]
      have glue : G (r t) =ᶠ[𝓝 (q (r t))] F (l t) := by
        rw [hl, hr, q.source]; exact k₀.trans e₁.symm
      have nb := (q.continuous.comp cr).continuousAt.eventually glue.eventuallyEq_nhds
      filter_upwards [cl.continuousAt.eventually (hF.near (l t)),
        cr.continuousAt.eventually (hG.near (r t)), nb] with s sl sr se
      by_cases hs : s.1 ≤ 1/2
      · simp only [J, hs, ht.le, ite_true, left hs]; exact sl
      · simp only [J, hs, ht.le, ite_true, ite_false, right hs]; exact sr.trans se
    · have high : ∀ᶠ s : I in 𝓝 t, 1/2 < s.1 :=
        (isOpen_lt continuous_const continuous_subtypeVal).mem_nhds ht
      filter_upwards [high, cr.continuousAt.eventually (hG.near (r t))] with s hs k
      simp only [J, not_le.mpr hs, not_le.mpr ht, ite_false, right (not_le.mpr hs)]
      exact k
  · have hl : l 0 = 0 := by ext; simp [l]
    simpa [J, hl] using e₀
  · have hr : r 1 = 1 := by ext; norm_num [r]
    have hn : ¬ ((1:I):ℝ) ≤ 1/2 := by norm_num
    simpa only [J, hn, ite_false, hr] using k₁

end Arche.Lessons.Astra.FldFormulas1.Shared
