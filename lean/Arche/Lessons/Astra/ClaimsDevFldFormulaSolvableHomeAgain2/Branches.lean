import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Shared
import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Dust

/-! Countable exceptional sets for analytic continuation. A germ which
vanishes identically is treated separately from its isolated zeros. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Branches

open Set Metric Filter Topology
open scoped unitInterval
open Shared Arche.Lessons.EntirePaths

variable {f g : Fn} {a b : ℂ} {γ : I → ℂ} {F : I → Fn}

/-- Defined even for a representative having no regularity outside its disc. -/
def isolated (f : Fn) := {z : ℂ | f z = 0 ∧ ∀ᶠ y in 𝓝[≠] z, f y ≠ 0}

theorem isolated_countable (f : Fn) : (isolated f).Countable := by
  apply IsLindelof.of_coe.countable_of_isDiscrete
  refine isDiscrete_iff_nhdsNE.mpr fun z hz => inf_principal_eq_bot.mpr ?_
  exact hz.2.mono fun _ hy he => hy he.1

/-! A list of rational discs determines at most one continuation on the last
disc, by the identity theorem. We can choose one representative per list. -/

private abbrev Code := (ℚ × ℚ) × ℚ

private def extend (f : Fn) (c : Code) : Fn :=
  Classical.epsilon (fun v : Fn =>
    AnalyticOnNhd ℂ v (ball (Dust.gridPoint c.1) (c.2 : ℝ)) ∧ v =ᶠ[𝓝 (Dust.gridPoint c.1)] f)

private def chart (f : Fn) : List Code → Fn
  | [] => f
  | c :: l => extend (chart f l) c

private def Seen (f : Fn) (x : ℂ) (v : Fn) : Prop :=
  ∃ l, v =ᶠ[𝓝 x] chart f l

private lemma Seen.change {v : Fn} (h : Seen f a g) (e : v =ᶠ[𝓝 a] g) : Seen f a v := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, e.trans hl⟩

/-- On a smaller disc of analyticity one can transfer a known germ from
any point to any other point. Choose the next centre very close to the
known point, inside its agreement neighbourhood. -/
private lemma transfer {r : ℝ} (hr : 0 < r) (an : AnalyticOnNhd ℂ g (ball a r))
    {x y : ℂ} (hx : x ∈ ball a (r / 6)) (hy : y ∈ ball a (r / 6)) (h : Seen f x g) :
    Seen f y g := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨δ, hd, he⟩ := Metric.mem_nhds_iff.mp hl.eventuallyEq_nhds
  obtain ⟨_, hq, q, rfl⟩ :=
    Dust.roomBetweenTheDust.2.1 x (min (r / 6) δ) (lt_min (by positivity) hd)
  obtain ⟨hp, hd'⟩ := lt_min_iff.mp (mem_ball.mp hq)
  obtain ⟨s, hs₁, hs₂⟩ := exists_rat_btwn (show r / 2 < 2 * r / 3 by linarith)
  have near : dist (Dust.gridPoint q) a < r / 3 :=
    (dist_triangle _ x _).trans_lt (by linarith [mem_ball.mp hx])
  have far : y ∈ ball (Dust.gridPoint q) (s : ℝ) := by
    rw [mem_ball]
    exact (dist_triangle_right _ _ a).trans_lt (by linarith [mem_ball.mp hy])
  have pos : 0 < (s : ℝ) := by linarith
  have on : AnalyticOnNhd ℂ g (ball (Dust.gridPoint q) (s : ℝ)) :=
    an.mono (ball_subset_ball' (by linarith))
  have eq : g =ᶠ[𝓝 (Dust.gridPoint q)] chart f l := he hd'
  have ext : AnalyticOnNhd ℂ (extend (chart f l) (q, s)) (ball (Dust.gridPoint q) (s : ℝ)) ∧
      extend (chart f l) (q, s) =ᶠ[𝓝 (Dust.gridPoint q)] chart f l :=
    Classical.epsilon_spec (p := fun v : Fn =>
      AnalyticOnNhd ℂ v (ball (Dust.gridPoint q) (s : ℝ)) ∧
      v =ᶠ[𝓝 (Dust.gridPoint q)] chart f l) ⟨g, on, eq⟩
  have agree := on.eqOn_of_preconnected_of_eventuallyEq ext.1 isPreconnected_ball
    (mem_ball_self pos) (eq.trans ext.2.symm)
  exact ⟨(q, s) :: l, eventuallyEq_of_mem (isOpen_ball.mem_nhds far) agree⟩

private lemma seen_along (c : Continuous γ) (h : Along γ F) (e : F 0 =ᶠ[𝓝 (γ 0)] f)
    (t : I) : Seen f (γ t) (F t) := by
  refine Monodromy.spread (P := fun s => Seen f (γ s) (F s)) (fun s => ?_) (a := 0) ⟨[], e⟩ t
  obtain ⟨r, hr, hd⟩ := disc (h.hol s)
  have an := hd.analyticOnNhd isOpen_ball
  have hs := mem_ball_self (x := γ s) (show 0 < r / 6 by positivity)
  filter_upwards [h.near s, c.continuousAt.eventually (isOpen_ball.mem_nhds hs)] with u he hu
  exact ⟨fun k => transfer hr an hu hs (k.change he.symm),
    fun k => (transfer hr an hs hu k).change he⟩

/-- A nonzero germ stays a nonzero germ, even when its value is zero. -/
lemma nonzero_along (c : Continuous γ) (h : Along γ F) (e : F 0 =ᶠ[𝓝 (γ 0)] f)
    (ne : ¬ f =ᶠ[𝓝 (γ 0)] 0) (t : I) : ¬ F t =ᶠ[𝓝 (γ t)] 0 := by
  intro zero
  apply ne
  refine e.symm.trans (Monodromy.spread (P := fun s => F s =ᶠ[𝓝 (γ s)] 0) (fun s => ?_) zero 0)
  obtain ⟨r, hr, hd⟩ := disc (h.hol s)
  have hs := mem_ball_self (x := γ s) hr
  have equiv {x} (hx : x ∈ ball (γ s) r) :=
    Monodromy.germ isOpen_ball (convex_ball _ _) hd
      (show DifferentiableOn ℂ (0 : Fn) _ from differentiableOn_const 0) hx
  filter_upwards [h.near s, c.continuousAt.eventually (isOpen_ball.mem_nhds hs)] with u he hu
  rw [equiv hs, ← equiv hu]
  exact ⟨fun k => he.symm.trans k, fun k => he.trans k⟩

/-- One set works for all initial points, paths and continuations of f. -/
def exceptions (f : Fn) : Set ℂ := ⋃ l, isolated (chart f l)

theorem countable (f : Fn) : (exceptions f).Countable :=
  countable_iUnion fun _ => isolated_countable _

lemma avoids (c : Continuous γ) (h : Along γ F) (e : F 0 =ᶠ[𝓝 (γ 0)] f)
    (ne : ¬ f =ᶠ[𝓝 (γ 0)] 0) (safe : ∀ s, γ s ∉ exceptions f) (s : I) :
    F s (γ s) ≠ 0 := by
  intro zero
  obtain ⟨l, hl⟩ := seen_along c h e s
  apply safe s
  refine mem_iUnion.mpr ⟨l, hl.eq_of_nhds.symm.trans zero, ?_⟩
  exact ((h.hol s).congr hl).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun z => nonzero_along c h e ne s (hl.trans z))

lemma regular {α : Path a a} (h : Carry α f f) (ne : ¬ f =ᶠ[𝓝 a] 0)
    (safe : ∀ s, α s ∉ exceptions f) : RegularReturn α f := by
  obtain ⟨G, hG, e, k⟩ := h
  exact ⟨G, hG, e, k, avoids α.continuous hG (f := f) (by rwa [α.source])
    (by rwa [α.source]) safe⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Branches
