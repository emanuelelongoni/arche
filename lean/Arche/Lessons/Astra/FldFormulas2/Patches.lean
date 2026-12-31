import Arche.Lessons.Astra.FldFormulas2.Shared

/-! Countable control of the zeros encountered on all analytic continuations.
Encode successive overlapping analytic discs by finite words in a fixed basis. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Patches

open Set Metric Filter Topology
open scoped unitInterval
open Shared Arche.Lessons.EntirePaths.Monodromy

structure Patch where
  domain : Set ℂ
  fn : Fn
  op : IsOpen domain
  cv : Convex ℝ domain
  df : DifferentiableOn ℂ fn domain

variable {γ : I → ℂ} {F : I → Fn} {f g : Fn} {x y : ℂ} {j : Key} {P : Patch}

/-- An admissible next disc needs a genuine overlap. -/
def Extends (P : Patch) (j : Key) (f : Fn) :=
  DifferentiableOn ℂ f (basic ℂ j) ∧ (P.domain ∩ basic ℂ j).Nonempty ∧
  EqOn P.fn f (P.domain ∩ basic ℂ j)

open Classical in
def advance (P : Patch) (j : Key) : Patch :=
  if h : ∃ f, Extends P j f then
    ⟨basic ℂ j, h.choose, isOpen_ball, convex_ball _ _, h.choose_spec.1⟩
  else P

lemma extend_at (hx : x ∈ P.domain) (hx' : x ∈ basic ℂ j)
    (df : DifferentiableOn ℂ f (basic ℂ j)) (same : P.fn =ᶠ[𝓝 x] f)
    (hy : y ∈ basic ℂ j) : y ∈ (advance P j).domain ∧ (advance P j).fn =ᶠ[𝓝 y] f := by
  have o : IsOpen (P.domain ∩ basic ℂ j) := P.op.inter isOpen_ball
  have both : x ∈ P.domain ∩ basic ℂ j := ⟨hx, hx'⟩
  have h : ∃ g, Extends P j g :=
    ⟨f, df, ⟨x, both⟩, (germ o (P.cv.inter (convex_ball _ _)) (P.df.mono inter_subset_left)
      (df.mono inter_subset_right) both).mp same⟩
  rw [advance, dite_eq_left h]
  refine ⟨hy, ?_⟩
  have at_x : P.fn =ᶠ[𝓝 x] h.choose :=
    eventuallyEq_of_mem (o.mem_nhds both) h.choose_spec.2.2
  exact (germ isOpen_ball (convex_ball _ _) h.choose_spec.1 df hy).mpr
    ((germ isOpen_ball (convex_ball _ _) h.choose_spec.1 df hx').mp (at_x.symm.trans same))

def Reach (P : Patch) (x : ℂ) (f : Fn) : Prop :=
  ∃ w : List Key, x ∈ (w.foldl advance P).domain ∧ (w.foldl advance P).fn =ᶠ[𝓝 x] f

lemma Reach.next (h : Reach P x f) (hx : x ∈ basic ℂ j)
    (hy : y ∈ basic ℂ j) (df : DifferentiableOn ℂ g (basic ℂ j)) (eq : f =ᶠ[𝓝 x] g)
    {k : Fn} (e : g =ᶠ[𝓝 y] k) : Reach P y k := by
  obtain ⟨w, hw, hf⟩ := h
  obtain ⟨m, same⟩ := extend_at hw hx df (hf.trans eq) hy
  refine ⟨w ++ [j], ?_⟩
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact ⟨m, same.trans e⟩

lemma all_reached (u : Track γ F) (c : Continuous γ) (start : γ 0 ∈ P.domain)
    (eq : F 0 =ᶠ[𝓝 (γ 0)] P.fn) : ∀ t, Reach P (γ t) (F t) := by
  refine spread (P := fun t => Reach P (γ t) (F t)) (fun t => ?_)
    (a := 0) ⟨[], start, eq.symm⟩
  obtain ⟨r, hr, h⟩ := (u.analytic t).exists_ball_analyticOnNhd
  obtain ⟨j, hj, sub⟩ := basis ℂ (ball_mem_nhds _ hr)
  have df := h.differentiableOn.mono sub
  filter_upwards [u.same t, c.continuousAt.eventually (isOpen_ball.eventually_mem hj)]
    with s e hs
  exact ⟨fun h => h.next hs hj df e .rfl, fun h => h.next hj hs df .rfl e.symm⟩

def singles (f : Fn) := {z : ℂ | f z = 0 ∧ ∀ᶠ w in 𝓝[≠] z, f w ≠ 0}

lemma count_singles (f : Fn) : (singles f).Countable := by
  refine IsLindelof.of_coe.countable_of_isDiscrete (isDiscrete_iff_nhdsNE.mpr
    fun t ht => inf_principal_eq_bot.mpr ?_)
  filter_upwards [ht.2] with s h
  exact fun hs => h hs.1

def obstacles (P : Patch) := ⋃ w : List Key, singles (w.foldl advance P).fn

lemma count_obstacles (P : Patch) : (obstacles P).Countable :=
  countable_iUnion fun _ => count_singles _

/-- A nonzero germ never becomes the zero germ, in either direction. -/
lemma propagate (u : Track γ F) (c : Continuous γ) {t : I}
    (h : F t =ᶠ[𝓝 (γ t)] (fun _ => 0)) : ∀ s, F s =ᶠ[𝓝 (γ s)] (fun _ => 0) := by
  refine spread (P := fun s => F s =ᶠ[𝓝 (γ s)] (fun _ => 0)) (fun s => ?_) h
  obtain ⟨r, hr, hol⟩ := (u.analytic s).exists_ball_analyticOnNhd
  have test {z} (hz : z ∈ ball (γ s) r) :=
    germ isOpen_ball (convex_ball _ _) hol.differentiableOn
      (differentiableOn_const (c := (0 : ℂ))) hz
  filter_upwards [u.same s, c.continuousAt.eventually (ball_mem_nhds _ hr)] with v e hv
  have k := test (mem_ball_self hr)
  exact ⟨fun a => k.mpr ((test hv).mp (e.symm.trans a)),
    fun a => e.trans ((test hv).mpr (k.mp a))⟩

lemma clear (u : Track γ F) (c : Continuous γ) (start : γ 0 ∈ P.domain)
    (eq : F 0 =ᶠ[𝓝 (γ 0)] P.fn) (nz : ∃ z ∈ P.domain, P.fn z ≠ 0)
    (avoid : ∀ t, γ t ∉ obstacles P) (t : I) : F t (γ t) ≠ 0 := by
  intro zero
  have notZero : ¬ F t =ᶠ[𝓝 (γ t)] (fun _ => 0) := by
    intro e
    obtain ⟨z, hz, ne⟩ := nz
    exact ne ((germ P.op P.cv P.df (differentiableOn_const 0) start).mp
      (eq.symm.trans (propagate u c e 0)) hz)
  obtain ⟨w, hw, same⟩ := all_reached u c start eq t
  apply avoid t
  refine mem_iUnion.mpr ⟨w, same.self_of_nhds.trans zero, ?_⟩
  have ev := (u.analytic t).eventually_eq_zero_or_eventually_ne_zero.resolve_left notZero
  filter_upwards [ev, same.filter_mono nhdsWithin_le_nhds] with z ne e
  exact e.symm ▸ ne

end Arche.Lessons.Astra.FldFormulas2.Patches
