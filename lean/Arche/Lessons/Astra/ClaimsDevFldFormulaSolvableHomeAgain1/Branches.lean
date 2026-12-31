import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs

/-! All branches together have only countably many zeros.
A chain is a finite list of discs. At each step agreement on an overlap
determines the extendTo analytic function on its entire disc. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Branches

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.EntirePaths.Monodromy (spread)
open Filter Set Metric Topology TopologicalSpace

local notation "J" => unitInterval

lemma disc_open (d : Disc) : IsOpen (disc d) := isOpen_ball

lemma disc_convex (d : Disc) : Convex ℝ (disc d) := convex_ball _ _

lemma small {z : ℂ} {U : Set ℂ} (h : U ∈ 𝓝 z) : ∃ d : Disc, z ∈ disc d ∧ disc d ⊆ U := by
  obtain ⟨r, hr, hU⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨k, hk⟩ := (denseRange_denseSeq ℂ).exists_dist_lt z (half_pos hr)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ((show dist z (denseSeq ℂ k) < r/2 from hk))
  refine ⟨(k,q), hq, fun x hx => hU ?_⟩
  have hx' : dist x (denseSeq ℂ k) < (q:ℝ) := hx
  rw [Metric.mem_ball]
  linarith [dist_triangle_right x z (denseSeq ℂ k)]

lemma zeros {D : Set ℂ} {f : ℂ → ℂ} (hD : IsPreconnected D)
    (hf : AnalyticOnNhd ℂ f D) (hne : ¬EqOn f 0 D) :
    ({z | f z = 0} ∩ D).Countable := by
  have h := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hD).resolve_left hne
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin h)

def Live (c : Chart) :=
  IsOpen c.1 ∧ Convex ℝ c.1 ∧ AnalyticOnNhd ℂ c.2 c.1 ∧ ¬ EqOn c.2 0 c.1

def Link (c : Chart) (d : Disc) (g : ℂ → ℂ) :=
  AnalyticOnNhd ℂ g (disc d) ∧ EqOn g c.2 (disc d ∩ c.1)

open Classical in
noncomputable def extendTo (c : Chart) (d : Disc) : Chart :=
  (disc d, if h : ∃ g, Link c d g then h.choose else 0)

noncomputable def chain (c : Chart) : List Disc → Chart
  | [] => c
  | d :: ds => extendTo (chain c ds) d

def Reached (c : Chart) (x : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ ds, Live (chain c ds) ∧ x ∈ (chain c ds).1 ∧ f =ᶠ[𝓝 x] (chain c ds).2

lemma step {c : Chart} {x : ℂ} {f : ℂ → ℂ} {d : Disc}
    (h : Reached c x f) (hx : x ∈ disc d) (hf : AnalyticOnNhd ℂ f (disc d)) :
    ∀ y ∈ disc d, Reached c y f := by
  obtain ⟨ds, hc, hxc, e⟩ := h
  let p := chain c ds
  have hi : x ∈ disc d ∩ p.1 := ⟨hx, hxc⟩
  have cv := ((disc_convex d).inter hc.2.1).isPreconnected
  have he : Link p d f := ⟨hf,
    (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hc.2.2.1.mono inter_subset_right) cv hi e⟩
  have hn : Link p d (extendTo p d).2 := by
    have hex : ∃ g, Link p d g := ⟨f, he⟩
    simp only [extendTo, dite_eq_left hex]
    exact hex.choose_spec
  have ho : IsOpen (disc d ∩ p.1) := (disc_open d).inter hc.1
  have H := eventuallyEq_of_mem (ho.mem_nhds hi) hn.2
  have nonzero : ¬ EqOn (extendTo p d).2 0 (disc d) := by
    intro hz
    exact hc.2.2.2 (hc.2.2.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hc.2.1.isPreconnected hxc (H.symm.trans (eventuallyEq_of_mem ((disc_open d).mem_nhds hx) hz)))
  have eq := hf.eqOn_of_preconnected_of_eventuallyEq hn.1 (disc_convex d).isPreconnected hx
    (e.trans H.symm)
  exact fun y hy => ⟨d :: ds, ⟨disc_open d, disc_convex d, hn.1, nonzero⟩, hy,
    eventuallyEq_of_mem ((disc_open d).mem_nhds hy) eq⟩

lemma through {γ : J → ℂ} {U : J → ℂ → ℂ} {c : Chart}
    (hc : Continuous γ) (h : Along γ U) (h0 : Reached c (γ 0) (U 0)) :
    ∀ s, Reached c (γ s) (U s) := by
  refine spread (P := fun s => Reached c (γ s) (U s)) (fun s => ?_) h0
  obtain ⟨d, hd, ha⟩ := small (h.an s).eventually_analyticAt
  have hf : AnalyticOnNhd ℂ (U s) (disc d) := fun _ hz => ha hz
  filter_upwards [h.near s, (hc.continuousAt (x := s)).eventually
    ((disc_open d).mem_nhds hd)] with t e ht
  constructor
  · rintro ⟨ds, h1, h2, h3⟩
    exact step (c := c) ⟨ds, h1, h2, e.symm.trans h3⟩ ht hf _ hd
  · intro hs
    obtain ⟨ds, h1, h2, h3⟩ := step hs hd hf _ ht
    exact ⟨ds, h1, h2, e.trans h3⟩

/-- A *single* countable set, independent of the path, its starting point in D,
and the analytic continuation chosen. -/
theorem obstacles {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D) (cv : Convex ℝ D)
    (hf : AnalyticOnNhd ℂ f D) (hn : ¬ EqOn f 0 D) :
    ∃ E : Set ℂ, E.Countable ∧ ∀ (γ : J → ℂ) (U : J → ℂ → ℂ),
      Continuous γ → γ 0 ∈ D → Along γ U → U 0 =ᶠ[𝓝 (γ 0)] f →
      Clear E γ → ∀ s, U s (γ s) ≠ 0 := by
  let c : Chart := (D, f)
  let Z (ds) := {z | Live (chain c ds) ∧ (chain c ds).2 z = 0 ∧ z ∈ (chain c ds).1}
  refine ⟨⋃ ds, Z ds, countable_iUnion (fun ds => ?_), fun γ U hc h0 h e hγ s hz => ?_⟩
  · by_cases hv : Live (chain c ds)
    · exact (zeros hv.2.1.isPreconnected hv.2.2.1 hv.2.2.2).mono fun _ hz => hz.2
    · simp [Z, hv]
  · obtain ⟨ds, hv, hs, he⟩ := through (c := c) hc h ⟨[], ⟨hD, cv, hf, hn⟩, h0, e⟩ s
    exact hγ s (mem_iUnion.mpr ⟨ds, hv, he.self_of_nhds.symm.trans hz, hs⟩)

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Branches
