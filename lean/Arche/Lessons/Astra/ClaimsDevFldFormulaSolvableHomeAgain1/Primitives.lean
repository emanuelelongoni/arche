import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Paths

/-! Continuation of arbitrary primitives. There is no bound on the additive
periods, and no global integrability or single-valuedness assumption. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Primitives

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Paths
open Filter Set Metric Topology

local notation "J" => unitInterval

def Prim (x : ℂ) (f g : ℂ → ℂ) := ∀ᶠ z in 𝓝 x, HasDerivAt g (f z) z

variable {x y : ℂ} {f g h : ℂ → ℂ} {γ : J → ℂ} {U : J → ℂ → ℂ}

lemma Prim.an (p : Prim x f g) : AnalyticAt ℂ g x := by
  obtain ⟨r, hr, hp⟩ := Metric.eventually_nhds_iff_ball.mp p
  have hd : DifferentiableOn ℂ g (ball x r) :=
    fun z hz => (hp z hz).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_ball _ (mem_ball_self hr)

lemma Prim.shift (p : Prim x f g) (a : ℂ) : Prim x f (fun z => g z + a) :=
  p.mono fun _ hz => hz.add_const _

lemma Prim.congr (p : Prim x f g) (e : f =ᶠ[𝓝 x] h) : Prim x h g := by
  filter_upwards [p, e] with z hz he
  rwa [← he]

lemma Prim.diff (p : Prim x f g) (q : Prim x f h) :
    ∃ a : ℂ, g =ᶠ[𝓝 x] fun z => h z + a := by
  obtain ⟨r, hr, hq⟩ := Metric.eventually_nhds_iff_ball.mp (p.and q)
  obtain ⟨a, ha⟩ := isOpen_ball.exists_eq_add_of_deriv_eq (convex_ball x r).isPreconnected
    (f := g) (g := h) (𝕜 := ℂ)
    (fun z hz => (hq z hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz => (hq z hz).2.differentiableAt.differentiableWithinAt)
    (fun z hz => (hq z hz).1.deriv.trans (hq z hz).2.deriv.symm)
  exact ⟨_, eventuallyEq_of_mem (ball_mem_nhds x hr) ha⟩

lemma localPrimitive (hc : Continuous γ) (h : Along γ U) (s : J) :
    ∃ (S : Set J) (g : ℂ → ℂ), IsOpen S ∧ s ∈ S ∧ ∀ t ∈ S, Prim (γ t) (U t) g := by
  obtain ⟨r, hr, ha⟩ := Metric.eventually_nhds_iff_ball.mp (h.an s).eventually_analyticAt
  have hd : DifferentiableOn ℂ (U s) (ball (γ s) r) :=
    fun z hz => (ha z hz).differentiableAt.differentiableWithinAt
  obtain ⟨g, hg⟩ := hd.isExactOn_ball
  obtain ⟨S, hS, ho, hs⟩ := _root_.mem_nhds_iff.mp
    ((h.near s).and (hc.continuousAt.eventually (ball_mem_nhds _ hr)))
  refine ⟨S, g, ho, hs, fun t ht => ?_⟩
  have he : U t =ᶠ[𝓝 (γ t)] U s := (hS ht).1
  have hp : Prim (γ t) (U s) g := by
    filter_upwards [isOpen_ball.mem_nhds (show γ t ∈ ball (γ s) r from (hS ht).2)]
      with z hz using hg z hz
  exact hp.congr he.symm

def Until (γ : J → ℂ) (U : J → ℂ → ℂ) (g : ℂ → ℂ) (b : J) :=
  ∃ V : J → ℂ → ℂ, V 0 =ᶠ[𝓝 (γ 0)] g ∧
    ∀ s ≤ b, Prim (γ s) (U s) (V s) ∧ ∀ᶠ t in 𝓝 s, V t =ᶠ[𝓝 (γ t)] V s

/-- Extend across one interval by matching the additive constant at its left end. -/
lemma append {a b : J} (hc : Continuous γ) (ha : Until γ U g a)
    (hab : a ≤ b) (hh : ∀ s ∈ Icc a b, Prim (γ s) (U s) h) : Until γ U g b := by
  obtain ⟨V, h0, hv⟩ := ha
  obtain ⟨c, he⟩ := (hv a le_rfl).1.diff (hh a ⟨le_rfl, hab⟩)
  let W := fun s : J => if s ≤ a then V s else fun z => h z + c
  have hr (s : J) (hs : a ≤ s) : W s =ᶠ[𝓝 (γ s)] fun z => h z + c := by
    rcases hs.eq_or_lt with rfl | hs
    · simpa [W] using he
    · simp [W, not_le.mpr hs]
  refine ⟨W, by simpa [W, unitInterval.nonneg] using h0, fun s hs => ⟨?_, ?_⟩⟩
  · unfold W
    split_ifs with hsa
    · exact (hv s hsa).1
    · exact (hh s ⟨le_of_not_ge hsa, hs⟩).shift c
  · have l := piece (S := Iic a) isClosed_Iic γ W s (fun hsa => by
      filter_upwards [(hv s hsa).2] with t ht ht'
      simp only [W, ite_eq_left (show t ≤ a from ht'), ite_eq_left (show s ≤ a from hsa)]
      exact ht)
    have r := piece (S := Ici a) isClosed_Ici γ W s (fun hsa => by
      filter_upwards [hc.continuousAt.eventually (eventually_eventually_nhds.mpr (hr s hsa))]
        with t ht ht'
      exact (hr t ht').trans (EventuallyEq.symm ht))
    filter_upwards [l, r] with t ht kt
    exact (le_total t a).elim ht kt

lemma integrate (hc : Continuous γ) (h : Along γ U) (p : Prim (γ 0) (U 0) g) :
    ∃ V, Along γ V ∧ V 0 =ᶠ[𝓝 (γ 0)] g ∧ ∀ s, Prim (γ s) (U s) (V s) := by
  choose S k ho hm hk using localPrimitive hc h
  obtain ⟨t, h0, mt, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho
      (fun s _ => mem_iUnion.mpr ⟨s, hm s⟩)
  have ih (i) : Until γ U g (t i) := by
    induction i with
    | zero =>
      rw [h0]
      refine ⟨fun _ => g, .rfl, fun s hs => ?_⟩
      have e : s = 0 := le_antisymm hs (unitInterval.nonneg s)
      subst s
      exact ⟨p, Eventually.of_forall fun _ => .rfl⟩
    | succ i ih =>
      obtain ⟨j, hj⟩ := hsub i
      exact append hc ih (mt i.le_succ) (fun s hs => hk j s (hj hs))
  obtain ⟨V, hv, hV⟩ := ih n
  rw [hn n le_rfl] at hV
  exact ⟨V, ⟨fun s => (hV s unitInterval.le_one').1.an,
    fun s => (hV s unitInterval.le_one').2⟩, hv, fun s => (hV s unitInterval.le_one').1⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Primitives
