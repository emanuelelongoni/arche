import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Lines
import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Dust

/-! Rerouting a parameter path off a countable set without changing the
endpoints of any of the five lifts. The old path can go through the set. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Rerouting

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Dust (avoid)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Paths (clear_trans)
open Arche.Lessons.EntirePaths.Monodromy (spread)
open Arche.Lessons.ComplexDynamics.Koenigs (inverse)
open Arche.Lessons.Next.N3Radicals.Star
open Filter Set Metric Topology

local notation "J" => unitInterval

noncomputable section

variable {E W : Set ℂ} {x y : ℂ}

lemma detour (he : E.Countable) (ho : IsOpen W) (cv : Convex ℝ W)
    (hx : x ∈ W) (hy : y ∈ W) (nx : x ∉ E) (ny : y ∉ E) :
    ∃ p : Path x y, Clear E p ∧ ∀ s, p s ∈ W := by
  by_cases e : x = y
  · subst y
    exact ⟨Path.refl _, fun _ => nx, fun _ => hx⟩
  have hm : (x+y)/2 ∈ W := by
    convert cv.midpoint_mem hx hy using 1
    rw [midpoint_eq_smul_add, Complex.real_smul, invOf_eq_inv]
    push_cast
    ring
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hm)
  obtain ⟨r, hr, d⟩ := avoid he nx ny e hε
  have hwr := h hr
  let p := (Path.segment x r).trans (Path.segment r y)
  have rg : range p = segment ℝ x r ∪ segment ℝ r y := by
    rw [Path.trans_range, Path.range_segment, Path.range_segment]
  have hw : range p ⊆ W := rg ▸ union_subset (cv.segment_subset hx hwr) (cv.segment_subset hwr hy)
  exact ⟨p, fun s => disjoint_left.mp d (rg ▸ (show p s ∈ range p from ⟨s,rfl⟩)), fun s => hw ((show p s ∈ range p from ⟨s,rfl⟩))⟩

def Q (v : ℂ) : ℂ := 5*v - v^5

lemma root {v t : ℂ} : (fam 5 t).IsRoot v ↔ Q v = t := by
  rw [root_iff, Q]
  norm_num only [Nat.cast_ofNat]
  constructor <;> intro h <;> linear_combination -h

lemma simple {v t : ℂ} (ht : t ∈ B 5) (hv : Q v = t) :
    AnalyticAt ℂ Q v ∧ deriv Q v ≠ 0 := by
  have hn : v^4 ≠ 1 := by
    intro h
    apply (compl_B (by decide : 2 ≤ 5)).mpr _ ht
    refine ⟨v, h, ?_⟩
    rw [← hv, Q, pow_succ, h]
    norm_num
    ring
  have hd : HasDerivAt Q (5 * 1 - (5:ℂ) * v^4) v := by
    unfold Q
    simpa [Pi.sub_def] using ((hasDerivAt_id' v).const_mul (5:ℂ)).sub (hasDerivAt_pow 5 v)
  refine ⟨(analyticAt_const.mul analyticAt_id).sub (analyticAt_id.pow _), ?_⟩
  rw [hd.deriv, ← mul_sub]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hn.symm)

variable {ι : Type} [Finite ι] {u : ι → C(J, ℂ)} {γ : J → ℂ}

def Patch (W : Set ℂ) (k : ι → ℂ → ℂ) :=
  IsOpen W ∧ Convex ℝ W ∧ ∀ z ∈ W, ∀ i, AnalyticAt ℂ (k i) z ∧ Q (k i z) = z

/-- All the local inverse branches can be chosen on a common ball. -/
lemma patch (hc : Continuous γ) (hb : ∀ t, γ t ∈ B 5)
    (hu : ∀ i t, Q (u i t) = γ t) (s : J) :
    ∃ W k, Patch W k ∧ ∀ᶠ t in 𝓝 s, γ t ∈ W ∧ ∀ i, k i (γ t) = u i t := by
  have ex (i) : ∃ k : ℂ → ℂ, AnalyticAt ℂ k (γ s) ∧
      (∀ᶠ z in 𝓝 (γ s), Q (k z) = z) ∧ ∀ᶠ t in 𝓝 s, k (γ t) = u i t := by
    obtain ⟨a, d⟩ := simple (hb s) (hu i s)
    obtain ⟨k, ak, _, _, l, r⟩ := inverse a d
    rw [hu] at ak r
    refine ⟨k, ak, r, ?_⟩
    filter_upwards [(u i).continuous.continuousAt.eventually l] with t ht
    rw [← hu i t]
    exact ht
  choose k a r hv using ex
  have h : ∀ᶠ z in 𝓝 (γ s), ∀ i, AnalyticAt ℂ (k i) z ∧ Q (k i z) = z :=
    eventually_all.mpr fun i => (a i).eventually_analyticAt.and (r i)
  obtain ⟨δ, hd, hh⟩ := Metric.eventually_nhds_iff_ball.mp h
  exact ⟨ball (γ s) δ, k, ⟨isOpen_ball, convex_ball _ _, hh⟩,
    (hc.continuousAt.eventually (ball_mem_nhds _ hd)).and (eventually_all.mpr hv)⟩

lemma overlap {V : Set ℂ} {k l : ι → ℂ → ℂ} {z : ℂ}
    (he : E.Countable) (p : Patch W k) (q : Patch V l) (hz : z ∈ B 5)
    (h : z ∈ W) (h' : z ∈ V) (a : ∀ i, k i z = l i z) :
    ∃ w ∈ W, w ∈ V ∧ w ∉ E ∧ ∀ i, k i w = l i w := by
  have both := inter_mem (p.1.mem_nhds h) (q.1.mem_nhds h')
  have e : ∀ᶠ w in 𝓝 z, ∀ i, k i w = l i w := by
    refine eventually_all.mpr fun i => ?_
    have hk := p.2.2 z h i
    have hl := q.2.2 z h' i
    obtain ⟨an, hd⟩ := simple hz hk.2
    obtain ⟨m, _, _, _, left, _⟩ := inverse an hd
    have left' := left
    rw [a i] at left'
    filter_upwards [both, hk.1.continuousAt.eventually left, hl.1.continuousAt.eventually left']
      with w hw h₁ h₂
    exact h₁.symm.trans ((congrArg m ((p.2.2 w hw.1 i).2.trans (q.2.2 w hw.2 i).2.symm)).trans h₂)
  obtain ⟨w, ⟨⟨hw, hw'⟩, eq⟩, hw''⟩ :=
    mem_closure_iff_nhds.mp (he.dense_compl ℝ z) _ (inter_mem both e)
  exact ⟨w, hw, hw', hw'', eq⟩

/-- Reach every allowable point in a patch, with a prescribed starting tuple. -/
def Reach (E : Set ℂ) (x : ℂ) (a : ι → ℂ) (W : Set ℂ) (k : ι → ℂ → ℂ) :=
  ∀ z ∈ W, z ∉ E → ∃ p : Path x z, Clear E p ∧ ∀ i, Moves 5 p (a i) (k i z)

omit [Finite ι] in
lemma extend {a : ι → ℂ} {k : ι → ℂ → ℂ} (he : E.Countable) (h : Patch W k)
    (hy : y ∈ W) (ny : y ∉ E) (u : ∃ p : Path x y, Clear E p ∧ ∀ i, Moves 5 p (a i) (k i y)) :
    Reach E x a W k := by
  obtain ⟨p, cp, hp⟩ := u
  intro z hz nz
  obtain ⟨q, cq, hq⟩ := detour he h.1 h.2.1 hy hz ny nz
  refine ⟨p.trans q, clear_trans.mpr ⟨cp, cq⟩, fun i => moves_trans id (hp i) ?_⟩
  have hc : Continuous (k i ∘ q) := continuous_iff_continuousAt.mpr fun s =>
    (h.2.2 _ (hq s) i).1.continuousAt.comp q.continuous.continuousAt
  exact ⟨⟨_, hc⟩, by simp, by simp, fun t => root.mpr (h.2.2 _ (hq t) i).2⟩

lemma reroute (he : E.Countable) (hc : Continuous γ) (hb : ∀ t, γ t ∈ B 5)
    (h0 : γ 0 = x) (h1 : γ 1 = y) (nx : x ∉ E) (ny : y ∉ E)
    (hu : ∀ i t, (fam 5 (γ t)).IsRoot (u i t)) :
    ∃ p : Path x y, Clear E p ∧ ∀ i, Moves 5 p (u i 0) (u i 1) := by
  choose W k patch' nh using patch hc hb (u := u) (fun i t => root.mp (hu i t))
  have atTime (t) := (nh t).self_of_nhds
  let R (t : J) := Reach E x (fun i => u i 0) (W t) (k t)
  have h : ∀ t, ∀ᶠ s in 𝓝 t, (R s ↔ R t) := by
    intro t
    filter_upwards [nh t] with s hs
    obtain ⟨w, hw, hw', nw, e⟩ := overlap he (patch' s) (patch' t) (hb s) (atTime s).1 hs.1
      (fun i => ((atTime s).2 i).trans (hs.2 i).symm)
    constructor
    · intro h
      obtain ⟨p, cp, hp⟩ := h w hw nw
      exact extend he (patch' t) hw' nw ⟨p, cp, fun i => by rw [← e i]; exact hp i⟩
    · intro h
      obtain ⟨p, cp, hp⟩ := h w hw' nw
      exact extend he (patch' s) hw nw ⟨p, cp, fun i => by rw [e i]; exact hp i⟩
  have i0 := atTime 0
  have i1 := atTime 1
  rw [h0] at i0
  rw [h1] at i1
  have r : R 0 := by
    refine extend he (patch' 0) i0.1 nx ⟨Path.refl _, fun _ => nx, fun i => ?_⟩
    rw [i0.2]
    exact ⟨ContinuousMap.const J _, rfl, rfl, fun _ => by simpa [h0] using hu i 0⟩
  obtain ⟨p, cp, hp⟩ := spread h r 1 y i1.1 ny
  exact ⟨p, cp, fun i => by rw [← i1.2 i]; exact hp i⟩

end
end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Rerouting
