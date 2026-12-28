import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Parity

/-! The zero side picks a unique normal. Locally it is either the normalized gradient everywhere, or its negative everywhere. This proves continuity on the whole surface, without assuming connectedness. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Outside

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Boxes Vertical Parity
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


open Submanifolds
variable {S : Type} [TopologicalSpace S] [ChartedSpace P S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S] [SecondCountableTopology S]
variable {F : S → E} {D : E → ℕ} (B : Box (range F))
  (sm : ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ F)
  (inj : ∀ p : S, Injective (mfderiv (𝓡 2) 𝓘(ℝ,E) F p))
  (C : Counts F D)

/-- Unit outward normal. The condition about pointing to degree zero
includes actually going into the complement. -/
def Good (F : S → E) (D : E → ℕ) (p : S) (v : E) :=
  ‖v‖ = 1 ∧ (∀ w, ⟪v,T F p w⟫ = 0) ∧
  ∀ᶠ t : ℝ in 𝓝[>] 0, F p + t • v ∉ range F ∧ D (F p + t • v) = 0

lemma near_high {p : S} (hp : F p ∈ B.ψ.source) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, F p + t • B.n (F p) ∈ B.high :=
  B.toward hp ⟨p,rfl⟩ (B.outward hp)

lemma near_low {p : S} (hp : F p ∈ B.ψ.source) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, F p + t • (-B.n (F p)) ∈ B.low :=
  B.away hp ⟨p,rfl⟩ (by rw [inner_neg_right]; exact neg_neg_of_pos (B.outward hp))

include sm inj C

lemma field {p : S} (hp : F p ∈ B.ψ.source) :
    ∃ n : E → E, ContinuousOn n B.ψ.source ∧
      ∀ q : S, F q ∈ B.ψ.source → ∀ v, Good F D q v ↔ v = n (F q) := by
  obtain ⟨t,ht⟩ := (near_high B hp).exists
  obtain ⟨u,hu⟩ := (near_low B hp).exists
  have neq := different B sm inj C hp ht hu
  have cont : ContinuousOn B.n B.ψ.source := fun _ h => (B.n_cont h).continuousWithinAt
  have orth {q : S} (h : F q ∈ B.ψ.source) (w : P) : ⟪B.n (F q),T F q w⟫ = 0 := by
    rw [Box.n,real_inner_smul_left,perp sm B h,mul_zero]
  rcases C.binary (F p + t • B.n (F p)) with a|a
  · refine ⟨B.n,cont,fun q h v => ⟨fun g => ?_,fun e => ?_⟩⟩
    · rcases alternatives sm inj B h v g.1 g.2.1 with e|e
      · exact e
      · subst v
        obtain ⟨s,hs,_,z⟩ := ((near_low B h).and g.2.2).exists
        exact (neq (a.trans (z.symm.trans (below B C hs hu)))).elim
    · subst v
      refine ⟨B.unit h,orth h,?_⟩
      filter_upwards [near_high B h] with s hs using ⟨B.off_high hs,(above B C hs ht).trans a⟩
  · have b := (C.binary (F p + u • (-B.n (F p)))).resolve_right
      (fun e => neq (a.trans e.symm))
    refine ⟨fun x => -B.n x,cont.neg,fun q h v => ⟨fun g => ?_,fun e => ?_⟩⟩
    · rcases alternatives sm inj B h v g.1 g.2.1 with e|e
      · subst v
        obtain ⟨s,hs,_,z⟩ := ((near_high B h).and g.2.2).exists
        exact (neq ((above B C ht hs).trans (z.trans b.symm))).elim
      · exact e
    · subst v
      refine ⟨(norm_neg _).trans (B.unit h),fun w => ?_,?_⟩
      · rw [inner_neg_left,orth h,neg_zero]
      filter_upwards [near_low B h] with s hs using ⟨B.off_low hs,(below B C hs hu).trans b⟩

theorem glue (sub : IsSubmanifold 𝓘(ℝ,E) 2 1 (range F)) :
    ∃ ν : S → E, Continuous ν ∧ ∀ p, Good F D p (ν p) := by
  have ex (p : S) : ∃ v, Good F D p v := by
    obtain ⟨b,hb⟩ := box sub (show F p ∈ range F from ⟨p,rfl⟩)
    obtain ⟨n,_,h⟩ := field b sm inj C hb
    exact ⟨_,(h p hb _).mpr rfl⟩
  choose ν hν using ex
  refine ⟨ν,continuous_iff_continuousAt.mpr fun p => ?_,hν⟩
  obtain ⟨b,hb⟩ := box sub (show F p ∈ range F from ⟨p,rfl⟩)
  obtain ⟨n,c,h⟩ := field b sm inj C hb
  refine ((c.continuousAt (b.ψ.open_source.mem_nhds hb)).comp sm.continuous.continuousAt)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [sm.continuous.continuousAt.eventually (b.ψ.open_source.eventually_mem hb)]
    with q hq using (h q hq _).mp (hν q)

omit sm inj C in
lemma boundary {x v : E} {U : Set E} (e : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ U) :
    x ∈ closure U := by
  apply mem_closure_of_tendsto _ e
  have c : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  simpa [ContinuousAt] using c.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))

/-- The complement locally has two open connected parts with distinct
constant values of D. Both parts approach every surface point in U. -/
def Parts (M : Set E) (D : E → ℕ) :=
  ∀ p ∈ M, ∃ U V W : Set E, IsOpen U ∧ p ∈ U ∧ IsOpen V ∧ IsOpen W ∧
    IsConnected V ∧ IsConnected W ∧ Disjoint V W ∧ U \ M = V ∪ W ∧
    U ∩ M ⊆ closure V ∩ closure W ∧
    (∀ x ∈ V, ∀ y ∈ V, D x = D y) ∧ (∀ x ∈ W, ∀ y ∈ W, D x = D y) ∧
    (∀ x ∈ V, ∀ y ∈ W, D x ≠ D y)

theorem parts (sub : IsSubmanifold 𝓘(ℝ,E) 2 1 (range F)) : Parts (range F) D := by
  rintro _ ⟨p,rfl⟩
  obtain ⟨b,hb⟩ := box sub (show F p ∈ range F from ⟨p,rfl⟩)
  obtain ⟨_,x⟩ := (near_high b hb).exists
  obtain ⟨_,y⟩ := (near_low b hb).exists
  refine ⟨b.ψ.source,b.high,b.low,b.ψ.open_source,hb,b.high_open,b.low_open,
    ⟨⟨_,x⟩,b.upper⟩,⟨⟨_,y⟩,b.lower⟩,Set.disjoint_left.mpr fun _ a d => a.2.not_ge d.2.le,?_,?_,
    fun _ a _ d => above b C a d,fun _ a _ d => below b C a d,fun _ a _ d =>
      different b sm inj C hb a d⟩
  · ext z
    constructor
    · rintro ⟨hz,out⟩
      rcases (show b.h z ≠ 0 from mt (b.zero hz).mpr out).lt_or_gt with h|h
      · exact .inr ⟨hz,h⟩
      · exact .inl ⟨hz,h⟩
    · rintro (hz|hz)
      · exact ⟨hz.1,b.off_high hz⟩
      · exact ⟨hz.1,b.off_low hz⟩
  · rintro z ⟨hz,⟨q,rfl⟩⟩
    exact ⟨boundary (near_high b hz),boundary (near_low b hz)⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Outside
