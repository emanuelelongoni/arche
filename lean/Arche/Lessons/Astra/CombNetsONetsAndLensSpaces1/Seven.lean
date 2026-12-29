import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.FirstEar

/-! Labelling the exceptional subgraph and the extra ear. Two symmetries suffice
to reduce the unordered pairs of ends to eight cases. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Seven

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared FirstEar Ways
variable {V : Type*} {G : SimpleGraph V} {u v w : V}


variable {H : G.Subgraph} {x y a b₁ b₂ c₁ c₂ : V} {d : List V}

structure Frame (H : G.Subgraph) (x y a b₁ b₂ c₁ c₂ : V) : Prop where
  nd : [x,y,a,b₁,b₂,c₁,c₂].Nodup
  vs : ∀ t, t ∈ H.verts ↔ t ∈ [x,y,a,b₁,b₂,c₁,c₂]
  xa : H.Adj x a
  ay : H.Adj a y
  xb : H.Adj x b₁
  bb : H.Adj b₁ b₂
  by' : H.Adj b₂ y
  xc : H.Adj x c₁
  cc : H.Adj c₁ c₂
  cy : H.Adj c₂ y

structure Extra (H : G.Subgraph) (u v : V) (d : List V) : Prop where
  way : Way G u v d
  nd : d.Nodup
  fresh : ∀ t ∈ d, t ∉ H.verts
  long : H.Adj u v → 0 < d.length

lemma Extra.rev (e : Extra H u v d) : Extra H v u d.reverse :=
  ⟨Ways.flip e.way, List.nodup_reverse.mpr e.nd,
    fun t ht => e.fresh t (by simpa using ht), fun h => by simpa using e.long h.symm⟩

lemma Frame.across (f : Frame H x y a b₁ b₂ c₁ c₂) : Frame H y x a b₂ b₁ c₂ c₁ := by
  refine ⟨?_,?_,f.ay.symm,f.xa.symm,f.by'.symm,f.bb.symm,f.xb.symm,
    f.cy.symm,f.cc.symm,f.xc.symm⟩
  · have := f.nd
    simp at this ⊢
    grind
  · intro t
    rw [f.vs]
    simp
    tauto

lemma Frame.exchange (f : Frame H x y a b₁ b₂ c₁ c₂) : Frame H x y a c₁ c₂ b₁ b₂ := by
  refine ⟨?_,?_,f.xa,f.ay,f.xc,f.cc,f.cy,f.xb,f.bb,f.by'⟩
  · have := f.nd
    simp at this ⊢
    grind
  · intro t
    rw [f.vs]
    simp
    tauto

lemma short_adj {p : G.Walk x y} (hp : p.support = [x,a,y]) :
    p.toSubgraph.Adj x a ∧ p.toSubgraph.Adj a y := by
  simp only [← Subgraph.mem_edgeSet,Walk.mem_edges_toSubgraph,
    Walk.edges_eq_zipWith_support,hp]
  simp

lemma long_adj {p : G.Walk x y} (hp : p.support = [x,b₁,b₂,y]) :
    p.toSubgraph.Adj x b₁ ∧ p.toSubgraph.Adj b₁ b₂ ∧ p.toSubgraph.Adj b₂ y := by
  simp only [← Subgraph.mem_edgeSet,Walk.mem_edges_toSubgraph,
    Walk.edges_eq_zipWith_support,hp]
  simp

lemma label (p q r : G.Walk x y) (hd : [x,y,a,b₁,b₂,c₁,c₂].Nodup)
    (hp : p.support = [x,a,y]) (hq : q.support = [x,b₁,b₂,y])
    (hr : r.support = [x,c₁,c₂,y]) :
    Frame (p.toSubgraph ⊔ q.toSubgraph ⊔ r.toSubgraph) x y a b₁ b₂ c₁ c₂ := by
  obtain ⟨a₁,a₂⟩ := short_adj hp
  obtain ⟨h₁,h₂,h₃⟩ := long_adj hq
  obtain ⟨k₁,k₂,k₃⟩ := long_adj hr
  refine ⟨hd,?_,.inl (.inl a₁),.inl (.inl a₂),.inl (.inr h₁),.inl (.inr h₂),
    .inl (.inr h₃),.inr k₁,.inr k₂,.inr k₃⟩
  intro t
  simp [hp,hq,hr]
  tauto

lemma extra {q : G.Walk u v} (h : IsEar H q) : ∃ d, Extra H u v d := by
  obtain ⟨d,hd⟩ := interior q h.ne
  have n := (Walk.isPath_def q).mp h.path
  simp [hd,List.nodup_append] at n
  refine ⟨d,⟨q,hd⟩,by tauto,?_,?_⟩
  · intro t ht
    exact h.inner _ (by simp [hd,ht]) (by grind) (by grind)
  · intro e
    by_contra! h0
    have ed : d = [] := List.length_eq_zero_iff.mp (by omega)
    subst d
    exact h.edges _ (single q hd) (Subgraph.mem_edgeSet.mpr e)

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Seven
