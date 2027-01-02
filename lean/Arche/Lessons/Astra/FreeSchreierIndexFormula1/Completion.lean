import Arche.Lessons.GroupProofs.FreeGraphs1.CoreGraph
import Arche.Lessons.GroupProofs.FreeGraphs1.FoldedGraphEmbeds
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Set.Card

noncomputable section
namespace Arche.Lessons.Astra.FreeSchreierIndexFormula1.Completion

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeGraphs1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.CosetGraph
open Arche.Lessons.GroupProofs.FreeGraphs1.FoldedGraphEmbeds

universe u
variable {X : Type u} {H K : Subgroup (FreeGroup X)}

def Factor (H K : Subgroup (FreeGroup X)) : Prop :=
  H ≤ K ∧ ∃ (I J : Type u) (a : FreeGroupBasis I H) (b : FreeGroupBasis J K) (f : I ↪ J),
    ∀ i, (a i : FreeGroup X) = (b (f i) : FreeGroup X)

section Tree
open XGraph
variable {Δ : XGraph.{u,u,u} X} {v₀ : Δ.V} {Y : Finset Δ.E}
  {t : Δ.V → List (Δ.E × Bool)}

-- Retain the actual generators from XGraph.exists_basis, without counting or reindexing.
private lemma generators [Fintype Δ.V] (hΔ : Δ.Folded) (h : IsTree v₀ Finset.univ Y t) :
    ∃ b : FreeGroupBasis {e : Δ.E // e ∉ Y} (Δ.loops v₀), ∀ e,
      (b e : FreeGroup X) = FreeGroup.map Δ.lab (circuit Y t (of e)) := by
  let φ : FreeGroup {e : Δ.E // e ∉ Y} →* Δ.loops v₀ :=
    ((FreeGroup.map Δ.lab).comp (circuit Y t)).codRestrict _ fun g => by
      obtain ⟨s, hs, hg⟩ := circuit_walk h g
      exact ⟨s, hs, by rw [mk_label, hg]; rfl⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨s, hs, hsg⟩ := circuit_walk h g
    have h1 : FreeGroup.map Δ.lab (circuit Y t g) = 1 := congrArg Subtype.val hg
    have h2 : mk s = mk [] := mk_eq_of_label hΔ hs (show Δ.IsWalk v₀ [] v₀ from rfl)
      (by rw [mk_label, hsg, h1]; rfl)
    exact circuit_injective h (by rw [← hsg, h2, map_one]; rfl)
  have hsurj : Function.Surjective φ := by
    rintro ⟨_, s, hs, rfl⟩
    have h1 := walk_mem_range h hs
    rw [h.base_walk, ← one_eq_mk, one_mul, inv_one, mul_one] at h1
    obtain ⟨g, hg⟩ := h1
    refine ⟨g, Subtype.ext ?_⟩
    change FreeGroup.map Δ.lab (circuit Y t g) = _
    rw [hg]
    exact (mk_label s).symm
  exact ⟨⟨(MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩, fun _ => rfl⟩

private lemma extend [Finite Δ.V] (hf : Δ.Folded) :
    ∃ p : X → Equiv.Perm Δ.V, ∀ e, p (Δ.lab e) (Δ.start e) = Δ.stop e := by
  classical
  have he (x : X) : ∃ q : Equiv.Perm Δ.V, ∀ e : {e // Δ.lab e = x}, q (Δ.start e) = Δ.stop e := by
    let a := fun e : {e // Δ.lab e = x} => Δ.start e
    let b := fun e : {e // Δ.lab e = x} => Δ.stop e
    have ha : Function.Injective a := fun i j h => Subtype.ext ((hf _ _ (i.2.trans j.2.symm)).1 h)
    have hb : Function.Injective b := fun i j h => Subtype.ext ((hf _ _ (i.2.trans j.2.symm)).2 h)
    have := Finite.of_injective _ ha
    exact Equiv.Perm.exists_extending_pair a b ha hb
  choose p hp using he
  exact ⟨p, fun e => hp _ ⟨e, rfl⟩⟩

private def full (Δ : XGraph.{u,u,u} X) (p : X → Equiv.Perm Δ.V) : XGraph.{u,u,u} X where
  V := Δ.V
  E := Δ.V × X
  start := Prod.fst
  stop e := p e.2 e.1
  lab := Prod.snd

private lemma complete [Finite Δ.V] (hf : Δ.Folded) (hc : Δ.Connected) (a : Δ.V) :
    ∃ K : Subgroup (FreeGroup X), Factor (Δ.loops a) K ∧ K.FiniteIndex ∧
      K.index = Nat.card Δ.V ∧ ∀ z s, Δ.IsWalk a s z → z ≠ a → mk (Δ.label s) ∉ K := by
  classical
  obtain ⟨p,hp⟩ := extend hf
  let G := full Δ p
  let f : Δ.E ↪ G.E := ⟨fun e => (Δ.start e, Δ.lab e),
    fun _ _ he => (hf _ _ (congrArg Prod.snd he)).1 (congrArg Prod.fst he)⟩
  let m := fun q : Δ.E × Bool => (f q.1, q.2)
  have he (e) : G.stop (f e) = Δ.stop e := hp e
  have lab (s) : G.label (List.map m s) = Δ.label s := by
    unfold label
    rw [List.map_map]; rfl
  have walk {v z s} (h : Δ.IsWalk v s z) : G.IsWalk v (s.map m) z := by
    induction s generalizing v with
    | nil => exact h
    | cons q s ih =>
      have h₁ : G.from' (m q) = Δ.from' q := by
        rcases q with ⟨e, _ | _⟩
        · exact he e
        · rfl
      have h₂ : G.to' (m q) = Δ.to' q := by
        rcases q with ⟨e, _ | _⟩
        · rfl
        · exact he e
      exact ⟨h₁.trans h.1, h₂.symm ▸ ih h.2⟩
  have gc : G.Connected := by
    intro v z
    obtain ⟨s, hs⟩ := hc v z
    exact ⟨_, walk hs⟩
  have gf : G.Folded := by
    rintro ⟨v,x⟩ ⟨z,y⟩ (h : x = y)
    subst y
    exact ⟨fun h => Prod.ext h rfl, fun h => Prod.ext ((p x).injective h) rfl⟩
  have gg : Complete G := fun v x =>
    ⟨⟨(v,x),rfl,rfl⟩, ⟨((p x).symm v,x),rfl,(p x).apply_symm_apply _⟩⟩
  have hi : (G.loops a).index = Nat.card Δ.V :=
    (card_vertices _).symm.trans (Nat.card_congr
      (Equiv.ofBijective _ (eta_isIso (Δ := G) (v₀ := a) gc gf gg).1).symm)
  let : Nonempty Δ.V := ⟨a⟩
  refine ⟨G.loops a, ⟨?_, ?_⟩, Subgroup.finiteIndex_iff.mpr (hi ▸ ?_), hi, ?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨_, walk hs, by rw [lab]⟩
  · let := Fintype.ofFinite Δ.V
    let : Fintype G.V := ‹Fintype Δ.V›
    obtain ⟨Y,t,ht⟩ := exists_spanning hc a
    let T := Y.map f
    let u : G.V → List (G.E × Bool) := fun z => (t z).map m
    have hu : IsTree (Δ := G) a Finset.univ T u := by
      refine ⟨Finset.mem_univ _, by simp [u, ht.base_walk], fun z _ => walk (ht.walk z
        (Finset.mem_univ _)), ?_, fun _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩, ?_, ?_⟩
      · intro z _ q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        exact Finset.mem_map.mpr ⟨_, ht.inside z (Finset.mem_univ _) r hr, rfl⟩
      · intro e he'
        obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp he'
        have hh := congrArg (FreeGroup.map f) (ht.edge d hd)
        rw [map_mul, FreeGroup.map.mk, FreeGroup.map.mk, FreeGroup.map.of] at hh
        rw [he]
        exact hh
      · rw [show T = Y.map f from rfl, Finset.card_map]
        exact ht.card
    obtain ⟨b,hb⟩ := generators hf ht
    obtain ⟨c,hc'⟩ := generators gf hu
    let j : {e // e ∉ Y} ↪ {e // e ∉ T} :=
      ⟨fun e => ⟨f e, fun h => e.2 ((Finset.mem_map' f).mp h)⟩,
       fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩
    refine ⟨_,_,b,c,j,fun e => ?_⟩
    rw [hb,hc',circuit,circuit,lift_apply_of,lift_apply_of]
    simp only [map_mul, map_inv, FreeGroup.map.of, ← mk_label]
    change _ = mk (G.label (u (Δ.start e))) * of (Δ.lab e) * (mk (G.label (u (G.stop (f e)))))⁻¹
    rw [he]
    simp only [u,lab]
  · exact Nat.card_pos.ne'
  · intro z s hs hz hg
    obtain ⟨s',hs',hl⟩ := (mem_loops_iff gf).mp hg
    obtain ⟨t',-,ht,hl'⟩ := red_lift gf (walk hs) reduce.red
    rw [toWord_mk, ← lab s, ← hl'] at hl
    have := walk_unique gf hs' ht hl
    exact hz (end_unique (Δ := G) ht (this ▸ hs'))
end Tree

private lemma along {Δ : XGraph.{u,u,u} X} {a b : Δ.V} {s : List (Δ.E × Bool)}
    (hs : Δ.IsWalk a s b) {V : Set Δ.V} (ha : a ∈ V) (h : ∀ p ∈ s, Δ.to' p ∈ V) :
    b ∈ V ∧ ∀ p ∈ s, Δ.start p.1 ∈ V ∧ Δ.stop p.1 ∈ V := by
  induction s generalizing a with
  | nil => exact ⟨(show a = b from hs) ▸ ha, by simp⟩
  | cons p t ih =>
    have h₁ : Δ.from' p ∈ V := hs.1.symm ▸ ha
    have h₂ := h p (by simp)
    obtain ⟨hb, ht⟩ := ih hs.2 h₂ (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨hb, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · rcases q with ⟨e, _ | _⟩
      · exact ⟨h₂,h₁⟩
      · exact ⟨h₁,h₂⟩
    · exact ht q hq

private lemma enlarge (hH : H.FG) [DecidableEq X] (g : FreeGroup X) :
    ∃ K : Subgroup (FreeGroup X), Factor H K ∧ K.FiniteIndex ∧
      Nat.card (core H).V ≤ K.index ∧ K.index ≤ Nat.card (core H).V + g.toWord.length ∧
      (g ∉ H → g ∉ K) := by
  classical
  let D := cosetGraph H
  let a := coset H 1
  let b := move H g a
  obtain ⟨s,hs,hl⟩ := exists_walk H g.toWord a
  rw [mk_toWord] at hs
  let V := coreVertices H ∪ D.to' '' (↑s.toFinset : Set _)
  let E := {e : D.E | D.start e ∈ V ∧ D.stop e ∈ V}
  have closed : ∀ e ∈ E, D.start e ∈ V ∧ D.stop e ∈ V := fun _ h => h
  let G := D.sub V E closed
  have ha : a ∈ V := Or.inl (coreBase H).2
  let v : G.V := ⟨a,ha⟩
  have coreSub : coreEdges H ⊆ E := fun e he =>
    ⟨Or.inl (core_closed H e he).1, Or.inl (core_closed H e he).2⟩
  have hstep (p) (hp : p ∈ s) : D.to' p ∈ V :=
    Or.inr ⟨p,List.mem_toFinset.mpr hp,rfl⟩
  have hb : b ∈ V := (along hs ha hstep).1
  have hw (z : G.V) : ∃ t, G.IsWalk v t z := by
    obtain ⟨z,hz⟩ := z
    have hh : ∃ l, D.IsWalk a l z ∧ ∀ p ∈ l, p.1 ∈ E := by
      rcases hz with ⟨l,r,h₁,h₂,h₃⟩ | ⟨p,hp,rfl⟩
      · exact ⟨l,h₁, fun q hq => coreSub ⟨l ++ r,
          XGraph.isWalk_append.mpr ⟨z,h₁,h₂⟩, h₃, q.2, List.mem_append_left _ hq⟩⟩
      · obtain ⟨l,r,he⟩ := List.append_of_mem (List.mem_toFinset.mp hp)
        obtain ⟨y,h₁,h₂⟩ := XGraph.isWalk_append.mp (he ▸ hs :
          D.IsWalk a (l ++ p :: r) b)
        refine ⟨l ++ [p], XGraph.isWalk_append.mpr ⟨y,h₁,h₂.1,rfl⟩, fun q hq => ?_⟩
        apply (along hs ha hstep).2 q
        rw [he]; simp_all only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        tauto
    obtain ⟨l,hl',hl''⟩ := hh
    obtain ⟨t,ht,_⟩ := XGraph.walk_to_sub (h := closed) hl' hl'' ha hz
    exact ⟨t,ht⟩
  have gc : G.Connected := by
    intro x y
    obtain ⟨t,ht⟩ := hw x
    obtain ⟨r,hr⟩ := hw y
    exact ⟨invRev t ++ r, XGraph.isWalk_append.mpr ⟨v,XGraph.isWalk_invRev ht,hr⟩⟩
  have gh : G.loops v = H := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨r,hr,hr'⟩ := XGraph.walk_of_sub ht
      have hh := walk_end H hr
      rw [hr'] at hh
      exact (move_base H _).mp hh.symm
    · intro hx
      obtain ⟨r,hr,hr'⟩ := exists_walk H x.toWord a
      rw [mk_toWord, (move_base H x).mpr hx] at hr
      have red : IsReduced r := XGraph.reduced_of_label (Δ := D) (by rw [hr']; exact isReduced_toWord)
      obtain ⟨t,ht,ht'⟩ := XGraph.walk_to_sub (h := closed) hr
        (fun p hp => coreSub ⟨r,hr,red,p.2,hp⟩) ha ha
      exact ⟨t,ht,by rw [show G.label t = D.label r from ht',hr',mk_toWord]⟩
  have vf : V.Finite := (Set.finite_coe_iff.mp (show Finite ↥(coreVertices H) from (core_finite H hH).2)).union
    (s.toFinset.finite_toSet.image D.to')
  have : Finite G.V := Set.finite_coe_iff.mpr vf
  obtain ⟨K,hK,hi,hcard,havoid⟩ := complete (Δ := G) (XGraph.sub_folded (cosetGraph_folded H)) gc v
  rw [gh] at hK
  refine ⟨K,hK,hi,?_,?_,?_⟩
  · rw [hcard]
    change Nat.card ↥(coreVertices H) ≤ Nat.card ↥V
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard Set.subset_union_left vf
  · rw [hcard]
    change Nat.card ↥V ≤ Nat.card ↥(coreVertices H) + _
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    apply (Set.ncard_image_le s.toFinset.finite_toSet).trans
    rw [Set.ncard_coe_finset, ← hl, XGraph.label, List.length_map]
    exact List.toFinset_card_le _
  · intro hn
    obtain ⟨t,ht,ht'⟩ := XGraph.walk_to_sub (h := closed) hs (along hs ha hstep).2 ha hb
    have hh := havoid ⟨b,hb⟩ t ht (fun h => hn ((move_base H g).mp (congrArg Subtype.val h)))
    rw [show G.label t = D.label s from ht',hl,mk_toWord] at hh
    exact hh

theorem exact_index (hH : H.FG) :
    ∃ K : Subgroup (FreeGroup X), Factor H K ∧ K.FiniteIndex ∧ K.index = Nat.card (core H).V := by
  classical
  obtain ⟨K,hf,hi,hl,hu,_⟩ := enlarge hH 1
  exact ⟨K,hf,hi,le_antisymm (by simpa using hu) hl⟩

theorem avoid [DecidableEq X] (hH : H.FG) (g : FreeGroup X) (hg : g ∉ H) :
    ∃ K : Subgroup (FreeGroup X), Factor H K ∧ K.FiniteIndex ∧
      K.index ≤ Nat.card (core H).V + g.toWord.length ∧ g ∉ K := by
  obtain ⟨K,hf,hi,_,hu,h⟩ := enlarge hH g
  exact ⟨K,hf,hi,hu,h hg⟩

theorem certificate [DecidableEq X] (hH : H.FG) :
    (∃ K : Subgroup (FreeGroup X), Factor H K ∧ K.FiniteIndex ∧ K.index = Nat.card (core H).V) ∧
    (∀ g : FreeGroup X, g ∉ H → ∃ K : Subgroup (FreeGroup X), Factor H K ∧ K.FiniteIndex ∧
      K.index ≤ Nat.card (core H).V + g.toWord.length ∧ g ∉ K) ∧
    H = sInf {K : Subgroup (FreeGroup X) | H ≤ K ∧ K.FiniteIndex} := by
  refine ⟨exact_index hH, avoid hH, le_antisymm (le_sInf fun K h => h.1) ?_⟩
  intro g h
  by_contra hn
  obtain ⟨K,hf,hi,_,hg⟩ := avoid hH g hn
  exact hg (sInf_le (show K ∈ {K : Subgroup (FreeGroup X) | H ≤ K ∧ K.FiniteIndex} from
    ⟨hf.1,hi⟩) h)

end Arche.Lessons.Astra.FreeSchreierIndexFormula1.Completion
