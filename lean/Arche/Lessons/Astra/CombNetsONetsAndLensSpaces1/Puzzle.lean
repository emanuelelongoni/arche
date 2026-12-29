import Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Blocks

/-! Changing the hole, the sign test and the action on positions. -/

noncomputable section
namespace Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Puzzle

open Set SimpleGraph Equiv Equiv.Perm MulAction
open Arche.Lessons.GraphMinors (TwoConnected)
open Arche.Lessons.GraphMinors.SharedB
open Arche.Lessons.GraphMinors.Ears Arche.Lessons.PermutationGroups.Jordan
open Shared Blocks
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}


theorem reaches_iff {T : Type*} (a b : T ≃ Places v) :
    Reaches G a b ↔ (a.symm.trans b : Perm (Places v)) ∈ W G v := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p,?_⟩
    ext x
    by_cases h : x = v
    · subst x
      rw [hole, ofSubtype_apply_of_not_mem (p := (· ≠ v)) _ (a := v) (by simp)]
    · rw [ofSubtype_apply_of_mem (p := (· ≠ v)) _ h]
      simpa using hp (a.symm ⟨x,h⟩)
  · rintro ⟨p,hp⟩
    refine ⟨p,fun t => ?_⟩
    rw [hp, ofSubtype_apply_of_mem (p := (· ≠ v)) (a := (a t).val) _ (a t).property]
    simp

lemma transfer {S : Set V} (p : G.Walk u v) (hs : ∀ x ∈ p.support, x ∈ S)
    (hu : Threes (loops G u) (S \ {u})) : Threes (loops G v) (S \ {v}) := by
  let f := motion p
  have within : MapsTo (f⁻¹ : Perm V) (S \ {v}) (S \ {u}) := by
    rintro x ⟨hx,n⟩
    constructor
    · by_contra hn
      have he : f (f⁻¹ x) = f⁻¹ x := fixed p (fun h => hn (hs _ h))
      simp at he
      exact hn (he ▸ hx)
    · intro he
      exact n ((Perm.inv_eq_iff_eq.mp (show f⁻¹ x = u from he)).trans (hole p))
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨q,hq⟩ := hu _ (within hx) _ (within hy) _ (within hz)
    ((f⁻¹ : Perm V).injective.ne hxy) ((f⁻¹ : Perm V).injective.ne hxz) ((f⁻¹ : Perm V).injective.ne hyz)
  refine ⟨(p.reverse.append q).append p, ?_⟩
  rw [motion_append, motion_append, motion_reverse, ← mul_assoc, hq, conj_cyc]
  simp [f]

omit [DecidableEq V] in
/-- Lift the connectivity of a subgraph to a path in the ambient graph. -/
lemma inside {H : G.Subgraph} {S : Set V} (h : Joined H.Adj S u v) (hu : u ∈ H.verts) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ H.verts ∩ S := by
  apply Joined.path
  apply h.induct (P := fun x => Joined G.Adj (H.verts ∩ S) u x)
  · exact .refl ⟨hu,h.1⟩
  · intro x y he _ hxy hy
    exact he.step hxy.adj_sub ⟨H.edge_vert hxy.symm,hy⟩

lemma rich_of_one {H : G.Subgraph} (h : Two H) (card : 4 ≤ H.verts.ncard) (hu : u ∈ H.verts)
    (all : Threes (loops G u) (H.verts \ {u})) : Rich H := by
  refine ⟨h,card,fun v hv => ?_⟩
  obtain ⟨p,_,hp⟩ := inside (h.2 ∅ Set.subsingleton_empty u hu (by simp) v hv (by simp)) hu
  exact transfer p (fun x hx => (hp x hx).1) all

variable [Fintype V]

lemma sign_motion (p : G.Walk u v) : sign (motion p) = (-1) ^ p.length := by
  induction p with
  | nil => simp
  | cons h p ih => rw [motion_cons,map_mul,ih,sign_swap h.ne,Walk.length_cons,pow_succ]

lemma even_iff (p : G.Walk u v) : sign (motion p) = 1 ↔ Even p.length := by
  rw [sign_motion, neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)]

theorem bipartite_iff (conn : G.Connected) (v : V) :
    G.IsBipartite ↔ W G v ≤ alternatingGroup (Places v) := by
  rw [isBipartite_iff_forall_walk_even_length]
  constructor
  · rintro h f ⟨p,hp⟩
    rw [mem_alternatingGroup, ← sign_ofSubtype, ← hp, even_iff]
    exact h v p
  · intro h u q
    obtain ⟨p⟩ := conn.preconnected v u
    let r := (p.append q).append p.reverse
    have hr : motion r ∈ (ofSubtype (p := (· ≠ v))).range := by
      apply mem_range_ofSubtype_iff.mpr
      intro x hx e
      exact (mem_supportFinset_iff.mp hx) (by change x = v at e; subst x; exact hole r)
    obtain ⟨f,hf⟩ := hr
    have he := mem_alternatingGroup.mp (h (show f ∈ W G v from ⟨r,hf.symm⟩))
    rw [← sign_ofSubtype, hf, even_iff, Nat.even_iff] at he
    simp only [r,Walk.length_append,Walk.length_reverse] at he
    rw [Nat.even_iff]
    omega

lemma contains_alt (h : Threes (loops G v) (univ \ {v})) :
    alternatingGroup (Places v) ≤ W G v := by
  rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro f hf
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := (isThreeCycle_iff f).mp hf
  change ofSubtype (cyc x y z) ∈ loops G v
  rw [extend_cyc]
  exact h _ ⟨trivial,x.property⟩ _ ⟨trivial,y.property⟩ _ ⟨trivial,z.property⟩
    (fun e => xy (Subtype.ext e)) (fun e => xz (Subtype.ext e)) (fun e => yz (Subtype.ext e))

lemma classify (conn : G.Connected) (n : 3 ≤ Nat.card V)
    (h : Threes (loops G v) (univ \ {v})) :
    (G.IsBipartite → W G v = alternatingGroup (Places v)) ∧
    (¬ G.IsBipartite → W G v = ⊤) := by
  have alt := contains_alt h
  have e := bipartite_iff conn v
  refine ⟨fun b => le_antisymm (e.mp b) alt,fun b => ?_⟩
  have : Nontrivial (Places v) := by
    have c := Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v)
    rw [Set.ncard_univ] at c
    have big : 1 < (univ \ {v}).ncard := by omega
    obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (show (univ \ {v}).ncard ≠ 0 by omega)
    obtain ⟨y,hy,ne⟩ := Set.exists_ne_of_one_lt_ncard big x
    exact ⟨⟨⟨y,hy.2⟩,⟨x,hx.2⟩,fun e => ne (congrArg Subtype.val e)⟩⟩
  have hd : (W G v).index ∣ 2 := by
    rw [← alternatingGroup.index_eq_two (α := Places v)]
    exact Subgroup.index_dvd_of_le alt
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with l | l
  · exact Subgroup.index_eq_one.mp l
  · have hr := Subgroup.relIndex_mul_index alt
    rw [l,alternatingGroup.index_eq_two] at hr
    exact (b (e.mpr (Subgroup.relIndex_eq_one.mp (by omega)))).elim

end Arche.Lessons.Astra.CombNetsONetsAndLensSpaces1.Puzzle
