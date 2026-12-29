import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LinksRanks

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LinksEdges
open LinksLocal LinksRanks
open Arche.Lessons.Singular.Space
open Arche.Lessons.Simplicial.Chains (Complex Face)
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [LinearOrder V] {K : Complex V} {s : Finset V}

/-- The third vertices of triangles on an edge. -/
def third (K : Complex V) (s : Finset V) := {v | v ∉ s ∧ insert v s ∈ K.faces}

lemma border_small (h : Plane (sp K)) (hs : s ∈ K.faces) (hn : s.Nonempty)
    (t : Finset V) (ht : t ∈ (border hs hn).faces) : t.card ≤ 2 := by
  have g : t ⊂ s ∪ t := ⟨Finset.subset_union_right,fun e => ht.2 (Finset.subset_union_left.trans e)⟩
  have b := bound h (s := s ∪ t) ht.1
  have := Finset.card_lt_card g
  omega

lemma vertex_count (hs : s ∈ K.faces) (hn : s.Nonempty) (two : s.card = 2) :
    Nat.card (Face (border hs hn) 1) = 2 + Nat.card (third K s) := by
  let U := (s : Set V) ∪ third K s
  have one (v : U) : ({v.val} : Finset V) ∈ (border hs hn).faces := by
    refine ⟨?_,fun e => ?_⟩
    · change s ∪ {v.val} ∈ K.faces
      rw [Finset.union_singleton]
      rcases v.property with a|a
      · rwa [Finset.insert_eq_of_mem (show v.val ∈ s from a)]
      · exact a.2
    · have := Finset.card_le_card e
      simp [two] at this
  let f : U → Face (border hs hn) 1 := fun v => ⟨{v.val},one v,rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun a b e => Subtype.ext (Finset.singleton_injective (congrArg Subtype.val e))
    · rintro ⟨t,ht,ht1⟩
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp ht1
      have hv : v ∈ U := by
        by_cases q : v ∈ s
        · exact Or.inl q
        have a : s ∪ {v} ∈ K.faces := ht.1
        rw [Finset.union_singleton] at a
        exact Or.inr ⟨q,a⟩
      exact ⟨⟨v,hv⟩,rfl⟩
  have dis : Disjoint (s : Set V) (third K s) := Set.disjoint_left.mpr (fun x hx hy => hy.1 hx)
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_coe_set_eq, show U = (s : Set V) ∪ third K s from rfl,
    Set.ncard_union_eq dis,
    Set.ncard_coe_finset,two,Nat.card_coe_set_eq]

lemma edge_count (h : Plane (sp K)) (hs : s ∈ K.faces) (hn : s.Nonempty) (two : s.card = 2) :
    Nat.card (Face (border hs hn) 2) = 2 * Nat.card (third K s) := by
  have mk (a : s) (b : third K s) : ({a.val,b.val} : Finset V) ∈ (border hs hn).faces ∧
      ({a.val,b.val} : Finset V).card = 2 := by
    have ne : a.val ≠ b.val := fun e => b.property.1 (e ▸ a.property)
    have c : ({a.val,b.val} : Finset V).card = 2 := by simp [ne]
    refine ⟨⟨?_,fun e => ?_⟩,c⟩
    · change s ∪ {a.val,b.val} ∈ K.faces
      rw [Finset.union_insert,Finset.union_singleton,Finset.insert_eq_of_mem
        (Finset.mem_insert_of_mem a.property)]
      exact b.property.2
    · have eq := Finset.eq_of_subset_of_card_le e (by omega)
      exact b.property.1 (eq.symm.subset (by simp))
  let f : (s × third K s) → Face (border hs hn) 2 := fun z => ⟨_,mk z.1 z.2⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ e
      have eq : ({a.val,b.val} : Finset V) = {c.val,d.val} := congrArg Subtype.val e
      have a' : a.val ∈ ({c.val,d.val} : Finset V) := eq.subset (by simp)
      have b' : b.val ∈ ({c.val,d.val} : Finset V) := eq.subset (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at a' b'
      exact Prod.ext (Subtype.ext (a'.resolve_right fun q => d.property.1 (q ▸ a.property)))
        (Subtype.ext (b'.resolve_left fun q => b.property.1 (q.symm ▸ c.property)))
    · rintro ⟨t,ht,ht2⟩
      have bnd := bound h (s := s ∪ t) ht.1
      have cnt := Finset.card_union_add_card_inter s t
      have lt : (s ∩ t).card < s.card := Finset.card_lt_card ⟨Finset.inter_subset_left,
        fun g => ht.2 (g.trans Finset.inter_subset_right)⟩
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (s ∩ t).card = 1 by omega)
      have aa := Finset.mem_inter.mp (show a ∈ s ∩ t by rw [ha]; simp)
      have out : ¬ t ⊆ s := fun g => ht.2 (Finset.eq_of_subset_of_card_le g (by omega)).symm.subset
      obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp out
      have bface : insert b s ∈ K.faces := K.down (s := s ∪ t) ht.1
        (Finset.insert_subset (Finset.mem_union_right _ hb) Finset.subset_union_left)
      let z : s × third K s := (⟨a,aa.1⟩,⟨b,hb',bface⟩)
      have c : ({a,b} : Finset V).card = 2 := (mk z.1 z.2).2
      exact ⟨z,Subtype.ext (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset aa.2 (Finset.singleton_subset_iff.mpr hb))
        (by rw [ht2,c]))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,
    Nat.card_eq_fintype_card (α := ↥s),Fintype.card_coe,two]

theorem step4 (h : Plane (sp K)) (hs : s ∈ K.faces) (two : s.card = 2) :
    Nat.card (third K s) = 2 := by
  have hn := Finset.card_pos.mp (show 0 < s.card by omega)
  have size : 2 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card,← two]
    exact Finset.card_le_univ _
  have q := balance h hs hn size (border_small h hs hn)
  rw [vertex_count hs hn two,edge_count h hs hn two] at q
  omega

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.LinksEdges
