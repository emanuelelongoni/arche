import Arche.Lessons.Astra.CombCorridorsHardQuestions3.Cycles
import Mathlib.Tactic

/-! Two applications of the parity theorem, counting cycles by their undirected edge sets. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound1.Three

open Arche.Lessons.Astra.CombCorridorsHardQuestions3.Cycles

open scoped Classical

variable {V : Type*} {k : ℕ} {G : SimpleGraph V}

/-- No two positions of a cyclic ordering of length at least three give the same road. -/
lemma size (c : Ordering k G) : (edgeSet c).card = k + 3 := by
  have inj : Function.Injective (fun i => s(c.val i, c.val (i + 1))) := by
    intro i j e
    rcases Sym2.eq_iff.mp e with ⟨eq,_⟩ | ⟨h₁,h₂⟩
    · exact c.val.injective eq
    · have h : i = j + 1 := c.val.injective h₁
      have h' : i + 1 = j := c.val.injective h₂
      rw [h, add_assoc] at h'
      have bad : (1 : Fin (k+3)) + 1 = 0 := add_left_cancel (h'.trans (add_zero j).symm)
      have := congrArg Fin.val bad
      rw [Fin.val_add] at this
      change 2 % (k + 3) = 0 at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      contradiction
  rw [edgeSet, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

variable [Fintype V]

/-- Every cyclic ordering visits all vertices exactly once. Taking the image identifies
rotations and reversals. The length is forced by the equivalence in Ordering. -/
def cycles (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  Finset.univ.image (edgeSet (k := Fintype.card V - 3) (G := G))

lemma second (cub : ∀ a, Nat.card (G.neighborSet a) = 3)
    (p : Ordering (Fintype.card V - 3) G) (i : Fin (Fintype.card V - 3 + 3)) :
    ∃ B ∈ cycles G, B ≠ edgeSet p ∧ s(p.val i, p.val (i+1)) ∈ B := by
  let u := p.val i
  let v := p.val (i+1)
  have degree (x : V) : G.degree x = 3 := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, cub]
  have hsize : 3 ≤ Fintype.card V := (degree u).symm.le.trans (G.degree_lt_card_verts u).le
  have he := even_hamiltonCyclesThrough G u v (p.property i) hsize
    (fun w _ _ => by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, cub]
      exact ⟨1,rfl⟩)
  have h : edgeSet p ∈ cyclesThrough (Fintype.card V - 3) G u v :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have pos := Finset.card_pos.mpr ⟨_,h⟩
  obtain ⟨m,hm⟩ := he
  obtain ⟨B,hB,ne⟩ := Finset.exists_mem_ne
    (show 1 < (cyclesThrough (Fintype.card V - 3) G u v).card by omega) (edgeSet p)
  exact ⟨B, (Finset.mem_filter.mp hB).1, ne, (Finset.mem_filter.mp hB).2⟩

/-- m4. The second application uses a road missing from the second cycle. -/
theorem certificate (G : SimpleGraph V) (cub : ∀ a, Nat.card (G.neighborSet a) = 3)
    (existsCycle : (cycles G).Nonempty) : 3 ≤ (cycles G).card := by
  obtain ⟨A,hA⟩ := existsCycle
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B,hB,ne,_⟩ := second cub p 0
  have notSub : ¬ edgeSet p ⊆ B := by
    intro sub
    apply ne.symm
    apply Finset.eq_of_subset_of_card_le sub
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hB
    rw [← hq, size, size]
  obtain ⟨e,he,absent⟩ := Finset.not_subset.mp notSub
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨C,hC,cp,h⟩ := second cub p i
  have cb : C ≠ B := fun eq => absent (eq ▸ h)
  have sub : ({C,B,edgeSet p} : Finset (Finset (Sym2 V))) ⊆ cycles G :=
    Finset.insert_subset_iff.mpr ⟨hC,Finset.insert_subset_iff.mpr
      ⟨hB,Finset.singleton_subset_iff.mpr hA⟩⟩
  have q := Finset.card_le_card sub
  rwa [Finset.card_insert_of_notMem (by simp [cb,cp]), Finset.card_pair ne] at q

end Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound1.Three
