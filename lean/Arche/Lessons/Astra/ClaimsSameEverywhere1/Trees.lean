import Arche.Lessons.Graphs.Joyal
import Arche.Lessons.Species.TreeCentre

namespace Arche.Lessons.Astra.ClaimsSameEverywhere1.Trees

open SimpleGraph

/-- Label vertices by Fin n. The two marks are ordered, with repetition allowed. -/
theorem joyal (n : ℕ) (hn : 1 ≤ n) :
    Nat.card ({G : SimpleGraph (Fin n) // G.IsTree} × Fin n × Fin n) = n ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨e⟩ := Graphs.Joyal.joyal (V := Fin n)
  exact (Nat.card_congr e).symm.trans (by rw [Nat.card_fun, Nat.card_fin])

/-- Cancel the marks for n ≥ 2. At n = 1 they have just one possible value. -/
theorem cayley (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {G : SimpleGraph (Fin n) // G.IsTree} = n ^ (n - 2) := by
  have h := joyal n hn
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin] at h
  by_cases h₁ : n = 1
  · subst n
    simpa using h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < n * n from Nat.mul_pos hn hn)
  rw [h, ← sq, ← pow_add, Nat.sub_add_cancel (by omega)]

open Species.TreeCentre
open scoped Classical

/-- The non-leaf induced graph is nonempty and a tree. The centre also
gives a common fixed vertex or a common invariant edge for all automorphisms. -/
theorem peel {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) :
    (3 ≤ Fintype.card V → (G.induce {x | G.degree x ≠ 1}).IsTree) ∧
    ((∃ x, ∀ σ : G ≃g G, σ x = x) ∨
      ∃ x y, G.Adj x y ∧ ∀ σ : G ≃g G, ({σ x, σ y} : Set V) = {x, y}) := by
  constructor
  · intro hn
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have eq : {x | G.degree x ≠ 1} = prune G Set.univ := by
      ext x
      have pos := hG.connected.preconnected.degree_pos_of_nontrivial x
      have ht : G.degree x ≠ 1 ↔ 1 < (G.neighborFinset x).card := by
        change G.degree x ≠ 1 ↔ 1 < G.degree x
        omega
      simp only [Set.mem_ofPred_eq, ht, Finset.one_lt_card, mem_neighborFinset,
        prune, Species.TreeCentre.Inner, Set.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, b, hb, ne⟩ => ⟨a, b, ne, ha, hb⟩,
        fun ⟨a, b, ne, ha, hb⟩ => ⟨a, ha, b, hb, ne⟩⟩
    rw [eq]
    have hc : Species.TreeCentre.Convex G Set.univ := fun _ _ _ _ _ _ _ _ => trivial
    have : Nonempty (prune G Set.univ) :=
      (prune_nonempty hG hc (by simpa [Nat.card_eq_fintype_card] using hn)).to_subtype
    refine ⟨⟨fun x y => ?_⟩, hG.isAcyclic.induce _⟩
    obtain ⟨p, hp⟩ := hG.connected.exists_isPath x y
    exact ⟨p.induce _ (prune_convex hc x x.2 y y.2 p hp)⟩
  have inv (σ : G ≃g G) : σ.toEquiv '' centre G = centre G := by
    have same : G.comap σ.toEquiv.symm = G := by
      ext x y
      exact σ.symm.map_rel_iff
    rw [Equiv.image_eq_preimage_symm, ← centre_comap, same]
  rcases centre_spec hG with ⟨x, hx⟩ | ⟨x, y, hxy, he⟩
  · left
    refine ⟨x, fun σ => ?_⟩
    simpa [hx] using inv σ
  · right
    refine ⟨x, y, hxy, fun σ => ?_⟩
    simpa [he] using inv σ

end Arche.Lessons.Astra.ClaimsSameEverywhere1.Trees
