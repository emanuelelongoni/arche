import Mathlib
import Arche.Lessons.First.W9Graphs.FourPoints

namespace Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting2.Small

open MulAction SimpleGraph First.W9Graphs.FourPoints

/-- Two independent binary switches for the rows and columns. -/
abbrev Move := Multiplicative (Fin 2 × Fin 2)
abbrev Place := Fin 2 × Fin 3
abbrev Pattern := Place → Bool

def move (g : Move) (p : Place) : Place :=
  (if g.toAdd.1 = 0 then p.1 else p.1.rev,
   if g.toAdd.2 = 0 then p.2 else p.2.rev)

local instance : MulAction Move Pattern where
  smul g b p := b (move g p)
  one_smul b := by funext p; rfl
  mul_smul g h b := by
    have e : ∀ (g h : Move) (p : Place), move (g*h) p = move h (move g p) := by decide
    funext p
    exact congrArg b (e g h p)

def half : Move := Multiplicative.ofAdd (1,1)
def columns : Move := Multiplicative.ofAdd (0,1)
def rows : Move := Multiplicative.ofAdd (1,0)

lemma fixed_count (g : Move) :
    Nat.card (fixedBy Pattern g) = Fintype.card {b : Pattern // ∀ p, b (move g p) = b p} := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => funext_iff)

set_option maxHeartbeats 1500000 in
theorem cards :
    Fintype.card Move = 4 ∧ Fintype.card Pattern = 64 ∧
    Nat.card (fixedBy Pattern (1:Move)) = 64 ∧
    Nat.card (fixedBy Pattern half) = 8 ∧
    Nat.card (fixedBy Pattern columns) = 16 ∧
    Nat.card (fixedBy Pattern rows) = 8 ∧
    Nat.card (orbitRel.Quotient Move Pattern) = 24 := by
  have n : Fintype.card Move = 4 := by decide
  have p : Fintype.card Pattern = 64 := by simp [Pattern, Place]
  have h : Nat.card (fixedBy Pattern (1:Move)) = 64 ∧
      Nat.card (fixedBy Pattern half) = 8 ∧
      Nat.card (fixedBy Pattern columns) = 16 ∧
      Nat.card (fixedBy Pattern rows) = 8 := by
    simp only [fixed_count]
    decide +kernel
  refine ⟨n, p, h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  classical
  let := Fintype.ofFinite (orbitRel.Quotient Move Pattern)
  have he : Finset.univ = ({1,half,columns,rows} : Finset Move) := by decide
  have sum := sum_card_fixedBy_eq_card_orbits_mul_card_group Move Pattern
  rw [he, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at sum
  simp only [← Nat.card_eq_fintype_card, h.1, h.2.1, h.2.2.1, h.2.2.2,
    show Nat.card Move = 4 by rw [Nat.card_eq_fintype_card, n]] at sum
  change Nat.card (Quotient (orbitRel Move Pattern)) = 24
  omega

abbrev Pair (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

/-- A graph is given by the set of its edges. -/
def graphEquiv (V : Type*) : SimpleGraph V ≃ Set (Pair V) where
  toFun G := {e | e.1 ∈ G.edgeSet}
  invFun S := fromEdgeSet {e | ∃ h : ¬ e.IsDiag, ⟨e, h⟩ ∈ S}
  left_inv G := by
    ext x y
    simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet, Sym2.mk_isDiag_iff]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨h.ne, h⟩, h.ne⟩⟩
  right_inv S := by
    ext ⟨e, he⟩
    induction e with | _ x y =>
    simp only [Set.mem_ofPred_eq, mem_edgeSet, fromEdgeSet_adj]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨he, h⟩, he⟩⟩


/-- Permutations of the vertex set are exactly the possible underlying
equivalences of these graph isomorphisms. -/
def iso : Setoid (SimpleGraph (Fin 4)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ => ⟨Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

lemma iso_count : Nat.card (Quotient iso) = 11 := by
  let f : Fin 11 → Quotient iso := fun i => Quotient.mk iso (graph i)
  have inj : Function.Injective f := by
    intro i j h
    obtain ⟨e⟩ := (show Nonempty (graph i ≃g graph j) from Quotient.exact h)
    exact only_graph e
  have surj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ G =>
      obtain ⟨i,⟨e⟩⟩ := some_graph G
      exact ⟨i, Quotient.sound (show Nonempty (graph i ≃g G) from ⟨e.symm⟩)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩), Nat.card_fin]

/-- SameCycle partitions the whole vertex type, including singleton cycles. -/
lemma cycles {V : Type*} (σ : Equiv.Perm V) :
    orbitRel (Subgroup.zpowers σ) V = Equiv.Perm.SameCycle.setoid σ := by
  ext x y
  rw [orbitRel_apply, mem_orbit_iff]
  change _ ↔ σ.SameCycle x y
  constructor
  · rintro ⟨⟨g,hg⟩, h⟩
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact Equiv.Perm.SameCycle.symm ⟨k,h⟩
  · intro h
    obtain ⟨k, hk⟩ := h.symm
    exact ⟨⟨σ ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩⟩, hk⟩

theorem table :
    (∀ {V : Type*} [Finite V] (σ : Equiv.Perm V),
      Nat.card (Quotient (orbitRel (Subgroup.zpowers σ) V)) =
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) ∧
    Nat.card (SimpleGraph (Fin 4)) = 64 ∧ Nat.card (Quotient iso) = 11 := by
  refine ⟨fun σ => by rw [cycles], ?_, iso_count⟩
  rw [Nat.card_congr (graphEquiv (Fin 4)), Nat.card_eq_fintype_card, Fintype.card_set]
  unfold Pair
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  decide

end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting2.Small
