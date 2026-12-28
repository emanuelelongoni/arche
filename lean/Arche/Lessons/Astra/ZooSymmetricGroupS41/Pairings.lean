import Arche.Lessons.CertFour.PermSmall.S4ModV

namespace Arche.Lessons.Astra.ZooSymmetricGroupS41.Pairings
open Equiv Equiv.Perm Arche.Lessons.CertFour.PermSmall
open Shared KleinFour S4ModV

def v (p : Pairing) : Perm (Fin 4) :=
  if p = p1 then d1 else if p = p2 then d2 else d3

lemma blocks : ∀ (p : Pairing) (i : Fin 4), v p i ≠ i ∧ {i,v p i} ∈ p.val := by
  decide +kernel

lemma inj : Function.Injective v := by
  intro p q eq
  exact (show ∀ p q, v p 3 = v q 3 → p = q by decide +kernel) p q (congrArg (· 3) eq)

lemma conj (g : Perm (Fin 4)) (p : Pairing) : v (φ g p) = g * v p * g⁻¹ := by
  apply Equiv.ext
  intro i
  obtain ⟨j,rfl⟩ := g.surjective i
  rw [mul_apply, mul_apply, show g⁻¹ (g j) = j from g.symm_apply_apply j]
  have h : ({g j, g (v p j)} : Finset _) ∈ (φ g p).val := by
    rw [rule]
    exact Finset.mem_image.mpr ⟨_, (blocks p j).2, by simp⟩
  have eq := ((φ g p).2.2 (g j)).unique ⟨(blocks (φ g p) (g j)).2, by simp⟩ ⟨h,by simp⟩
  have mem : v (φ g p) (g j) ∈ ({g j, g (v p j)} : Finset _) := by rw [← eq]; simp
  simpa only [Finset.mem_insert, Finset.mem_singleton, false_or, (blocks (φ g p) (g j)).1] using mem

theorem certificate :
    Nat.card Pairing = 3 ∧ (∀ g p, (φ g p).val = p.val.image fun s => s.image g) ∧
    Function.Surjective φ ∧ φ.ker = V ∧ (∀ g, g ∈ V ↔ g = 1 ∨ g.cycleType = {2,2}) ∧
    V.Normal ∧ Nonempty (Perm (Fin 4) ⧸ V ≃* Perm (Fin 3)) ∧
    (∀ p i, v p i ≠ i ∧ {i,v p i} ∈ p.val) ∧
    Function.Bijective (φ.comp S.subtype) ∧
    (∀ g : S, ∀ p, v (φ g.val p) 3 = g.val (v p 3)) ∧
    (∀ g p, v (φ g p) = g * v p * g⁻¹) := by
  obtain ⟨c, _, onto, ker, q, bij, _⟩ := S4ModV.byPairings
  refine ⟨c,rule,onto,ker,fun g => by rw [mem_V,type_iff],inferInstance,q,blocks,
    e.bijective.comp bij,?_,conj⟩
  intro g p
  have fix : g.val⁻¹ 3 = 3 := MulAction.mem_stabilizer_iff.mp (S.inv_mem g.property)
  rw [conj, mul_apply, mul_apply, fix]

end Arche.Lessons.Astra.ZooSymmetricGroupS41.Pairings
