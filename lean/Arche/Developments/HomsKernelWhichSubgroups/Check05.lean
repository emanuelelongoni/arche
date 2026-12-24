import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
namespace Arche.Developments.HomsKernelWhichSubgroups.Check05

open scoped Pointwise
abbrev Z := ZMod 12

def row (s : Finset Z) (q k : ℕ) : Prop :=
  ∃ N : AddSubgroup Z, (∀ x, x ∈ N ↔ x ∈ s) ∧ Nat.card (Z ⧸ N) = q ∧
    Nat.card {x : Z // QuotientAddGroup.mk' N x = QuotientAddGroup.mk' N 7} = k

lemma count (s : Finset Z) (q k : ℕ) (hz : 0 ∈ s)
    (ha : ∀ a b : Z, a ∈ s → b ∈ s → a+b ∈ s)
    (hn : ∀ a : Z, a ∈ s → -a ∈ s) (hk : s.card = k)
    (hq : ∀ m : ℕ, m*k = 12 → m = q) : row s q k := by
  let N : AddSubgroup Z := ⟨⟨⟨↑s, fun {a b} => ha a b⟩, hz⟩, fun {a} => hn a⟩
  have size : Nat.card N = k := by
    change Nat.card ↥s = k
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hk]
  refine ⟨N, fun _ => Iff.rfl, hq _ ?_, ?_⟩
  · rw [← size, ← N.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_eq_fintype_card,
        ZMod.card]
  · have eq : {x : Z | QuotientAddGroup.mk' N x = QuotientAddGroup.mk' N 7} =
        (7 : Z) +ᵥ (N : Set Z) := by
      ext x
      change (x : Z ⧸ N) = ((7 : Z) : Z ⧸ N) ↔ _
      rw [eq_comm, QuotientAddGroup.eq, mem_leftAddCoset_iff]
      rfl
    rw [← size]
    apply Nat.card_congr
    exact (Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp eq x)).trans (AddSubgroup.leftCosetEquivAddSubgroup (s := N) 7)

theorem certificate : row {0,6} 6 2 ∧ row {0,4,8} 4 3 ∧ row {0,3,6,9} 3 4 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals apply count <;> first | decide | omega

#print axioms certificate
end Arche.Developments.HomsKernelWhichSubgroups.Check05
