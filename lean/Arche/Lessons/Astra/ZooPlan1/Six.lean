import Arche.Drills.Items.TwentyEightGroups

namespace Arche.Lessons.Astra.ZooPlan1.Six
open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ
variable {G H : Type*} [Group G] [Group H]

abbrev S := Equiv.Perm (Fin 3)

theorem small (hG : Nat.card G < 6) [Finite G] :
    Comm G ∧ (Nat.card G ≠ 4 → IsCyclic G) ∧
    (Nat.card G = 4 → IsCyclic G ∨ Nonempty (G ≃* C 2 × C 2)) := by
  by_cases h : Nat.card G = 4
  · refine ⟨square_comm Nat.prime_two h, fun ne => (ne h).elim, fun _ => ?_⟩
    rcases order_sq Nat.prime_two h with ⟨⟨e⟩⟩ | e
    · exact .inl (isCyclic_of_surjective e.symm e.symm.surjective)
    · exact .inr e
  have cy : IsCyclic G := by
    have pos := Nat.card_pos (α := G)
    by_cases one : Nat.card G = 1
    · exact isCyclic_of_orderOf_eq_card 1 (orderOf_one.trans one.symm)
    apply prime_cyclic
    interval_cases Nat.card G <;> first | decide | omega
  exact ⟨cyclic_comm cy,fun _ => cy,fun e => (h e).elim⟩

lemma iso {K : Type*} [Group K] (h : Nat.card K = 6) (ne : ¬ Comm K) :
      Nonempty (K ≃* DihedralGroup 3) :=
    (order_two_p Nat.prime_three (by decide) h).resolve_left fun c => ne (cyclic_comm c)

theorem certificate :
    (∀ (K : Type*) [Group K] [Finite K], Nat.card K < 6 → Comm K ∧
      (Nat.card K ≠ 4 → IsCyclic K) ∧
      (Nat.card K = 4 → IsCyclic K ∨ Nonempty (K ≃* C 2 × C 2))) ∧
    Nat.card S = 6 ∧ ¬ Comm S ∧
    ∀ (K : Type*) [Group K], Nat.card K = 6 → ¬ Comm K → Nonempty (K ≃* S) := by
  have size : Nat.card S = 6 := by rw [Nat.card_perm]; simp [Nat.factorial]
  have nc : ¬ Comm S := fun h =>
    (by decide : (Equiv.swap 0 1 : S) * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1)
      (h _ _)
  refine ⟨fun _ _ _ h => small h,size,nc,?_⟩
  intro K _ h ne
  obtain ⟨e⟩ := iso h ne
  obtain ⟨f⟩ := iso size nc
  exact ⟨e.trans f.symm⟩
end Arche.Lessons.Astra.ZooPlan1.Six
