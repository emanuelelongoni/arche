import Arche.Drills.Items.TwentyEightGroups
import Arche.Lessons.Foundations.MixedSheet

set_option autoImplicit false

namespace Arche.Lessons.Astra.ZooPlan1.Hamilton

open Subgroup Arche.Drills.Items.TwentyEightGroups Arche.Lessons.Foundations.MixedSheet

def Hamiltonian (G : Type*) [Group G] : Prop :=
  (¬ ∀ x y : G, x * y = y * x) ∧ ∀ H : Subgroup G, H.Normal

variable {G K : Type*} [Group G] [Group K]

private theorem comm (h : Hamiltonian G) {A : Type*} [CommGroup A] (e : G ≃* A) : False :=
  h.1 fun x y => e.injective (by rw [map_mul, map_mul, mul_comm])

private theorem normals (h : Hamiltonian G) (e : G ≃* K) (S : Subgroup K) : S.Normal := by
  constructor
  intro x hx b
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective b
  rw [← map_inv, ← map_mul, ← map_mul]
  exact (h.2 (S.comap e.toMonoidHom)).conj_mem x hx b

private theorem moved [Finite G] (a b : G) (ha : orderOf a = 2)
    (h : b * a * b⁻¹ ≠ 1 ∧ b * a * b⁻¹ ≠ a) : ¬ (zpowers a).Normal := by
  intro hn
  obtain ⟨k,hk,hpow⟩ := as_power (hn.conj_mem a (mem_zpowers a) b)
  rw [ha] at hk
  interval_cases k
  · exact h.1 (hpow.symm.trans (pow_zero a))
  · exact h.2 (hpow.symm.trans (pow_one a))

/-- Conjugate (12) by (123). -/
theorem symmetric :
    ¬ (zpowers (Equiv.swap (0 : Fin 3) 1)).Normal := by
  apply moved _ (finRotate 3)
  · exact orderOf_eq_prime (by decide) (by decide)
  · decide

/-- Conjugate the reflection by a quarter turn. -/
theorem dihedral : ¬ (zpowers (DihedralGroup.sr 0 : DihedralGroup 4)).Normal :=
  moved _ (.r 1) (DihedralGroup.orderOf_sr _) (by decide)

theorem minimum [Finite G] (h : Hamiltonian G) : 8 ≤ Nat.card G := by
  by_contra! hsmall
  have hp := Nat.card_pos (α := G)
  have hc : ¬ IsCyclic G := fun _ => h.1 (IsCyclic.isMulCommutative (α := G)).is_comm.comm
  have hprime : ¬ (Nat.card G).Prime := by
    intro hp'
    let _ : Fact (Nat.card G).Prime := ⟨hp'⟩
    exact hc (isCyclic_of_prime_card (p := Nat.card G) rfl)
  have hcases : Nat.card G = 1 ∨ Nat.card G = 4 ∨ Nat.card G = 6 := by
    revert hprime
    interval_cases (Nat.card G) <;> decide
  rcases hcases with h1 | h4 | h6
  · have := (Nat.card_eq_one_iff_unique.mp h1).1
    exact h.1 fun _ _ => Subsingleton.elim _ _
  · exact h.1 (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h4).is_comm.comm
  · obtain ⟨e⟩ := (exerciseGroupsOfOrderSix h6).resolve_left hc
    exact symmetric (normals h e _)

theorem unique (h : Hamiltonian G) (h8 : Nat.card G = 8) :
    Nonempty (G ≃* QuaternionGroup 2) := by
  rcases list8 h8 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | hq
  · exact (comm h e).elim
  · exact (comm h e).elim
  · exact (comm h e).elim
  · exact (dihedral (normals h e _)).elim
  · exact hq

local notation "Q" => QuaternionGroup 2

theorem size : Nat.card Q = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

/-- The order-two subgroup consists of 1 and the central involution −1. -/
theorem two (S : Subgroup Q) (h : Nat.card S = 2) :
    (S : Set Q) = {1, QuaternionGroup.a 2} ∧ S ≤ center Q := by
  have casesS (x : Q) (hx : x ∈ S) : x = 1 ∨ x = .a 2 := by
    have hs := pow_card_eq_one' (x := (⟨x,hx⟩ : S))
    rw [h] at hs
    have sq : x ^ 2 = 1 := congrArg Subtype.val hs
    exact (by decide : ∀ t : Q, t ^ 2 = 1 → t = 1 ∨ t = .a 2) x sq
  have bot : S ≠ ⊥ := fun he => (by decide : (2 : ℕ) ≠ 1) (h.symm.trans (card_eq_one.mpr he))
  obtain ⟨z,hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp bot
  have hz' := (casesS z z.property).resolve_left (fun e => hz (Subtype.ext e))
  constructor
  · ext x
    constructor
    · exact casesS x
    · rintro (rfl | rfl)
      · exact S.one_mem
      · exact hz' ▸ z.property
  · intro x hx
    rw [mem_center_iff]
    rcases casesS x hx with rfl | rfl
    · simp
    · decide

/-- Every subgroup of size two is central, and every subgroup of size four has index two. -/
theorem quaternion : Hamiltonian Q := by
  refine ⟨fun h => (by decide : (QuaternionGroup.a 1 : Q) * .xa 0 ≠ .xa 0 * .a 1)
    (h _ _), ?_⟩
  intro S
  have hi := S.card_mul_index
  rw [size] at hi
  have hd : Nat.card S ∣ 8 := ⟨_,hi.symm⟩
  have hp := Nat.le_of_dvd (by decide : 0 < 8) hd
  have hcases : Nat.card S = 1 ∨ Nat.card S = 2 ∨ Nat.card S = 4 ∨ Nat.card S = 8 := by
    revert hd
    interval_cases (Nat.card S) <;> decide
  rcases hcases with h | h | h | h
  · rw [Subgroup.card_eq_one.mp h]
    infer_instance
  · constructor
    intro x hx g
    rw [(mem_center_iff.mp ((two S h).2 hx)) g, mul_inv_cancel_right]
    exact hx
  · rw [h] at hi
    exact normal_of_index_eq_two (by omega)
  · rw [h] at hi
    rw [Subgroup.index_eq_one.mp (show S.index = 1 by omega)]
    infer_instance

/-- grp.zoo.smallest-hamiltonian-group.proof-check-the-nonabelian-candidates -/
theorem certificate :
    (Nat.card Q = 8 ∧ Hamiltonian Q) ∧
    ∀ (G : Type*) [Group G] [Finite G], Hamiltonian G →
      8 ≤ Nat.card G ∧ (Nat.card G = 8 → Nonempty (G ≃* Q)) :=
  ⟨⟨size, quaternion⟩, fun _ _ _ h => ⟨minimum h, unique h⟩⟩

end Arche.Lessons.Astra.ZooPlan1.Hamilton
