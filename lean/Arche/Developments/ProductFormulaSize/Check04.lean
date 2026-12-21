import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.ProductFormulaSize.Check04

/-!
Certificate for the check `dev.grp.cosets.product-formula.size.check-04`.

Claims.
1. For any group `G` and subgroups `H K` with `H` finite (no finiteness of `G`), Lagrange applied
   to the subgroup `K ∩ H` (as `K.subgroupOf H`) of the finite group `H` reads
   `|H ∩ K| * [H : H ∩ K] = |H|`, with `[H : H ∩ K]` Mathlib's `K.relIndex H`.
2. In `S₃`, for `H = {e, (1 2)}` and `K = {e, (2 3)}` the set `HK` is not the carrier of any
   subgroup: it contains `x, y` with `x * y ∉ HK`.
3. The additive group `ℤ × ℤ/2` is infinite, `H = {(0,0),(0,1)}` is a finite subgroup with
   `|H| = 2`, and the product formula `|H + H| = |H| * |H| / |H ∩ H|` holds for `H = K`.
-/

/-! ### Claim 1 -/

theorem lagrange_on_H {G : Type*} [Group G] (H K : Subgroup G) [Finite H] :
    Nat.card (H ⊓ K : Subgroup G) * K.relIndex H = Nat.card H := by
  have := Subgroup.relIndex_mul_card (H := K) (K := H)
  rw [inf_comm, mul_comm]
  exact this

/-! ### Claim 2 -/

/-- `H = {1, (1 2)}` in `S₃`. -/
def H3 : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {1, Equiv.swap 0 1}
  mul_mem' := by decide +revert
  one_mem' := by decide
  inv_mem' := by decide +revert

/-- `K = {1, (2 3)}` in `S₃`. -/
def K3 : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {1, Equiv.swap 1 2}
  mul_mem' := by decide +revert
  one_mem' := by decide
  inv_mem' := by decide +revert

theorem HK_explicit :
    ((H3 : Set (Equiv.Perm (Fin 3))) * (K3 : Set (Equiv.Perm (Fin 3)))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2} := by
  ext x
  simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    change a ∈ ({1, Equiv.swap 0 1} : Set _) at ha
    change b ∈ ({1, Equiv.swap 1 2} : Set _) at hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, H3.one_mem, 1, K3.one_mem, by simp⟩
    · exact ⟨_, Or.inr rfl, 1, K3.one_mem, by simp⟩
    · exact ⟨1, H3.one_mem, _, Or.inr rfl, by simp⟩
    · exact ⟨_, Or.inr rfl, _, Or.inr rfl, rfl⟩

theorem not_subgroup_HK :
    ¬ ∃ L : Subgroup (Equiv.Perm (Fin 3)),
      (L : Set (Equiv.Perm (Fin 3))) = (H3 : Set _) * (K3 : Set _) := by
  rintro ⟨L, hL⟩
  have hx : Equiv.swap 0 1 * Equiv.swap 1 2 ∈ (H3 : Set (Equiv.Perm (Fin 3))) * (K3 : Set _) := by
    rw [HK_explicit]; simp
  rw [← hL] at hx
  have hx' : Equiv.swap 0 1 * Equiv.swap 1 2 ∈ L := hx
  have h2 : (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1 * Equiv.swap 1 2) ∈
      (L : Set (Equiv.Perm (Fin 3))) := L.mul_mem hx' hx'
  rw [hL, HK_explicit] at h2
  revert h2
  decide

theorem exists_x_y_not_closed :
    ∃ x ∈ (H3 : Set (Equiv.Perm (Fin 3))) * (K3 : Set _),
    ∃ y ∈ (H3 : Set (Equiv.Perm (Fin 3))) * (K3 : Set _),
      x * y ∉ (H3 : Set (Equiv.Perm (Fin 3))) * (K3 : Set _) := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_, Equiv.swap 0 1 * Equiv.swap 1 2, ?_, ?_⟩
  · rw [HK_explicit]; simp
  · rw [HK_explicit]; simp
  · rw [HK_explicit]; decide

/-! ### Claim 3 -/

/-- `H = {(0,0),(0,1)}` in `ℤ × ZMod 2`. -/
def Hz : AddSubgroup (ℤ × ZMod 2) where
  carrier := {p | p.1 = 0}
  add_mem' := by
    intro a b ha hb
    have ha' : a.1 = 0 := ha
    have hb' : b.1 = 0 := hb
    show (a + b).1 = 0
    simp [ha', hb']
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    have ha' : a.1 = 0 := ha
    show (-a).1 = 0
    simp [ha']

theorem Hz_carrier : (Hz : Set (ℤ × ZMod 2)) = {(0, 0), (0, 1)} := by
  ext p
  obtain ⟨a, b⟩ := p
  change a = 0 ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro rfl
    revert b; decide
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

theorem Hz_card : Nat.card Hz = 2 := by
  have : Nat.card (Hz : Set (ℤ × ZMod 2)) = 2 := by
    rw [Hz_carrier, Nat.card_coe_set_eq, Set.ncard_pair]
    simp
  exact this

theorem Hz_add_Hz : (Hz : Set (ℤ × ZMod 2)) + (Hz : Set (ℤ × ZMod 2)) = (Hz : Set _) := by
  ext p
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Hz.add_mem ha hb
  · intro hp
    exact ⟨0, Hz.zero_mem, p, hp, by simp⟩

theorem Hz_inf : (Hz ⊓ Hz : AddSubgroup (ℤ × ZMod 2)) = Hz := inf_idem _

theorem claim3 :
    Infinite (ℤ × ZMod 2) ∧ Nat.card Hz = 2 ∧
    ((Hz : Set (ℤ × ZMod 2)) + (Hz : Set (ℤ × ZMod 2))).ncard =
      Nat.card Hz * Nat.card Hz / Nat.card (Hz ⊓ Hz : AddSubgroup (ℤ × ZMod 2)) := by
  refine ⟨inferInstance, Hz_card, ?_⟩
  rw [Hz_add_Hz, Hz_inf, Hz_card, ← Nat.card_coe_set_eq]
  have : Nat.card (Hz : Set (ℤ × ZMod 2)) = 2 := Hz_card
  rw [this]

theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G) [Finite H],
      Nat.card (H ⊓ K : Subgroup G) * K.relIndex H = Nat.card H) ∧
    (¬ ∃ L : Subgroup (Equiv.Perm (Fin 3)),
      (L : Set (Equiv.Perm (Fin 3))) = (H3 : Set _) * (K3 : Set _)) ∧
    (∃ x ∈ (H3 : Set (Equiv.Perm (Fin 3))) * (K3 : Set _),
     ∃ y ∈ (H3 : Set (Equiv.Perm (Fin 3))) * (K3 : Set _),
      x * y ∉ (H3 : Set (Equiv.Perm (Fin 3))) * (K3 : Set _)) ∧
    (Infinite (ℤ × ZMod 2) ∧ Nat.card Hz = 2 ∧
    ((Hz : Set (ℤ × ZMod 2)) + (Hz : Set (ℤ × ZMod 2))).ncard =
      Nat.card Hz * Nat.card Hz / Nat.card (Hz ⊓ Hz : AddSubgroup (ℤ × ZMod 2))) :=
  ⟨fun _ _ H K _ => lagrange_on_H H K, not_subgroup_HK, exists_x_y_not_closed, claim3⟩

end Arche.Developments.ProductFormulaSize.Check04
