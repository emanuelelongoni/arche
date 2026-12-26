import Arche.Lessons.Astra.ZooDicyclicGroups1.Forms
import Arche.Lessons.PGroups.QuaternionQuotient
import Arche.Lessons.Homomorphisms.Isomorphisms
import Arche.Drills.Items.TwentyEightGroups

namespace Arche.Lessons.Astra.ZooDicyclicGroups1.Sheet
open Subgroup Arche.Lessons.GroupProofs.FreePresentations1.DicyclicMatrices
open Arche.Drills.Items.TwentyAndTwentyEight
open scoped commutatorElement

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {G : Type*} [Group G] {a b : G}
abbrev Q := QuaternionGroup 3
abbrev A : Q := QuaternionGroup.a 1
abbrev B : Q := QuaternionGroup.xa 0

def orders (o : G → ℕ) (a b : G) : Prop :=
  ∀ x : G, (o x = 1 ↔ x = 1) ∧ (o x = 2 ↔ x = a^3) ∧
    (o x = 3 ↔ x = a^2 ∨ x = a^4) ∧ (o x = 6 ↔ x = a ∨ x = a^5) ∧
    (o x = 4 ↔ ∃ i : Fin 6, x = a^i.val * b) ∧
    (o x = 4 ↔ x = b ∨ x = b⁻¹ ∨ x = a*b ∨ x = (a*b)⁻¹ ∨
      x = a^2*b ∨ x = (a^2*b)⁻¹)

def classes (c : G → G → Prop) (a b : G) : Prop :=
  ∀ x : G, (c 1 x ↔ x = 1) ∧ (c (a^3) x ↔ x = a^3) ∧
    (c a x ↔ x = a ∨ x = a^5) ∧ (c (a^2) x ↔ x = a^2 ∨ x = a^4) ∧
    (c b x ↔ x = b ∨ x = a^2*b ∨ x = a^4*b) ∧
    (c (a*b) x ↔ x = a*b ∨ x = a^3*b ∨ x = a^5*b)

theorem data (e : Q ≃* G) :
    orders orderOf (e A) (e B) ∧ classes IsConj (e A) (e B) := by
  have oe (x : Q) : orderOf (e x) = orderDicyclic 3 x := (e.orderOf_eq _).trans (order_dicyclic _ _)
  have ce (x y : Q) : IsConj (e x) (e y) ↔ ∃ z : Q, z*x*z⁻¹ = y := by
    rw [isConj_iff, e.surjective.exists]
    simp only [← map_inv, ← map_mul, e.injective.eq_iff]
  constructor
  · rw [orders, e.surjective.forall]
    simp only [← map_one e, ← map_pow, ← map_mul, ← map_inv, oe, e.injective.eq_iff]
    decide +kernel
  · rw [classes, e.surjective.forall]
    simp only [← map_one e, ← map_pow, ← map_mul, ce, e.injective.eq_iff]
    decide +kernel

theorem centre (e : Q ≃* G) :
    (∀ x : G, x ∈ center G ↔ x = 1 ∨ x = (e A)^3) ∧
    Nonempty (G ⧸ center G ≃* DihedralGroup 3) ∧
    Nonempty (DihedralGroup 3 ≃* Equiv.Perm (ZMod 3)) := by
  obtain ⟨hc, _, ⟨q⟩, _⟩ := PGroups.QuaternionQuotient.centreAndQuotient (m := 3) (by decide)
  refine ⟨?_, ⟨(QuotientGroup.congr _ _ e.symm (map_center_eq _)).trans q⟩,
    ⟨Homomorphisms.Isomorphisms.triangleNormalFormIsomorphism⟩⟩
  rw [e.surjective.forall]
  intro x
  rw [← map_center_eq e, mem_map_equiv, e.symm_apply_apply, hc, ← map_one e, ← map_pow,
    e.injective.eq_iff, e.injective.eq_iff]
  simp [A, QuaternionGroup.a_one_pow]

theorem counts (e : G ≃* Q) :
    count G 1 = 1 ∧ count G 2 = 1 ∧ count G 3 = 2 ∧ count G 4 = 6 ∧ count G 6 = 2 := by
  simp only [count_congr e, count_eq (order_dicyclic 3)]
  decide +kernel

theorem different (e : G ≃* Q) :
    ¬ Nonempty (G ≃* DihedralGroup 6) ∧ ¬ Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have n := (counts e).2.1
  have d : count (DihedralGroup 6) 2 = 7 := by rw [count_eq (order_dihedral 6)]; decide +kernel
  have alt : count (alternatingGroup (Fin 4)) 2 = 3 := by
    rw [Arche.Drills.Items.TwentyEightGroups.count_two]
    decide +kernel
  constructor
  · rintro ⟨f⟩
    exact (by decide : (1:ℕ) ≠ 7) (n.symm.trans ((count_congr f 2).trans d))
  · rintro ⟨f⟩
    exact (by decide : (1:ℕ) ≠ 3) (n.symm.trans ((count_congr f 2).trans alt))

#check mem_map_equiv
#check mem_zpowers_iff_mem_range_orderOf
#check _root_.commutator_def
#check Nat.card_congr
