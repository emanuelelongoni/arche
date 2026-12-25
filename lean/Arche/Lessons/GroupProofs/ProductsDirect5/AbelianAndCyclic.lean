import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

/-!
# Abelian and cyclic direct products, in two ways
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect5.AbelianAndCyclic

open Subgroup

/-- Any two elements commute. -/
def Abelian (X : Type*) [Group X] : Prop := ∀ x y : X, x * y = y * x

/-- The cyclic group of order two. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- `C₂` is cyclic, but `C₂ × C₂` is not: it has four elements, and the order of a pair is the
least common multiple of two numbers that divide two. -/
theorem klein_not_cyclic : IsCyclic C₂ ∧ ¬ IsCyclic (C₂ × C₂) := by
  refine ⟨inferInstance, fun h => ?_⟩
  obtain ⟨c, hc⟩ := h.exists_generator
  have four : orderOf c = 4 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hc, Nat.card_prod]
    simp [C₂]
  have divides : ∀ x : C₂, orderOf x ∣ 2 := fun x => by
    have h := orderOf_dvd_natCard x
    simpa [C₂] using h
  have two : orderOf c ∣ 2 := by
    rw [Prod.orderOf]
    exact Nat.lcm_dvd (divides _) (divides _)
  rw [four] at two
  exact absurd (Nat.le_of_dvd two_pos two) (by decide)

variable {G H : Type*} [Group G] [Group H]

/-- Certifies `grp.products.product-abelian-iff.proof-coordinatewise`: two pairs commute exactly
when their entries do, and the projections carry a generator to generators. -/
theorem abelian_cyclic_coordinatewise :
    (Abelian (G × H) ↔ Abelian G ∧ Abelian H) ∧
      (IsCyclic (G × H) → IsCyclic G ∧ IsCyclic H) ∧ (IsCyclic C₂ ∧ ¬ IsCyclic (C₂ × C₂)) := by
  have entries : ∀ (g x : G) (h y : H),
      (g, h) * (x, y) = (x, y) * (g, h) ↔ g * x = x * g ∧ h * y = y * h := fun g x h y => by
    rw [Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.mk.injEq]
  refine ⟨⟨fun ab => ⟨fun g x => ?_, fun h y => ?_⟩, fun ab => ?_⟩, fun cyclic => ?_,
    klein_not_cyclic⟩
  · exact ((entries g x 1 1).mp (ab _ _)).1
  · exact ((entries 1 1 h y).mp (ab _ _)).2
  · rintro ⟨g, h⟩ ⟨x, y⟩
    exact (entries g x h y).mpr ⟨ab.1 g x, ab.2 h y⟩
  · obtain ⟨c, hc⟩ := cyclic.exists_generator
    refine ⟨⟨MonoidHom.fst G H c, fun g => ?_⟩, ⟨MonoidHom.snd G H c, fun h => ?_⟩⟩
    · obtain ⟨k, hk⟩ := hc (g, 1)
      refine ⟨k, ?_⟩
      change MonoidHom.fst G H c ^ k = g
      rw [← map_zpow]
      exact congrArg Prod.fst hk
    · obtain ⟨k, hk⟩ := hc (1, h)
      refine ⟨k, ?_⟩
      change MonoidHom.snd G H c ^ k = h
      rw [← map_zpow]
      exact congrArg Prod.snd hk

/-- A group is abelian exactly when it equals its centre. -/
theorem abelian_iff_centre (X : Type*) [Group X] : Abelian X ↔ center X = ⊤ := by
  rw [eq_top_iff]
  exact ⟨fun ab x _ => mem_center_iff.mpr fun y => ab y x,
    fun top x y => mem_center_iff.mp (top (mem_top y)) x⟩

/-- The centre of the product is the product of the centres. -/
theorem centre_of_product : center (G × H) = (center G).prod (center H) :=
  SetLike.coe_injective Set.center_prod

/-- A product of subgroups is everything exactly when both are. -/
theorem prod_eq_top (A : Subgroup G) (B : Subgroup H) : A.prod B = ⊤ ↔ A = ⊤ ∧ B = ⊤ := by
  simp only [eq_top_iff']
  exact ⟨fun h => ⟨fun g => (h (g, 1)).1, fun k => (h (1, k)).2⟩, fun h p => ⟨h.1 p.1, h.2 p.2⟩⟩

/-- Certifies `grp.products.product-abelian-iff.proof-through-the-centre`: the first part through
`Z(G × H) = Z(G) × Z(H)`, the second through the subgroups `G × 1` and `1 × H`. -/
theorem abelian_cyclic_through_centre :
    (Abelian (G × H) ↔ Abelian G ∧ Abelian H) ∧
      (IsCyclic (G × H) → IsCyclic G ∧ IsCyclic H) ∧ (IsCyclic C₂ ∧ ¬ IsCyclic (C₂ × C₂)) := by
  refine ⟨?_, fun cyclic => ⟨?_, ?_⟩, klein_not_cyclic⟩
  · rw [abelian_iff_centre, abelian_iff_centre, abelian_iff_centre, centre_of_product, prod_eq_top]
  · have sub : IsCyclic (MonoidHom.inl G H).range := inferInstance
    exact (MonoidHom.ofInjective (f := MonoidHom.inl G H) (Prod.mk_left_injective 1)).isCyclic.mpr sub
  · have sub : IsCyclic (MonoidHom.inr G H).range := inferInstance
    exact (MonoidHom.ofInjective (f := MonoidHom.inr G H) (Prod.mk_right_injective 1)).isCyclic.mpr sub

end Arche.Lessons.GroupProofs.ProductsDirect5.AbelianAndCyclic
