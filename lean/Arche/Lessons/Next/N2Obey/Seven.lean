import Arche.Lessons.Next.N2Obey.ThreeOrders
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# The orders 2, 3 and 7
-/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace Arche.Lessons.Next.N2Obey.Seven

open ThreeOrders (T a b rels)

/-! ### Step 1: no commutative quotient -/

/-- In a commutative group `x² = e`, `y³ = e` and `(xy)⁷ = e` give `x = y = e`. -/
lemma commutative {A : Type*} [CommGroup A] {x y : A} (hx : x ^ 2 = 1) (hy : y ^ 3 = 1)
    (hxy : (x * y) ^ 7 = 1) : x = 1 ∧ y = 1 := by
  -- the seventh powers of `x` and `y` are `x` and `y`, so `xy = e`
  have x7 : x ^ 7 = x := by
    calc x ^ 7 = (x ^ 2) ^ 3 * x := by rw [← pow_mul, ← pow_succ]
      _ = x := by rw [hx, one_pow, one_mul]
  have y7 : y ^ 7 = y := by
    calc y ^ 7 = (y ^ 3) ^ 2 * y := by rw [← pow_mul, ← pow_succ]
      _ = y := by rw [hy, one_pow, one_mul]
  rw [mul_pow, x7, y7] at hxy
  have e : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  have x3 : x ^ 3 = 1 := by rwa [e, inv_pow, inv_eq_one] at hy
  have x1 : x = 1 := by rwa [pow_succ, hx, one_mul] at x3
  exact ⟨x1, by rw [e, x1, inv_one]⟩

lemma hom_trivial {A : Type*} [CommGroup A] (f : T 2 3 7 →* A) (g : T 2 3 7) : f g = 1 := by
  obtain ⟨h1, h2⟩ := commutative (x := f (a 2 3 7)) (y := f (b 2 3 7))
    (by rw [← map_pow, ThreeOrders.a_pow, map_one]) (by rw [← map_pow, ThreeOrders.b_pow, map_one])
    (by rw [← map_mul, ← map_pow, ThreeOrders.ab_pow, map_one])
  exact PresentedGroup.generated_by _ f.ker (fun i => by fin_cases i; exacts [h1, h2]) g

/-! ### Step 2: seven points -/

/-- The permutation `(1 2)(4 5)`. The points `1, …, 7` are written `0, …, 6`. -/
def α : Equiv.Perm (Fin 7) := c[0, 1] * c[3, 4]

/-- The permutation `(1 3 4)(2 6 7)`. -/
def β : Equiv.Perm (Fin 7) := c[0, 2, 3] * c[1, 5, 6]

/-- With the right factor first, `αβ = (1 3 5 4 2 6 7)`. -/
lemma αβ_eq : α * β = c[0, 2, 4, 3, 1, 5, 6] := by decide

lemma orders : orderOf α = 2 ∧ orderOf β = 3 ∧ orderOf (α * β) = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide),
    orderOf_eq_prime (by decide) (by decide)⟩

/-! ### Step 3: at least 84 elements -/

/-- The commutator is `(1 4 5 2)(3 6)`. -/
lemma commutator_eq : α * β * α⁻¹ * β⁻¹ = c[0, 3, 4, 1] * c[2, 5] := by decide

lemma commutator_order : orderOf (α * β * α⁻¹ * β⁻¹) = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

/-- The relators `a²`, `b³`, `(ab)⁷`, `(aba⁻¹b⁻¹)⁴`. -/
def fourRels : Set (FreeGroup (Fin 2)) :=
  {.of 0 ^ 2, .of 1 ^ 3, (.of 0 * .of 1) ^ 7,
    (.of 0 * .of 1 * (.of 0)⁻¹ * (.of 1)⁻¹) ^ 4}

/-- The group `⟨a, b | a², b³, (ab)⁷, (aba⁻¹b⁻¹)⁴⟩`. -/
abbrev Q := PresentedGroup fourRels

/-- The homomorphism with `a ↦ α`, `b ↦ β`. -/
def toPerm : Q →* Equiv.Perm (Fin 7) :=
  PresentedGroup.toGroup (f := ![α, β]) (by
    rintro _ (rfl | rfl | rfl | rfl) <;>
      simp only [map_pow, map_mul, map_inv, FreeGroup.lift_apply_of] <;> decide)

lemma toPerm_a : toPerm (PresentedGroup.of 0) = α := PresentedGroup.toGroup.of _
lemma toPerm_b : toPerm (PresentedGroup.of 1) = β := PresentedGroup.toGroup.of _

/-- The number of elements of the image is divisible by `84`. -/
lemma image_card : 84 ∣ Nat.card toPerm.range := by
  have hα : α ∈ toPerm.range := ⟨_, toPerm_a⟩
  have hβ : β ∈ toPerm.range := ⟨_, toPerm_b⟩
  have h3 : 3 ∣ Nat.card toPerm.range := orders.2.1 ▸ Subgroup.orderOf_dvd_natCard _ hβ
  have h7 : 7 ∣ Nat.card toPerm.range :=
    orders.2.2.symm.dvd.trans (Subgroup.orderOf_dvd_natCard _ (mul_mem hα hβ))
  have h4 : 4 ∣ Nat.card toPerm.range := commutator_order ▸ Subgroup.orderOf_dvd_natCard _
    (mul_mem (mul_mem (mul_mem hα hβ) (inv_mem hα)) (inv_mem hβ))
  omega

lemma at_least : 84 ≤ ENat.card Q := by
  have h : 84 ≤ Nat.card toPerm.range := Nat.le_of_dvd Nat.card_pos image_card
  calc (84 : ℕ∞) ≤ (Nat.card toPerm.range : ℕ∞) := by exact_mod_cast h
    _ = ENat.card toPerm.range := ENat.card_eq_coe_natCard _ |>.symm
    _ ≤ ENat.card Q := ENat.card_le_card_of_injective
        (Function.injective_surjInv toPerm.rangeRestrict_surjective)

/-- x.grp.obey.seven.solution. Let `T = ⟨a, b | a², b³, (ab)⁷⟩`.
(a) `T` is infinite, and every homomorphism from `T` to a commutative group sends everything to `e`.
(b) The permutations `α = (1 2)(4 5)` and `β = (1 3 4)(2 6 7)` have the orders `2`, `3`, and `αβ` is
`(1 3 5 4 2 6 7)`, with the order `7`.
(c) The commutator of `α` and `β` is `(1 4 5 2)(3 6)`, with the order `4`, and the group
`⟨a, b | a², b³, (ab)⁷, (aba⁻¹b⁻¹)⁴⟩` has at least `84` elements. -/
theorem seven :
    (Infinite (T 2 3 7) ∧
      ∀ (A : Type*) [CommGroup A] (f : T 2 3 7 →* A) (g : T 2 3 7), f g = 1) ∧
    (α * β = c[0, 2, 4, 3, 1, 5, 6] ∧
      orderOf α = 2 ∧ orderOf β = 3 ∧ orderOf (α * β) = 7) ∧
    (α * β * α⁻¹ * β⁻¹ = c[0, 3, 4, 1] * c[2, 5] ∧ orderOf (α * β * α⁻¹ * β⁻¹) = 4 ∧
      84 ≤ ENat.card Q) :=
  ⟨⟨(ThreeOrders.commutator_infinite (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2, fun _ _ => hom_trivial⟩,
    ⟨αβ_eq, orders⟩, commutator_eq, commutator_order, at_least⟩

end Arche.Lessons.Next.N2Obey.Seven
