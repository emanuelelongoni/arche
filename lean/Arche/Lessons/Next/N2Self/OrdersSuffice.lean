import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-! # Generators need not go to generators of the same orders

Certificate for `grp.self.false-orders-suffice.witness`. The points `1, 2, 3, 4` of the text are
`0, 1, 2, 3` here. The product of permutations has the right factor first, as in the text. -/

namespace Arche.Lessons.Next.N2Self.OrdersSuffice

open Equiv Equiv.Perm Subgroup

/-- `(1 2 3)` -/
def x : Perm (Fin 4) := c[0, 1, 2]
/-- `(1 3 2)` -/
def x' : Perm (Fin 4) := c[0, 2, 1]
/-- `(1 2 3 4)` -/
def y : Perm (Fin 4) := c[0, 1, 2, 3]

theorem x'_eq : x' = x⁻¹ := by decide

theorem order_x : orderOf x = 3 :=
  orderOf_eq_prime (by decide) (by decide)

theorem order_x' : orderOf x' = 3 := by rw [x'_eq, orderOf_inv, order_x]

theorem order_y : orderOf y = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

/-- Both pairs generate the same subgroup, because `x' = x⁻¹`. -/
theorem same_subgroup : closure {x', y} = closure {x, y} := by
  rw [x'_eq]
  apply le_antisymm <;> rw [closure_le] <;> rintro z (rfl | rfl)
  · exact inv_mem (subset_closure (by simp))
  · exact subset_closure (by simp)
  · exact inv_mem_iff.mp (subset_closure (by simp))
  · exact subset_closure (by simp)

/-- The pair `x, y` generates the whole group. -/
theorem generate : closure {x, y} = (⊤ : Subgroup (Perm (Fin 4))) := by
  set H := closure {x, y}
  have hx : x ∈ H := subset_closure (by simp)
  have hy : y ∈ H := subset_closure (by simp)
  have all : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  -- the order of `H` is divisible by `3` and by `4`
  have three : 3 ∣ Nat.card H := order_x.symm.dvd.trans (H.orderOf_dvd_natCard hx)
  have four : 4 ∣ Nat.card H := order_y.symm.dvd.trans (H.orderOf_dvd_natCard hy)
  have div : Nat.card H ∣ 24 := all ▸ H.card_subgroup_dvd_card
  have cases : Nat.card H = 12 ∨ Nat.card H = 24 := by
    have le := Nat.le_of_dvd (by norm_num) div
    interval_cases Nat.card H <;> omega
  rcases cases with small | full
  · exfalso
    -- index two, hence normal with a quotient of order two
    have index : H.index = 2 := by
      have := H.card_mul_index
      rw [small, all] at this
      omega
    have normal : H.Normal := normal_of_index_eq_two index
    have quotient : Nat.card (Perm (Fin 4) ⧸ H) = 2 := index
    -- squares lie in `H`, and an element of order three is a square
    have square (z : Perm (Fin 4)) : z ^ 2 ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← quotient]
      exact pow_card_eq_one'
    have cycles : {z : Perm (Fin 4) | z.IsThreeCycle} ⊆ H := by
      intro z hz
      have cube : z ^ 3 = 1 := hz.orderOf ▸ pow_orderOf_eq_one z
      have : z = (z ^ 2) ^ 2 := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, cube, one_mul]
      rw [this]
      exact square _
    -- so `H` contains the alternating group, which has twelve elements
    have contains : alternatingGroup (Fin 4) ≤ H := by
      rw [← closure_three_cycles_eq_alternating, closure_le]
      exact cycles
    have twelve : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    have equal : alternatingGroup (Fin 4) = H :=
      eq_of_le_of_card_ge contains (by rw [small, twelve])
    -- but `y` is odd
    have even : sign y = 1 := mem_alternatingGroup.mp (equal ▸ hy)
    exact absurd even (by decide)
  · exact eq_top_of_card_eq H (full.trans all.symm)

/-- `grp.self.false-orders-suffice.witness`, refuting `grp.self.false-orders-suffice`. In `S₄` the
pairs `x, y` and `x', y` generate, the orders agree, and no automorphism sends `x` to `x'` and `y` to
`y`: it would send `xy = (1 3 4 2)`, of order four, to `x'y = (3 4)`, of order two. So the general
claim about finite groups is false. The relation in both letters that breaks is `(x⁻¹y)² = e`: it holds
for `x, y` and fails for `x', y`. -/
theorem orders_do_not_suffice :
    (closure {x, y} = ⊤ ∧ closure {x', y} = ⊤ ∧
      orderOf x = 3 ∧ orderOf x' = 3 ∧ orderOf y = 4 ∧
      x * y = c[0, 2, 3, 1] ∧ orderOf (x * y) = 4 ∧
      x' * y = swap 2 3 ∧ orderOf (x' * y) = 2 ∧
      (x⁻¹ * y) ^ 2 = 1 ∧ (x'⁻¹ * y) ^ 2 ≠ 1 ∧
      ¬ ∃ f : MulAut (Perm (Fin 4)), f x = x' ∧ f y = y) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G] (a b a' b' : G),
      closure {a, b} = ⊤ → closure {a', b'} = ⊤ →
      orderOf a' = orderOf a → orderOf b' = orderOf b →
      ∃ f : MulAut G, f a = a' ∧ f b = b' := by
  have hxy : orderOf (x * y) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have hxy' : orderOf (x' * y) = 2 := orderOf_eq_prime (by decide) (by decide)
  have none : ¬ ∃ f : MulAut (Perm (Fin 4)), f x = x' ∧ f y = y := by
    rintro ⟨f, fx, fy⟩
    have image : f (x * y) = x' * y := by rw [map_mul, fx, fy]
    have order : orderOf (f (x * y)) = orderOf (x * y) := f.orderOf_eq _
    rw [image, hxy, hxy'] at order
    exact absurd order (by decide)
  have generate' : closure {x', y} = (⊤ : Subgroup (Perm (Fin 4))) :=
    same_subgroup.trans generate
  refine ⟨⟨generate, generate', order_x, order_x', order_y, by decide, hxy, by decide, hxy',
    by decide, by decide, none⟩,
    fun claim => none ?_⟩
  exact claim _ x y x' y generate generate' (order_x'.trans order_x.symm) rfl

end Arche.Lessons.Next.N2Self.OrdersSuffice
