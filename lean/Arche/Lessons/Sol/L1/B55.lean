import Mathlib

/-!
Witness that a property of generators need not pass to the generated subgroup: two
transpositions of order two in `S₃`. Points `1, 2, 3` of the text are `0, 1, 2` of `Fin 3`.
-/

namespace Arche.Lessons.Sol.L1.B55

open Equiv Equiv.Perm

lemma sq_eq_one_iff_order_le_two {G : Type*} [Group G] (x : G) :
    x ^ 2 = 1 ↔ IsOfFinOrder x ∧ orderOf x ≤ 2 := by
  constructor
  · intro h
    exact ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, h⟩,
      orderOf_le_of_pow_eq_one (by norm_num) h⟩
  · rintro ⟨hf, hle⟩
    have hpos := hf.orderOf_pos
    have : orderOf x ∣ 2 := by
      rcases (show orderOf x = 1 ∨ orderOf x = 2 by omega) with h | h <;> simp [h]
    exact orderOf_dvd_iff_pow_eq_one.1 this

/-- grp.foundations.false-property-of-generators-passes-to-generated-subgroup.witness -/
theorem generatorsOrderTwo :
    let a : Perm (Fin 3) := swap 0 1;
    let b : Perm (Fin 3) := swap 1 2;
    let S : Set (Perm (Fin 3)) := {a, b};
    (orderOf a = 2 ∧ orderOf b = 2) ∧
    (a * b = swap 0 1 * swap 1 2 ∧ (a * b) 0 = 1 ∧ (a * b) 1 = 2 ∧ (a * b) 2 = 0 ∧
      (a * b).IsThreeCycle ∧ orderOf (a * b) = 3 ∧ a * b ∈ Subgroup.closure S) ∧
    (∀ g : Perm (Fin 3), orderOf g ≤ 2 ↔ g = 1 ∨ g.IsSwap) ∧
    (∀ g : Perm (Fin 3), g.IsSwap ↔ g = swap 0 1 ∨ g = swap 1 2 ∨ g = swap 0 2) ∧
    (¬ ∃ H : Subgroup (Perm (Fin 3)), (H : Set (Perm (Fin 3))) = {g | orderOf g ≤ 2}) ∧
    (∀ s t : Perm (Fin 3), s.IsSwap → t.IsSwap → s ≠ t → (s * t).IsThreeCycle) ∧
    (¬ ∀ (G : Type) [Group G] (T : Set G),
        (∀ x ∈ T, IsOfFinOrder x ∧ orderOf x ≤ 2) →
          ∀ y ∈ Subgroup.closure T, IsOfFinOrder y ∧ orderOf y ≤ 2) ∧
    (∀ (G : Type*) [Group G] (x : G),
        ∃ C : Subgroup G, (C : Set G) = {y | Commute x y}) ∧
    (∀ (G : Type*) [Group G] (x y : G), Commute x y → (x * y) ^ 2 = x ^ 2 * y ^ 2) ∧
    (∀ (G : Type*) [CommGroup G],
        (∃ H : Subgroup G, (H : Set G) = {x | x ^ 2 = 1}) ∧
        (∀ x : G, x ^ 2 = 1 ↔ IsOfFinOrder x ∧ orderOf x ≤ 2) ∧
        ∀ T : Set G, (∀ x ∈ T, IsOfFinOrder x ∧ orderOf x ≤ 2) →
          ∀ y ∈ Subgroup.closure T, IsOfFinOrder y ∧ orderOf y ≤ 2) := by
  intro a b S
  have le2 : ∀ g : Perm (Fin 3), orderOf g ≤ 2 ↔ g ^ 2 = 1 := by
    intro g
    rw [sq_eq_one_iff_order_le_two g]
    exact ⟨fun h => ⟨isOfFinOrder_of_finite g, h⟩, fun h => h.2⟩
  have ha : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
  have hb : orderOf b = 2 := orderOf_eq_prime (by decide) (by decide)
  have h3 : orderOf (a * b) = 3 := orderOf_eq_prime (by decide) (by decide)
  have tc : ∀ s t : Perm (Fin 3), s.IsSwap → t.IsSwap → s ≠ t → (s * t).IsThreeCycle := by
    unfold Equiv.Perm.IsSwap Equiv.Perm.IsThreeCycle
    decide
  have hmem : a * b ∈ Subgroup.closure S :=
    mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  refine ⟨⟨ha, hb⟩, ⟨rfl, by decide, by decide, by decide, ?_, h3, hmem⟩, ?_, ?_, ?_, tc, ?_,
    ?_, ?_, ?_⟩
  · exact tc a b ⟨0, 1, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩ (by decide)
  · intro g
    rw [le2]
    revert g
    unfold Equiv.Perm.IsSwap
    decide
  · intro g
    revert g
    unfold Equiv.Perm.IsSwap
    decide
  · rintro ⟨H, hH⟩
    have m : ∀ g, g ∈ H ↔ orderOf g ≤ 2 := fun g => by
      rw [← SetLike.mem_coe, hH]; rfl
    have := (m _).1 (mul_mem ((m a).2 ha.le) ((m b).2 hb.le))
    omega
  · intro h
    have := h (Perm (Fin 3)) S (by
      rintro x (rfl | rfl)
      · exact ⟨isOfFinOrder_of_finite _, ha.le⟩
      · exact ⟨isOfFinOrder_of_finite _, hb.le⟩) _ hmem
    omega
  · intro G _ x
    refine ⟨Subgroup.centralizer {x}, ?_⟩
    ext y
    simp [Subgroup.mem_centralizer_iff, Commute, SemiconjBy]
  · intro G _ x y h
    exact h.mul_pow 2
  · intro G _
    let H : Subgroup G :=
      { carrier := {x | x ^ 2 = 1}
        mul_mem' := by
          intro x y (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
          show (x * y) ^ 2 = 1
          rw [mul_pow, hx, hy, one_mul]
        one_mem' := one_pow 2
        inv_mem' := by
          intro x (hx : x ^ 2 = 1)
          show x⁻¹ ^ 2 = 1
          rw [inv_pow, hx, inv_one] }
    refine ⟨⟨H, rfl⟩, fun x => sq_eq_one_iff_order_le_two x,
      fun T hT y hy => (sq_eq_one_iff_order_le_two y).1 ?_⟩
    have : Subgroup.closure T ≤ H :=
      (Subgroup.closure_le H).2 fun x hx => (sq_eq_one_iff_order_le_two x).2 (hT x hx)
    exact this hy

end Arche.Lessons.Sol.L1.B55
