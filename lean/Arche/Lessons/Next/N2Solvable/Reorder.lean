import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic

/-!
# Products in another order

The theorem grp.layers.reorder: a product in another order stays in the same coset of the derived
subgroup. The examples are `S₃`, permutations of `0, 1, 2`, and `Q₈ = QuaternionGroup 2`, where
`-1` is `a 2`, `i` is `a 1`, `j` is `xa 0` and `k` is `i j = xa 3`.
-/

namespace Arche.Lessons.Next.N2Solvable.Reorder
open Equiv
open scoped commutatorElement Pointwise

universe u

section
variable {G : Type u} [Group G]

/-- Step 1. The images of the two products in the commutative group `G/G'` are equal. -/
lemma same_image {n : ℕ} (g : Fin n → G) (σ : Perm (Fin n)) :
    Group.Abelianization.of (List.ofFn fun i => g (σ i)).prod =
      Group.Abelianization.of (List.ofFn g).prod := by
  rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp σ fun i => Group.Abelianization.of (g i)

/-- Step 1. The two products lie in the same coset of `G'`. -/
theorem same_coset {n : ℕ} (g : Fin n → G) (σ : Perm (Fin n)) :
    (List.ofFn fun i => g (σ i)).prod ∈ (List.ofFn g).prod • (commutator G : Set G) := by
  rw [mem_leftCoset_iff, SetLike.mem_coe]
  exact QuotientGroup.eq.1 (same_image g σ).symm

/-- Two lists of all elements, each once: the products differ by an element of `G'`. -/
lemma all_elements {n : ℕ} (f₀ f : Fin n ≃ G) :
    ∃ d ∈ commutator G, (List.ofFn f).prod = (List.ofFn f₀).prod * d := by
  have h := same_coset f₀ (f.trans f₀.symm)
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h
  obtain ⟨d, hd, e⟩ := h
  exact ⟨d, hd, e.symm⟩
end

/-- The derived subgroup contains every commutator `x y x⁻¹ y⁻¹`. -/
lemma mem_derived {G : Type u} [Group G] (x y : G) : x * y * x⁻¹ * y⁻¹ ∈ commutator G :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

/-- Step 2. The derived subgroup of `S₃` is `A₃`. -/
lemma derived_s3 : commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) := by
  apply le_antisymm
  · refine Subgroup.commutator_le.2 fun x _ y _ => ?_
    rw [Perm.mem_alternatingGroup, commutatorElement_def]
    simp [mul_comm, mul_left_comm]
  · intro x hx
    have all : ∀ x : Perm (Fin 3), Perm.sign x = 1 → ∃ a b, a * b * a⁻¹ * b⁻¹ = x := by decide
    obtain ⟨a, b, rfl⟩ := all x (Perm.mem_alternatingGroup.1 hx)
    exact mem_derived a b

/-- The six elements of `S₃` in one order: the identity, two cycles, three transpositions. -/
noncomputable def orderS3 : Fin 6 ≃ Perm (Fin 3) :=
  Equiv.ofBijective ![1, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1, swap 0 1, swap 0 2, swap 1 2]
    (by decide)

/-- Step 2. The product has the sign `(-1)³ = -1`. -/
lemma sign_s3 : Perm.sign (List.ofFn orderS3).prod = (-1) ^ 3 := by
  rw [show (orderS3 : Fin 6 → Perm (Fin 3)) = ![1, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1,
    swap 0 1, swap 0 2, swap 1 2] from rfl]
  decide

/-- Step 2. The coset of odd permutations in `S₃` consists of transpositions. -/
theorem product_s3 (f : Fin 6 ≃ Perm (Fin 3)) : (List.ofFn f).prod.IsSwap := by
  obtain ⟨d, hd, e⟩ := all_elements orderS3 f
  rw [derived_s3, Perm.mem_alternatingGroup] at hd
  have s : Perm.sign (List.ofFn f).prod = -1 := by rw [e, map_mul, sign_s3, hd]; rfl
  have odd : ∀ x : Perm (Fin 3), Perm.sign x = -1 → ∃ a b, a ≠ b ∧ x = swap a b := by decide
  exact odd _ s

/-- The quaternion group. -/
abbrev Q8 := QuaternionGroup 2

open QuaternionGroup in
/-- Step 2. The derived subgroup of `Q₈` is `{1, -1}`. -/
lemma derived_q8 (x : Q8) : x ∈ commutator Q8 ↔ x = 1 ∨ x = a 2 := by
  constructor
  · intro hx
    let N : Subgroup Q8 :=
      { carrier := {x | x = 1 ∨ x = a 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro _ _ (rfl | rfl) (rfl | rfl)
          exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (by decide)]
        inv_mem' := by
          rintro _ (rfl | rfl)
          exacts [Or.inl (by decide), Or.inr (by decide)] }
    have all : ∀ x y : Q8, x * y * x⁻¹ * y⁻¹ = 1 ∨ x * y * x⁻¹ * y⁻¹ = a 2 := by decide
    have le : commutator Q8 ≤ N := Subgroup.commutator_le.2 fun x _ y _ => all x y
    exact le hx
  · rintro (rfl | rfl)
    · exact one_mem _
    · have := mem_derived (a 1 : Q8) (xa 0)
      rwa [show (a 1 : Q8) * xa 0 * (a 1)⁻¹ * (xa 0)⁻¹ = a 2 by decide] at this

open QuaternionGroup in
/-- The order `1, -1, i, -i, j, -j, k, -k` of the elements of `Q₈`. -/
noncomputable def orderQ8 : Fin 8 ≃ Q8 :=
  Equiv.ofBijective ![1, a 2, a 1, a 2 * a 1, xa 0, a 2 * xa 0, a 1 * xa 0, a 2 * (a 1 * xa 0)]
    (by decide)

open QuaternionGroup in
/-- Step 2. The product in this order is `-1`. -/
lemma product_order : (List.ofFn orderQ8).prod = a 2 := by
  rw [show (orderQ8 : Fin 8 → Q8) = ![1, a 2, a 1, a 2 * a 1, xa 0, a 2 * xa 0, a 1 * xa 0,
    a 2 * (a 1 * xa 0)] from rfl]
  decide

open QuaternionGroup in
/-- Step 2. Every product of the eight elements is `1` or `-1`. -/
theorem product_q8 (f : Fin 8 ≃ Q8) : (List.ofFn f).prod = 1 ∨ (List.ofFn f).prod = a 2 := by
  obtain ⟨d, hd, e⟩ := all_elements orderQ8 f
  rw [e, product_order]
  rcases (derived_q8 d).1 hd with rfl | rfl
  · exact Or.inr (by decide)
  · exact Or.inl (by decide)

/-- Atom: `grp.layers.reorder.proof`. A product in another order lies in the same coset of the
derived subgroup; all six elements of `S₃`, each once, always give a transposition, and the eight
elements of `Q₈` always give `1` or `-1`, the only element of order two. -/
theorem reorder :
    (∀ (G : Type u) [Group G] (n : ℕ) (g : Fin n → G) (σ : Perm (Fin n)),
      (List.ofFn fun i => g (σ i)).prod ∈ (List.ofFn g).prod • (commutator G : Set G)) ∧
    (∀ f : Fin 6 ≃ Perm (Fin 3), (List.ofFn f).prod.IsSwap) ∧
    (∀ x : Q8, x = QuaternionGroup.a 2 ↔ x ^ 2 = 1 ∧ x ≠ 1) ∧
    (∀ f : Fin 8 ≃ Q8, (List.ofFn f).prod = 1 ∨ (List.ofFn f).prod = QuaternionGroup.a 2) :=
  ⟨fun _ _ _ g σ => same_coset g σ, product_s3, by decide, product_q8⟩

end Arche.Lessons.Next.N2Solvable.Reorder
