import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! One two-sided coset in prime index, and one subgroup of order two seen in `S₃` and `S₄`.
`a • (H : Set G)` is the left coset `aH` and `MulOpposite.op b • (H : Set G)` the right coset `Hb`. -/

set_option autoImplicit false

namespace Arche.Lessons.Cosets.PrimeIndexTwoSided

open Subgroup
open scoped Pointwise

universe u

/-- grp.cosets.prime-index-one-two-sided-coset.proof-enlarge-to-the-normaliser -/
theorem normal_of_two_sided_coset {G : Type u} [Group G] (H : Subgroup G)
    (hp : H.index.Prime) (a b : G)
    (other : a • (H : Set G) ≠ (H : Set G))
    (two_sided : a • (H : Set G) = MulOpposite.op b • (H : Set G)) : H.Normal := by
  -- normalises: a lies in Hb, so Hb = Ha, and aHa⁻¹ = H.
  have normalises : a ∈ normalizer (H : Set G) := by
    have a_mem : a ∈ MulOpposite.op b • (H : Set G) := by
      rw [← two_sided]
      exact ⟨1, H.one_mem, mul_one a⟩
    obtain ⟨h, hh, hab⟩ := a_mem
    have hab : h * b = a := hab
    have same_right : MulOpposite.op a • (H : Set G) = MulOpposite.op b • (H : Set G) := by
      have absorb : MulOpposite.op h • (H : Set G) = H := op_smul_coe_set hh
      rw [← hab, MulOpposite.op_mul, mul_smul, absorb]
    have commute : a • (H : Set G) = MulOpposite.op a • (H : Set G) :=
      two_sided.trans same_right.symm
    have conjugate : MulOpposite.op a⁻¹ • a • (H : Set G) = H := by
      rw [commute, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
    intro x
    constructor
    · intro hx
      have : a * x * a⁻¹ ∈ MulOpposite.op a⁻¹ • a • (H : Set G) := ⟨a * x, ⟨x, hx, rfl⟩, rfl⟩
      rwa [conjugate] at this
    · intro hx
      rw [← conjugate] at hx
      obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hx
      have e : a * y * a⁻¹ = a * x * a⁻¹ := e
      rwa [← mul_left_cancel (mul_right_cancel e)]
  -- outside: if a were in H, then aH = H.
  have outside : a ∉ H := fun ha => other (smul_coe_set ha)
  -- everything: H is proper in its normaliser, and prime index leaves no room in between.
  have everything : normalizer (H : Set G) = ⊤ := by
    have contains : H ≤ normalizer (H : Set G) := le_normalizer
    have proper : H < normalizer (H : Set G) :=
      lt_of_le_of_ne contains fun e => outside (e.symm ▸ normalises)
    -- the quoted fact: a subgroup of prime index is maximal
    have maximal (M : Subgroup G) (hM : H < M) : M = ⊤ := by
      rcases (Nat.dvd_prime hp).mp ⟨H.relIndex M, by
        rw [mul_comm, relIndex_mul_index hM.le]⟩ with one | full
      · exact index_eq_one.mp one
      · have tower := relIndex_mul_index hM.le
        rw [full] at tower
        have : H.relIndex M = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (by rw [tower, one_mul])
        exact absurd (relIndex_eq_one.mp this) (not_le_of_gt hM)
    exact maximal _ proper
  -- normal: every g normalises H.
  refine ⟨fun x hx g => ?_⟩
  have hg : g ∈ normalizer (H : Set G) := everything ▸ mem_top g
  exact (hg x).mp hx

/-- x.grp.cosets.prime-index-one-two-sided-coset.solution -/
theorem problem {G : Type u} [Group G] [Finite G] (H : Subgroup G) (hp : H.index.Prime)
    (given : ∃ a b : G, a • (H : Set G) ≠ (H : Set G) ∧
      a • (H : Set G) = MulOpposite.op b • (H : Set G)) : H.Normal := by
  obtain ⟨a, b, other, two_sided⟩ := given
  exact normal_of_two_sided_coset H hp a b other two_sided

section Transposition

variable {α : Type u} [DecidableEq α]

/-- The subgroup `{e, (x y)}`. -/
def pair (x y : α) : Subgroup (Equiv.Perm α) where
  carrier := {1, Equiv.swap x y}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro _ (rfl | rfl) <;> simp

theorem mem_pair {x y : α} {g : Equiv.Perm α} : g ∈ pair x y ↔ g = 1 ∨ g = Equiv.swap x y :=
  Iff.rfl

/-- Conjugation relabels `(x y)`, so `g` normalises `{e, (x y)}` exactly when it maps `{x, y}` to
itself. -/
theorem normalises_iff {x y : α} (hxy : x ≠ y) (g : Equiv.Perm α) :
    g ∈ normalizer (pair x y : Set (Equiv.Perm α)) ↔ g '' {x, y} = {x, y} := by
  have relabel : g * Equiv.swap x y * g⁻¹ = Equiv.swap (g x) (g y) :=
    (Equiv.swap_apply_apply g x y).symm
  have nontrivial : Equiv.swap (g x) (g y) ≠ 1 := fun e =>
    hxy (g.injective (Equiv.swap_eq_one_iff.mp e))
  have image : g '' {x, y} = {g x, g y} := Set.image_pair g x y
  rw [image]
  constructor
  · intro hg
    have moved := (hg (Equiv.swap x y)).mp (Or.inr rfl)
    rw [relabel] at moved
    have same : Equiv.swap (g x) (g y) = Equiv.swap x y := moved.resolve_left nontrivial
    have value : Equiv.swap x y (g x) = g y := by rw [← same, Equiv.swap_apply_left]
    by_cases h1 : g x = x
    · rw [h1, Equiv.swap_apply_left] at value
      rw [h1, ← value]
    · by_cases h2 : g x = y
      · rw [h2, Equiv.swap_apply_right] at value
        rw [h2, ← value, Set.pair_comm]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at value
        exact absurd (g.injective value) hxy
  · intro sets
    have same : Equiv.swap (g x) (g y) = Equiv.swap x y := by
      rcases Set.pair_eq_pair_iff.mp sets with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Equiv.swap_comm]
    intro k
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (by simp)
      · exact Or.inr (relabel.trans same)
    · rintro (e | e)
      · exact Or.inl (by simpa using e)
      · refine Or.inr (mul_left_cancel (mul_right_cancel (e.trans ?_)))
        exact (relabel.trans same).symm

end Transposition

/-- grp.cosets.eg-transposition-self-normalising-or-not, in `S₃`. The points 1, 2, 3 are 0, 1, 2. -/
theorem self_normalising_in_S3 :
    normalizer (pair (0 : Fin 3) 1 : Set (Equiv.Perm (Fin 3))) = pair 0 1 := by
  ext g
  rw [normalises_iff (by decide), mem_pair, Set.image_pair, Set.pair_eq_pair_iff]
  constructor
  · intro maps
    have third : g 2 = 2 := by
      have h0 : g 2 ≠ g 0 := g.injective.ne (by decide)
      have h1 : g 2 ≠ g 1 := g.injective.ne (by decide)
      rcases maps with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at h0 <;> rw [b] at h1 <;> omega
    rcases maps with ⟨a, b⟩ | ⟨a, b⟩
    · left; ext i; fin_cases i <;> simp [a, b, third]
    · right; ext i; fin_cases i <;> simp [a, b, third, Equiv.swap_apply_of_ne_of_ne]
  · rintro (rfl | rfl) <;> decide

/-- grp.cosets.eg-transposition-self-normalising-or-not, in `S₄`: the normaliser is the stated set
of four elements, `(3 4)` lies in it and not in the subgroup, and the subgroup is not normal. -/
theorem not_self_normalising_in_S4 :
    let H := pair (0 : Fin 4) 1
    (normalizer (H : Set (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) =
        {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} ∧
      Nat.card (normalizer (H : Set (Equiv.Perm (Fin 4)))) = 4 ∧
      Equiv.swap 2 3 * Equiv.swap 0 1 = Equiv.swap 0 1 * Equiv.swap (2 : Fin 4) 3 ∧
      Equiv.swap 2 3 ∈ normalizer (H : Set (Equiv.Perm (Fin 4))) ∧ Equiv.swap 2 3 ∉ H ∧
      normalizer (H : Set (Equiv.Perm (Fin 4))) ≠ H ∧
      Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = Equiv.swap (1 : Fin 4) 2 ∧
      ¬ H.Normal := by
  intro H
  have list : (normalizer (H : Set (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) =
      {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} := by
    ext g
    rw [SetLike.mem_coe, normalises_iff (by decide), Set.image_pair, Set.pair_eq_pair_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert g
    decide
  have extra : Equiv.swap 2 3 ∈ normalizer (H : Set (Equiv.Perm (Fin 4))) := by
    rw [← SetLike.mem_coe, list]
    simp
  have outside : Equiv.swap (2 : Fin 4) 3 ∉ H := by
    rw [mem_pair]; decide
  have moved : Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = Equiv.swap (1 : Fin 4) 2 := by
    decide
  refine ⟨list, ?_, by decide, extra, outside, fun e => outside (e ▸ extra), moved, fun n => ?_⟩
  · have finset : (normalizer (H : Set (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) =
        (({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} :
          Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) := by
      rw [list]; simp
    change Nat.card ((normalizer (H : Set (Equiv.Perm (Fin 4))) :
      Set (Equiv.Perm (Fin 4))) : Type) = 4
    rw [finset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  · have bad := n.conj_mem (Equiv.swap 0 1) (Or.inr rfl) (Equiv.swap 0 2)
    rw [moved, mem_pair] at bad
    revert bad
    decide

/-- The closing remark of grp.cosets.prime-index-one-two-sided-coset.proof-enlarge-to-the-normaliser:
in `S₄` the subgroup `{e, (1 2)}` has index 12, `(3 4)` gives a second two-sided coset, and the
subgroup is not normal. -/
theorem prime_index_needed :
    let H := pair (0 : Fin 4) 1
    let a : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    H.index = 12 ∧ a • (H : Set (Equiv.Perm (Fin 4))) = MulOpposite.op a • (H : Set _) ∧
      a • (H : Set (Equiv.Perm (Fin 4))) ≠ H ∧ ¬ H.Normal := by
  intro H a
  obtain ⟨-, -, commute, -, outside, -, -, not_normal⟩ := not_self_normalising_in_S4
  refine ⟨?_, ?_, ?_, not_normal⟩
  · have two : Nat.card H = 2 := by
      change Nat.card (({1, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 4))) : Type) = 2
      exact Set.ncard_pair (by decide)
    have all : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have lagrange := H.card_mul_index
    rw [two, all] at lagrange
    omega
  · change (fun x => a * x) '' ({1, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 4))) =
      (fun x => x * a) '' ({1, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 4)))
    rw [Set.image_pair, Set.image_pair, one_mul, mul_one, show a * Equiv.swap 0 1 = _ from commute]
  · intro e
    apply outside
    have : a ∈ a • (H : Set (Equiv.Perm (Fin 4))) := ⟨1, H.one_mem, mul_one a⟩
    rwa [e] at this

end Arche.Lessons.Cosets.PrimeIndexTwoSided
