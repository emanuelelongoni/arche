import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic

/-!
# What conjugation by an element preserves

The map `c_g : x ↦ g x g⁻¹` of an arbitrary group and its effect on elements and on subsets.
-/

namespace Arche.Lessons.GroupProofs.Cosets.ConjugationOfElements

open scoped Pointwise

variable {G : Type*} [Group G]

/-- The map `c_g`, conjugation by `g`. -/
def conj (g x : G) : G := g * x * g⁻¹

/-- The conjugate `g S g⁻¹` of a subset. -/
def conjSet (g : G) (S : Set G) : Set G := conj g '' S

/-! ## Part 6, then part 1 -/

theorem conj_conj (h g x : G) : conj h (conj g x) = conj (h * g) x := by
  unfold conj
  rw [mul_inv_rev]
  simp only [mul_assoc]

theorem one_conj (x : G) : conj 1 x = x := by
  rw [conj, inv_one, one_mul, mul_one]

theorem conj_inv_conj (g x : G) : conj g⁻¹ (conj g x) = x := by
  rw [conj_conj, inv_mul_cancel, one_conj]

theorem conj_conj_inv (g x : G) : conj g (conj g⁻¹ x) = x := by
  rw [conj_conj, mul_inv_cancel, one_conj]

theorem conj_bijective (g : G) : Function.Bijective (conj g) :=
  ⟨Function.LeftInverse.injective (conj_inv_conj g),
    Function.RightInverse.surjective (conj_conj_inv g)⟩

/-! ## Part 2: the inner factors cancel -/

theorem conj_mul (g x y : G) : conj g (x * y) = conj g x * conj g y := by
  calc g * (x * y) * g⁻¹ = g * x * (g⁻¹ * g) * y * g⁻¹ := by
        rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
    _ = g * x * g⁻¹ * (g * y * g⁻¹) := by simp only [mul_assoc]

theorem conj_one (g : G) : conj g 1 = 1 := by
  rw [conj, mul_one, mul_inv_cancel]

theorem conj_inv (g x : G) : conj g x⁻¹ = (conj g x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by rw [← conj_mul, mul_inv_cancel, conj_one])).symm

/-! ## Part 3: powers -/

theorem conj_pow (g x : G) (n : ℕ) : conj g x ^ n = conj g (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, conj_one]
  | succ n ih => rw [pow_succ, ih, ← conj_mul, ← pow_succ]

theorem conj_zpow (g x : G) : ∀ k : ℤ, conj g x ^ k = conj g (x ^ k)
  | (n : ℕ) => by rw [zpow_natCast, zpow_natCast, conj_pow]
  | .negSucc n => by
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← conj_inv, conj_pow, inv_pow]

/-! ## Part 7: subsets -/

theorem conjSet_conjSet (h g : G) (S : Set G) : conjSet h (conjSet g S) = conjSet (h * g) S := by
  simp only [conjSet, Set.image_image, conj_conj]

theorem one_conjSet (S : Set G) : conjSet 1 S = S := by
  simp only [conjSet, one_conj, Set.image_id']

theorem conjSet_mul (g : G) (S T : Set G) : conjSet g (S * T) = conjSet g S * conjSet g T := by
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨conj g s, ⟨s, hs, rfl⟩, conj g t, ⟨t, ht, rfl⟩, (conj_mul g s t).symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s * t, ⟨s, hs, t, ht, rfl⟩, conj_mul g s t⟩

theorem conjSet_injective (g : G) : Function.Injective (conjSet g) := by
  intro S T h
  have h' := congrArg (conjSet g⁻¹) h
  rwa [conjSet_conjSet, conjSet_conjSet, inv_mul_cancel, one_conjSet, one_conjSet] at h'

/-- `grp.cosets.conjugation-preserves-structure.proof-inner-factors-cancel`. Part 6 is proved first
and gives the inverse map of part 1; part 2 cancels the inner factors; part 3 is an induction for
`k ≥ 0`, carried to negative `k` by the formula for inverses; part 4 compares the exponents that give
the identity; parts 5 and 7 follow from part 2 and part 6. -/
theorem conjugation_preserves_structure (g h : G) :
    -- 1
    (Function.Bijective (conj g) ∧ (∀ x, conj g⁻¹ (conj g x) = x) ∧
      ∀ x, conj g (conj g⁻¹ x) = x) ∧
    -- 2
    ((∀ x y, conj g (x * y) = conj g x * conj g y) ∧ conj g 1 = 1 ∧
      ∀ x, conj g x⁻¹ = (conj g x)⁻¹) ∧
    -- 3
    (∀ (x : G) (k : ℤ), (g * x * g⁻¹) ^ k = g * x ^ k * g⁻¹) ∧
    -- 4
    (∀ x : G, (IsOfFinOrder (g * x * g⁻¹) ↔ IsOfFinOrder x) ∧
      orderOf (g * x * g⁻¹) = orderOf x) ∧
    -- 5
    (∀ x y : G, x * y = y * x → conj g x * conj g y = conj g y * conj g x) ∧
    -- 6
    (conj h ∘ conj g = conj (h * g) ∧ conj (1 : G) = id) ∧
    -- 7
    ((∀ S T : Set G, conjSet g (S * T) = conjSet g S * conjSet g T) ∧
      (∀ S : Set G, conjSet h (conjSet g S) = conjSet (h * g) S) ∧
      ∀ S T : Set G, conjSet g S = conjSet g T ↔ S = T) ∧
    -- `c_g` is an automorphism
    ∃ φ : G ≃* G, ∀ x, φ x = conj g x := by
  have key : ∀ (x : G) (n : ℕ), conj g x ^ n = 1 ↔ x ^ n = 1 := by
    intro x n
    rw [conj_pow]
    constructor
    · intro e
      rw [← conj_inv_conj g (x ^ n), e, conj_one]
    · intro e
      rw [e, conj_one]
  refine ⟨⟨conj_bijective g, conj_inv_conj g, conj_conj_inv g⟩,
    ⟨conj_mul g, conj_one g, conj_inv g⟩, conj_zpow g, fun x => ⟨?_, ?_⟩, ?_,
    ⟨funext (conj_conj h g), funext one_conj⟩,
    ⟨conjSet_mul g, conjSet_conjSet h g, fun S T => (conjSet_injective g).eq_iff⟩,
    ⟨⟨⟨conj g, conj g⁻¹, conj_inv_conj g, conj_conj_inv g⟩, conj_mul g⟩, fun _ => rfl⟩⟩
  · rw [isOfFinOrder_iff_pow_eq_one, isOfFinOrder_iff_pow_eq_one]
    exact exists_congr fun n => and_congr_right fun _ => key x n
  · exact orderOf_eq_orderOf_iff.mpr (key x)
  · intro x y e
    rw [← conj_mul, e, conj_mul]

/-- The image of `⟨x⟩` under `c_g` is `⟨g x g⁻¹⟩`, because `x ^ k` goes to `(g x g⁻¹) ^ k`. -/
theorem conjSet_zpowers (g x : G) :
    conjSet g (Subgroup.zpowers x : Set G) = (Subgroup.zpowers (conj g x) : Set G) := by
  ext y
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, conj_zpow g x k⟩
  · rintro ⟨k, rfl⟩
    exact ⟨x ^ k, ⟨k, rfl⟩, (conj_zpow g x k).symm⟩

/-- `grp.cosets.conjugation-preserves-structure.proof-carry-the-cyclic-subgroup`. The order is the
number of elements of the cyclic subgroup, finite or infinite, and conjugation maps `⟨g⟩` one-to-one
onto `⟨x g x⁻¹⟩`. -/
theorem conjugation_preserves_order (x g : G) :
    (IsOfFinOrder (x * g * x⁻¹) ↔ IsOfFinOrder g) ∧ orderOf (x * g * x⁻¹) = orderOf g := by
  have image := conjSet_zpowers x g
  have inj : Function.Injective (conj x) := (conj_bijective x).injective
  change (IsOfFinOrder (conj x g) ↔ _) ∧ orderOf (conj x g) = _
  constructor
  · rw [← finite_zpowers, ← finite_zpowers]
    change Finite (Subgroup.zpowers (conj x g) : Set G) ↔ Finite (Subgroup.zpowers g : Set G)
    rw [← image, Set.finite_coe_iff, Set.finite_coe_iff]
    exact Set.finite_image_iff inj.injOn
  · rw [← Nat.card_zpowers, ← Nat.card_zpowers]
    change Nat.card (Subgroup.zpowers (conj x g) : Set G) = Nat.card (Subgroup.zpowers g : Set G)
    rw [← image]
    exact Nat.card_image_of_injective inj _

end Arche.Lessons.GroupProofs.Cosets.ConjugationOfElements
