import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Tactic

/-!
# A primitive group with a product of two disjoint transpositions
(`grp.permutation-groups.false-double-transposition`)
-/
namespace Arche.Lessons.PermutationGroups.FalseDoubleTransposition
open MulAction Equiv

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The permutation `x ↦ x + b` for `true`, and `x ↦ -x + b` for `false`. -/
def f (p : Bool × ZMod 5) : Perm (ZMod 5) where
  toFun x := if p.1 then x + p.2 else -x + p.2
  invFun x := if p.1 then x - p.2 else -(x - p.2)
  left_inv x := by cases p.1 <;> simp
  right_inv x := by cases p.1 <;> simp

/-- The group of the permutations `x ↦ ± x + b` of `ℤ/5`. -/
def G : Subgroup (Perm (ZMod 5)) where
  carrier := Set.range f
  one_mem' := ⟨(true, 0), by ext x; simp [f]⟩
  mul_mem' := by
    rintro _ _ ⟨⟨s, b⟩, rfl⟩ ⟨⟨t, c⟩, rfl⟩
    refine ⟨(s == t, if s then c + b else -c + b), Equiv.ext fun x => ?_⟩
    cases s <;> cases t <;> simp [f] <;> ring
  inv_mem' := by
    rintro _ ⟨⟨s, b⟩, rfl⟩
    refine ⟨(s, if s then -b else b), Equiv.ext fun x => ?_⟩
    cases s <;> simp [f, Equiv.Perm.inv_def] <;> ring

/-- `|G| = 10`. -/
lemma card_G : Nat.card G = 10 := by
  have inj : Function.Injective f := by
    rintro ⟨s, b⟩ ⟨t, c⟩ e
    have h0 := congrArg (fun σ : Perm (ZMod 5) => σ 0) e
    have h1 := congrArg (fun σ : Perm (ZMod 5) => σ 1) e
    revert s t b c
    decide
  have h : Nat.card (Set.range f) = 10 := by
    rw [Nat.card_congr (Equiv.ofInjective f inj).symm, Nat.card_prod, Nat.card_zmod]
    simp
  exact h

instance transitive : IsPretransitive G (ZMod 5) :=
  ⟨fun x y => ⟨⟨f (true, y - x), _, rfl⟩, add_sub_cancel x y⟩⟩

/-- The size of a block divides `5`, so there are only the trivial blocks. -/
instance primitive : IsPreprimitive G (ZMod 5) where
  isTrivialBlock_of_isBlock {B} hB := by
    rcases B.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl Set.subsingleton_empty
    have hd := hB.ncard_dvd_card hne
    rw [Nat.card_zmod] at hd
    rcases (Nat.dvd_prime Nat.prime_five).mp hd with h | h
    · exact Or.inl (Set.ncard_le_one_iff_subsingleton.mp h.le)
    · refine Or.inr (Set.eq_of_subset_of_ncard_le (Set.subset_univ B) ?_)
      rw [Set.ncard_univ, Nat.card_zmod, h]

/-- The element `x ↦ -x` is `(1 4)(2 3)`. -/
lemma double : swap 1 4 * swap 2 3 ∈ G := by
  refine ⟨(false, 0), ?_⟩
  decide

lemma card_alt : Nat.card (alternatingGroup (ZMod 5)) = 60 := by
  have h := two_mul_nat_card_alternatingGroup (α := ZMod 5)
  rw [Nat.card_perm, Nat.card_zmod, show Nat.factorial 5 = 120 from rfl] at h
  omega

lemma not_le : ¬ alternatingGroup (ZMod 5) ≤ G := fun h => by
  have := Subgroup.card_le_of_le h
  rw [card_alt, card_G] at this
  omega

/-- `grp.permutation-groups.false-double-transposition.witness`. The group of the ten permutations
`x ↦ ± x + b` of `ℤ/5` is primitive and contains `(1 4)(2 3)`, but not the alternating group. So the
claim is false. -/
theorem witness :
    (Nat.card G = 10 ∧ IsPreprimitive G (ZMod 5) ∧ f (false, 0) = swap 1 4 * swap 2 3 ∧
      swap 1 4 * swap 2 3 ∈ G ∧ ¬ alternatingGroup (ZMod 5) ≤ G) ∧
    ¬ ∀ (X : Type) [Fintype X] [DecidableEq X] [Nontrivial X] (G : Subgroup (Perm X))
      [IsPreprimitive G X] (a b c d : X), a ≠ b → c ≠ d → (swap a b).Disjoint (swap c d) →
      swap a b * swap c d ∈ G → alternatingGroup X ≤ G := by
  refine ⟨⟨card_G, primitive, by decide, double, not_le⟩, fun claim => ?_⟩
  exact not_le (claim (ZMod 5) G 1 4 2 3 (by decide) (by decide)
    (by unfold Perm.Disjoint; decide) double)
end Arche.Lessons.PermutationGroups.FalseDoubleTransposition
