import Arche.Lessons.Next.N6Glue.Loop
import Mathlib.CategoryTheory.Comma.Arrow

/-!
A coequaliser of categories need not be surjective on arrows: cat.glue.false-onto.witness. The
notation is that of `Loop`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.FalseOnto

open CategoryTheory Loop

universe u v

/-- The claim: every arrow of the target of a coequaliser in the category of small categories is the
value of the coequaliser at some arrow. `Arrow` is the type of all arrows of a category. -/
def Claim : Prop :=
  ∀ (X Y Q : Type) [SmallCategory X] [SmallCategory Y] [SmallCategory Q] (F G : X ⥤ Y) (q : Y ⥤ Q),
    IsCoequaliser.{0, 0} F G q → ∀ g : Arrow Q, ∃ f : Arrow Y, q.mapArrow.obj f = g

/-- Step 1. The three arrows of `𝟐` have the values `0`, `0` and `1`. -/
theorem threeValues :
    val toNat (𝟙 0) = .ofAdd 0 ∧ val toNat (𝟙 1) = .ofAdd 0 ∧ val toNat a = .ofAdd 1 :=
  ⟨val_id _ _, val_id _ _, rfl⟩

/-- Step 1. So the values are `0` and `1`. -/
theorem valueSet : {n : ℕ | ∃ (i j : Fin 2) (f : i ⟶ j), val toNat f = .ofAdd n} = {0, 1} := by
  ext n
  constructor
  · rintro ⟨i, j, f, hf⟩
    revert hf
    refine arrowsOfTwo (P := fun _ _ f => val toNat f = .ofAdd n → n ∈ ({0, 1} : Set ℕ))
      (fun i h => ?_) (fun h => ?_) i j f
    · rw [val_id] at h
      exact Or.inl (Multiplicative.ofAdd.injective h).symm
    · exact Or.inr (Multiplicative.ofAdd.injective h).symm
  · rintro (rfl | rfl)
    · exact ⟨0, 0, 𝟙 0, val_id _ _⟩
    · exact ⟨0, 1, a, rfl⟩

/-- Step 1. The arrow `2` is not a value. -/
theorem twoIsNoValue {i j : Fin 2} (f : i ⟶ j) : val toNat f ≠ .ofAdd 2 := fun h => by
  have : (2 : ℕ) ∈ ({0, 1} : Set ℕ) := valueSet ▸ ⟨i, j, f, h⟩
  simp at this

/-- Step 2. The values of a homomorphism of monoids are closed under the operation and contain `1`. -/
theorem closedMonoid {M : Type u} {N : Type v} [Monoid M] [Monoid N] (φ : M →* N) :
    1 ∈ Set.range φ ∧ ∀ x ∈ Set.range φ, ∀ y ∈ Set.range φ, x * y ∈ Set.range φ := by
  refine ⟨⟨1, φ.map_one⟩, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨x * y, φ.map_mul x y⟩

/-- Step 2. For groups they also contain the inverses. -/
theorem closedGroup {G : Type u} {H : Type v} [Group G] [Group H] (φ : G →* H) :
    ∀ x ∈ Set.range φ, x⁻¹ ∈ Set.range φ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x⁻¹, φ.map_inv x⟩

/-- cat.glue.false-onto.witness. The claim is false: the functor from `𝟐` to `(ℕ, +)` is a coequaliser
and has only the values `0` and `1`. The values of a homomorphism of monoids or groups are closed under
the operation. The set `{0, 1}` is not: `a` ends at `1` and begins at `0`, so that it cannot be composed
with itself, and in the quotient `1 + 1 = 2` is not a value. -/
theorem falseOnto :
    (IsCoequaliser.{0, 0} (point (0 : Fin 2)) (point 1) toNat ∧
      (val toNat (𝟙 0) = .ofAdd 0 ∧ val toNat (𝟙 1) = .ofAdd 0 ∧ val toNat a = .ofAdd 1) ∧
      {n : ℕ | ∃ (i j : Fin 2) (f : i ⟶ j), val toNat f = .ofAdd n} = {0, 1} ∧
      ∀ (i j : Fin 2) (f : i ⟶ j), val toNat f ≠ .ofAdd 2) ∧
    ¬ Claim ∧
    ((∀ (M : Type u) (N : Type v) [Monoid M] [Monoid N] (φ : M →* N), 1 ∈ Set.range φ ∧
        ∀ x ∈ Set.range φ, ∀ y ∈ Set.range φ, x * y ∈ Set.range φ) ∧
      (∀ (G : Type u) (H : Type v) [Group G] [Group H] (φ : G →* H),
        ∀ x ∈ Set.range φ, x⁻¹ ∈ Set.range φ) ∧
      (¬ ∀ x ∈ ({0, 1} : Set ℕ), ∀ y ∈ ({0, 1} : Set ℕ), x + y ∈ ({0, 1} : Set ℕ)) ∧
      IsEmpty ((1 : Fin 2) ⟶ 0) ∧
      ((show SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star _ from toNat.map a) ≫
        (show SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star _ from toNat.map a)) =
          Multiplicative.ofAdd 2) := by
  refine ⟨⟨partA, threeValues, valueSet, fun _ _ f => twoIsNoValue f⟩, fun claim => ?_,
    fun _ _ _ _ φ => closedMonoid φ, fun _ _ _ _ φ => closedGroup φ, fun h => ?_,
    ⟨fun f => absurd (leOfHom f) (by decide)⟩, rfl⟩
  · obtain ⟨f, hf⟩ := claim _ _ _ _ _ _ partA
      (Arrow.mk (X := SingleObj.star (Multiplicative ℕ)) (Y := SingleObj.star _)
        (Multiplicative.ofAdd 2))
    have key : ∀ g g' : Arrow (SingleObj (Multiplicative ℕ)), g = g' →
        (g.hom : Multiplicative ℕ) = (g'.hom : Multiplicative ℕ) := by
      rintro g _ rfl; rfl
    exact twoIsNoValue f.hom (key _ _ hf)
  · simpa using h 1 (by simp) 1 (by simp)

end Arche.Lessons.Next.N6Glue.FalseOnto
