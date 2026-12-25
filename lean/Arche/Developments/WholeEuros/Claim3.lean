import Arche.Lessons.First.W3Universal.Arrows

set_option autoImplicit false

namespace Arche.Developments.WholeEuros.Claim3

open CategoryTheory Arche.Lessons.First.W3Universal.Arrows

/-!
Certificate for the claim `m3` of `dev.cat.universal.unique.whole-euros`, stated at the end of the
section "How much is unique?".

`IsUniversalArrow F A X u` is the definition of the text, `u ≫ F.map k` is `F(k) ∘ u`, and `X ≅ X` are
the isomorphisms from `X` to `X`. `Z` is the group of the integers, `int n` the integer `n` in it, and
`choose n` the map of a set with one element that picks `n`.
-/

universe w u₁ v₁ u₂ v₂

/-- The integers with the marked element `n` are universal only for `n = 1` and `n = -1`: some
homomorphism `h` from the integers to themselves sends `n` to `1`, and `h(n) = n h(1)`. -/
theorem marks (n : ℤ) :
    IsUniversalArrow (forget GrpCat.{w}) PUnit.{w + 1} Z (choose n) ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro hn
    obtain ⟨h, hh, -⟩ := hn Z (choose 1)
    have e : (int 1 : Z.{w}) = h (int n) :=
      congrArg (fun f : (PUnit.{w + 1} : Type w) ⟶ _ => f PUnit.unit) hh
    have power : (int n : Z.{w}) = int 1 ^ n := by
      apply ULift.ext
      apply Multiplicative.toAdd.injective
      simp [int]
    rw [power] at e
    have e : (int 1 : Z.{w}) = h (int 1) ^ n := e.trans (map_zpow h.hom _ _)
    have e : (1 : ℤ) = n * Multiplicative.toAdd (h (int 1)).down := by
      have := congrArg (fun z : Z.{w} => Multiplicative.toAdd z.down) e
      simpa [int] using this
    exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ e.symm)
  · rintro (rfl | rfl)
    · exact one_universal
    · exact transport one_universal turn

/-- The claim `m3`. -/
theorem certificate :
    (∀ {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C] (F : D ⥤ C) (A : C) (X : D)
      (u : A ⟶ F.obj X), IsUniversalArrow F A X u →
      Set.BijOn (fun k : X ≅ X => u ≫ F.map k.hom) Set.univ
        {v : A ⟶ F.obj X | IsUniversalArrow F A X v}) ∧
    -- the integers and a marked element: the marked element is `1` or `-1`
    (∀ n : ℤ, IsUniversalArrow (forget GrpCat.{w}) PUnit.{w + 1} Z (choose n) ↔ n = 1 ∨ n = -1) ∧
    {v | IsUniversalArrow (forget GrpCat.{w}) PUnit.{w + 1} Z v} = {choose 1, choose (-1)} ∧
    choose.{w} 1 ≠ choose (-1) := by
  refine ⟨fun F A X u hu => (unique F A X u hu).2.2.2 X, marks, ?_, false_rigid.2.2.2.2.2.2.1.symm⟩
  ext v
  have hv : v = choose (Multiplicative.toAdd (v PUnit.unit).down) := rfl
  constructor
  · intro h
    rw [hv] at h ⊢
    exact ((marks _).1 h).imp (congrArg choose) (congrArg choose)
  · rintro (rfl | rfl)
    · exact (marks 1).2 (.inl rfl)
    · exact (marks (-1)).2 (.inr rfl)

end Arche.Developments.WholeEuros.Claim3
