import Arche.Lessons.Category.Cancellation

/-!
Here `u ≫ v` is the prose `v ∘ u`. In the filing category D is `false` and S is `true`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.Retractions

open CategoryTheory

universe u v

section
variable {C : Type u} [Category.{v} C]

/-- cat.cancel.retraction.proof, step 1 (identity). Remove both identities. -/
theorem identityMonic (A : C) : Mono (𝟙 A) := by
  constructor
  intro X g h same
  calc
    g = g ≫ 𝟙 A := (Category.comp_id g).symm
    _ = h ≫ 𝟙 A := same
    _ = h := Category.comp_id h

/-- cat.cancel.retraction.proof, step 2 (first-factor). Append p and regroup. -/
theorem firstFactor {A B D : C} (q : A ⟶ B) (p : B ⟶ D)
    (composite : Mono (q ≫ p)) : Mono q := by
  constructor
  intro X g h same
  have after : (g ≫ q) ≫ p = (h ≫ q) ≫ p := congrArg (· ≫ p) same
  have regrouped : g ≫ (q ≫ p) = h ≫ (q ≫ p) := by
    calc
      _ = (g ≫ q) ≫ p := (Category.assoc g q p).symm
      _ = (h ≫ q) ≫ p := after
      _ = h ≫ (q ≫ p) := Category.assoc h q p
  exact composite.right_cancellation g h regrouped

/-- cat.cancel.retraction.proof, step 3 (specialise). Use the left inverse equation once. -/
theorem retraction {A B : C} (s : A ⟶ B) (r : B ⟶ A)
    (left : s ≫ r = 𝟙 A) : Mono s := by
  have composite : Mono (s ≫ r) := left.symm ▸ identityMonic A
  exact firstFactor s r composite

end

open Arche.Cancellation

/-- cat.cancel.monic-splits.witness, step 1 (before). Only the wait at D ends there. -/
theorem onlyIdentityBefore (X : Bool) (g : X ⟶ false) :
    ∃ e : X = false, g = eqToHom e := by
  cases X
  · exact ⟨rfl, show g = 𝟙 false from Subsingleton.elim _ _⟩
  · exact (noReturn.false g).elim

/-- cat.cancel.monic-splits.witness, step 2 (monic). Both incoming arrows are the wait. -/
theorem fileMonic : Mono fileArrow := by
  constructor
  intro X g h _
  obtain ⟨e, hg⟩ := onlyIdentityBefore X g
  obtain ⟨d, hh⟩ := onlyIdentityBefore X h
  exact hg.trans hh.symm

/-- cat.cancel.monic-splits.witness, step 3 (no-return). A left inverse would go down. -/
theorem noRetraction : ¬ ∃ r : true ⟶ false, fileArrow ≫ r = 𝟙 false :=
  fun ⟨r, _⟩ => noReturn.false r

/-- cat.cancel.monic-splits.witness, steps 2–3. Test the universal claim at sealing. -/
theorem monicWithoutRetraction :
    Mono fileArrow ∧ (¬ ∃ r : true ⟶ false, fileArrow ≫ r = 𝟙 false) ∧
    ¬ ∀ (C : Type) [Category.{0} C] (A B : C) (f : A ⟶ B),
      Mono f → ∃ r : B ⟶ A, f ≫ r = 𝟙 A :=
  ⟨fileMonic, noRetraction, fun claim =>
    noRetraction (claim Bool false true fileArrow fileMonic)⟩

/-- cat.cancel.monic-splits.witness, closing comparison after step 3 in Set. -/
theorem emptyDomain {A B : Type u} (f : A ⟶ B) [IsEmpty A] [Nonempty B] :
    Mono f ∧ IsEmpty (B ⟶ A) ∧ (¬ ∃ r : B ⟶ A, f ≫ r = 𝟙 A) ∧ ¬ Epi f := by
  have casesOfEmpty := Arche.Cancellation.emptyCases f
  obtain ⟨notEpic, absent⟩ := casesOfEmpty.2.2 ‹Nonempty B›
  exact ⟨casesOfEmpty.1, absent, fun ⟨r, _⟩ => absent.false r, notEpic⟩

/-- cat.cancel.monic-splits.witness, closing comparison after step 3 in the filing category. -/
theorem fileEpic : Epi fileArrow := Arche.Cancellation.filing.2.1

end Arche.Lessons.Category.Retractions
