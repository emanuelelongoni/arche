import Mathlib.GroupTheory.PresentedGroup

/-!
# Words, their values, and the group of a presentation

A word in `X` is a list of letters `(x, true)`, read `x`, and `(x, false)`, read `x⁻¹`. The relators
of a presentation are words, not only elements of the free group.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations2.Shared

/-- The words in `X`. -/
abbrev Word (X : Type*) := List (X × Bool)

variable {X : Type*} {G H : Type*} [Group G] [Group H]

/-- The value of a word under an assignment. -/
def val (φ : X → G) (w : Word X) : G := (w.map fun y => cond y.2 (φ y.1) (φ y.1)⁻¹).prod

lemma val_eq_lift (φ : X → G) (w : Word X) : val φ w = FreeGroup.lift φ (FreeGroup.mk w) :=
  FreeGroup.lift_mk.symm

@[simp] lemma val_nil (φ : X → G) : val φ [] = 1 := rfl

lemma val_cons (φ : X → G) (y : X × Bool) (w : Word X) :
    val φ (y :: w) = cond y.2 (φ y.1) (φ y.1)⁻¹ * val φ w := by simp [val]

lemma val_append (φ : X → G) (u v : Word X) : val φ (u ++ v) = val φ u * val φ v := by simp [val]

/-- The formal inverse has the inverse value. -/
lemma val_invRev (φ : X → G) (w : Word X) : val φ (FreeGroup.invRev w) = (val φ w)⁻¹ := by
  rw [val_eq_lift, val_eq_lift, ← FreeGroup.inv_mk, map_inv]

lemma map_val (f : G →* H) (φ : X → G) (w : Word X) : f (val φ w) = val (fun x => f (φ x)) w := by
  induction w with
  | nil => simp
  | cons y w ih => rcases y with ⟨x, b⟩; cases b <;> simp [val_cons, ih]

/-- The group `⟨X | R⟩`: the free group modulo the normal closure of the relators. -/
abbrev Pres (R : Set (Word X)) : Type _ := PresentedGroup (FreeGroup.mk '' R)

/-- The generator `x̄` of `⟨X | R⟩`. -/
def gen (R : Set (Word X)) (x : X) : Pres R := PresentedGroup.of x

/-- The value of a word in `⟨X | R⟩`. -/
def bar (R : Set (Word X)) (w : Word X) : Pres R := val (gen R) w

lemma mk_eq_bar (R : Set (Word X)) (w : Word X) :
    PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = bar R w := by
  have : PresentedGroup.mk (FreeGroup.mk '' R) = FreeGroup.lift (gen R) := by
    ext x; simp [gen, PresentedGroup.of]
  rw [bar, val_eq_lift, this]

/-- A word is a consequence of `R` when its free reduction lies in the normal closure. -/
lemma bar_eq_one {R : Set (Word X)} {w : Word X} :
    bar R w = 1 ↔ FreeGroup.mk w ∈ Subgroup.normalClosure (FreeGroup.mk '' R) := by
  rw [← mk_eq_bar]; exact PresentedGroup.mk_eq_one_iff

lemma bar_relator {R : Set (Word X)} {r : Word X} (h : r ∈ R) : bar R r = 1 :=
  bar_eq_one.2 (Subgroup.subset_normalClosure ⟨r, h, rfl⟩)

/-- Every element is the value of a word. -/
lemma bar_surjective (R : Set (Word X)) : Function.Surjective (bar R) := by
  intro g
  obtain ⟨a, rfl⟩ := PresentedGroup.mk_surjective _ g
  obtain ⟨w, rfl⟩ := Quot.exists_rep a
  exact ⟨w, (mk_eq_bar R w).symm⟩

/-- Von Dyck's theorem: the homomorphism given by images of the generators that satisfy the
relators. -/
def dyck {R : Set (Word X)} (φ : X → H) (h : ∀ r ∈ R, val φ r = 1) : Pres R →* H :=
  PresentedGroup.toGroup (f := φ) (by rintro _ ⟨r, hr, rfl⟩; rw [← val_eq_lift]; exact h r hr)

@[simp] lemma dyck_gen {R : Set (Word X)} (φ : X → H) (h : ∀ r ∈ R, val φ r = 1) (x : X) :
    dyck φ h (gen R x) = φ x := PresentedGroup.toGroup.of _

lemma dyck_bar {R : Set (Word X)} (φ : X → H) (h : ∀ r ∈ R, val φ r = 1) (w : Word X) :
    dyck φ h (bar R w) = val φ w := by simp [bar, map_val]

/-- Two homomorphisms that agree on the generators are equal. -/
lemma hom_ext {R : Set (Word X)} {f g : Pres R →* H} (h : ∀ x, f (gen R x) = g (gen R x)) :
    f = g := PresentedGroup.ext h

end Arche.Lessons.GroupProofs.FreePresentations2.Shared
