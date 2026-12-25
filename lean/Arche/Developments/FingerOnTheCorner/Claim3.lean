import Arche.Developments.FingerOnTheCorner.Claim1
import Arche.Lessons.First.W1Types.Groupoids

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.logic.objects.identity.finger-on-the-corner`, stated in the
section "And the number 3?". The first part is about the type `a ≐ b` of `Claim1`, whose elements are
used only through the recursor `J`. The second part is the same theorem in the reading by groupoids.
-/

namespace Arche.Developments.FingerOnTheCorner.Claim3
open Arche.Lessons.First.W1Types Paths Claim1

universe u v

noncomputable section
variable {A : Type u}

/-- The official proof `k(x, y)`, made from what the deciding function has returned for `x` and `y`. If
this is a proof of `x = y`, take it; the other side is excluded by `q`. -/
def official {x y : A} (s : (x ≐ y) ⊕ ((x ≐ y) → Empty)) (q : x ≐ y) : x ≐ y :=
  Sum.elim (fun p => p) (fun n => (n q).elim) s

/-- The official proof does not depend on `q`. -/
def official_const {x y : A} (s : (x ≐ y) ⊕ ((x ≐ y) → Empty)) (q q' : x ≐ y) :
    official s q ≐ official s q' :=
  Sum.rec (motive := fun s => official s q ≐ official s q') (fun p => refl p)
    (fun n => (n q).elim) s

/-- An element of `q = k(x, x)⁻¹ · k(x, y)`, by the rule J with this type for `C(x, y, q)` -/
def isOfficial (dec : ∀ x y : A, (x ≐ y) ⊕ ((x ≐ y) → Empty)) {a a' : A} (q : a ≐ a') :
    q ≐ comp (inv (official (dec a a) (refl a))) (official (dec a a') q) :=
  J (C := fun x y q => q ≐ comp (inv (official (dec x x) (refl x))) (official (dec x y) q))
    (fun x => inv (invComp (official (dec x x) (refl x)))) q

/-- Hedberg's theorem -/
def hedberg (dec : ∀ x y : A, (x ≐ y) ⊕ ((x ≐ y) → Empty)) {a a' : A} (p q : a ≐ a') : p ≐ q :=
  comp (isOfficial dec p)
    (comp (ap (fun k => comp (inv (official (dec a a) (refl a))) k)
      (official_const (dec a a') p q)) (inv (isOfficial dec q)))

/-- For natural numbers there is a function that decides. -/
def decNat (x y : ℕ) : (x ≐ y) ⊕ ((x ≐ y) → Empty) :=
  if h : x = y then .inl (h ▸ refl x)
  else .inr fun q => (h (J (C := fun x y _ => PLift (x = y)) (fun _ => ⟨rfl⟩) q).down).elim

/-- The first part of the claim, by the argument of the page -/
theorem equations :
    (∀ (A : Type u) (dec : ∀ x y : A, (x ≐ y) ⊕ ((x ≐ y) → Empty)),
      -- the official proof `k`: it is what `dec` returns, does not depend on `q`, and
      -- `q = k(x, x)⁻¹ · k(x, y)`
      (∃ k : ∀ x y : A, x ≐ y → x ≐ y,
        (∀ x y q p, dec x y = .inl p → k x y q = p) ∧
        Nonempty (∀ x y q q', k x y q ≐ k x y q') ∧
        Nonempty (∀ x y (q : x ≐ y), q ≐ comp (inv (k x x (refl x))) (k x y q))) ∧
      -- any two elements of `a = a'` are equal
      Nonempty (∀ (a a' : A) (p q : a ≐ a'), p ≐ q)) ∧
    -- natural numbers can be decided, so `3 = 3` in exactly one way
    Nonempty (∀ x y : ℕ, (x ≐ y) ⊕ ((x ≐ y) → Empty)) ∧
    Nonempty (∀ (m n : ℕ) (p q : m ≐ n), p ≐ q) ∧ Nonempty (∀ p : 3 ≐ 3, p ≐ refl 3) :=
  ⟨fun _ dec => ⟨⟨fun x y q => official (dec x y) q,
      fun _ _ q _ h => congrArg (fun s => official s q) h,
      ⟨fun x y q q' => official_const (dec x y) q q'⟩, ⟨fun _ _ q => isOfficial dec q⟩⟩,
      ⟨fun _ _ p q => hedberg dec p q⟩⟩,
    ⟨decNat⟩, ⟨fun _ _ p q => hedberg decNat p q⟩, ⟨fun p => hedberg decNat p (refl 3)⟩⟩

end

open CategoryTheory Groupoids

/-- The second part, for `k` alone -/
theorem arrows {A : Type u} [Groupoid.{v} A] (k : ∀ x y : A, Nonempty (x ⟶ y) → (x ⟶ y))
    (hk : ∀ ⦃x y x' y' : A⦄ (h : Nonempty (x ⟶ y)) (h' : Nonempty (x' ⟶ y')) (u : x ⟶ x')
      (v : y ⟶ y'), k x y h ≫ v = u ≫ k x' y' h') (x y : A) (q : x ⟶ y) :
    q = Groupoid.inv (k x x ⟨𝟙 x⟩) ≫ k x y ⟨q⟩ := by
  have h := hk ⟨𝟙 x⟩ ⟨q⟩ (𝟙 x) q
  rw [Category.id_comp] at h
  rw [← h, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]

/-- An element of the family `(x, y) ↦ Hom(x, y) + ¬ Hom(x, y)` over the pairs of objects: a function
that decides, and that all arrows respect. The arrow `(u, v)` carries `q` to `v ∘ q ∘ u⁻¹`. (On the
other side of the sum there is at most one element, so nothing has to be asked there.) -/
def Decides {A : Type u} [Groupoid.{v} A] (dec : ∀ x y : A, (x ⟶ y) ⊕ ((x ⟶ y) → Empty)) : Prop :=
  ∀ ⦃x y x' y' : A⦄ (u : x ⟶ x') (v : y ⟶ y') (q : x ⟶ y), dec x y = .inl q →
    dec x' y' = .inl (Groupoid.inv u ≫ q ≫ v)

theorem arrows_of_decides {A : Type u} [Groupoid.{v} A]
    {dec : ∀ x y : A, (x ⟶ y) ⊕ ((x ⟶ y) → Empty)} (hd : Decides dec) (x y : A) :
    Subsingleton (x ⟶ y) := by
  have ex : ∀ x y : A, Nonempty (x ⟶ y) → ∃ q, dec x y = .inl q := fun x y ⟨q⟩ => by
    cases h : dec x y with
    | inl p => exact ⟨p, rfl⟩
    | inr n => exact (n q).elim
  choose k hk using ex
  have key := arrows k fun x y x' y' h h' u v => by
    have e := Sum.inl.inj ((hk x' y' h').symm.trans (hd u v _ (hk x y h)))
    rw [e, ← Category.assoc u, Groupoid.comp_inv, Category.id_comp]
  exact ⟨fun p q => (key x y p).trans (key x y q).symm⟩

/-- The claim `m3`. -/
theorem certificate :
    -- Hedberg's theorem for the type of an equation, and the number 3
    ((∀ (A : Type u) (dec : ∀ x y : A, (x ≐ y) ⊕ ((x ≐ y) → Empty)),
      (∃ k : ∀ x y : A, x ≐ y → x ≐ y,
        (∀ x y q p, dec x y = .inl p → k x y q = p) ∧
        Nonempty (∀ x y q q', k x y q ≐ k x y q') ∧
        Nonempty (∀ x y (q : x ≐ y), q ≐ comp (inv (k x x (refl x))) (k x y q))) ∧
      Nonempty (∀ (a a' : A) (p q : a ≐ a'), p ≐ q)) ∧
    Nonempty (∀ x y : ℕ, (x ≐ y) ⊕ ((x ≐ y) → Empty)) ∧
    Nonempty (∀ (m n : ℕ) (p q : m ≐ n), p ≐ q) ∧ Nonempty (∀ p : 3 ≐ 3, p ≐ refl 3)) ∧
    -- groupoids: an element `k(x, y)` of `Hom(x, y)`, wherever there is an arrow, that all arrows
    -- respect, so that `v ∘ k(x, y) = k(x', y') ∘ u`
    (∀ (A : Type u) [Groupoid.{v} A] (k : ∀ x y : A, Nonempty (x ⟶ y) → (x ⟶ y)),
      (∀ ⦃x y x' y' : A⦄ (h : Nonempty (x ⟶ y)) (h' : Nonempty (x' ⟶ y')) (u : x ⟶ x')
        (v : y ⟶ y'), k x y h ≫ v = u ≫ k x' y' h') →
      ∀ x y : A, Subsingleton (x ⟶ y)) ∧
    -- the same from a function that decides
    (∀ (A : Type u) [Groupoid.{v} A] (dec : ∀ x y : A, (x ⟶ y) ⊕ ((x ⟶ y) → Empty)),
      Decides dec → ∀ x y : A, Subsingleton (x ⟶ y)) ∧
    -- so a world in which an equation has two proofs has no function that decides, for instance the
    -- place of the sheet
    (∀ (A : Type u) [Groupoid.{v} A] (x y : A) (p q : x ⟶ y), p ≠ q →
      ¬ ∃ dec : ∀ x y : A, (x ⟶ y) ⊕ ((x ⟶ y) → Empty), Decides dec) ∧
    ¬ ∃ dec : ∀ x y : Pt.{0, 0} Turn, (x ⟶ y) ⊕ ((x ⟶ y) → Empty), Decides dec := by
  have no : ∀ (A : Type u) [Groupoid.{v} A] (x y : A) (p q : x ⟶ y), p ≠ q →
      ¬ ∃ dec : ∀ x y : A, (x ⟶ y) ⊕ ((x ⟶ y) → Empty), Decides dec :=
    fun A _ x y p q ne ⟨_, hd⟩ => ne ((arrows_of_decides hd x y).elim p q)
  refine ⟨equations, fun A _ k hk x y => ⟨fun p q => ?_⟩, fun A _ _ hd => arrows_of_decides hd, no, ?_⟩
  · exact (arrows k hk x y p).trans (arrows k hk x y q).symm
  · rintro ⟨dec, hd⟩
    have : Nontrivial Turn := ⟨1, .ofAdd 1, by decide⟩
    obtain ⟨q, hq⟩ := (groupoids.{0, 0, 0}.2 Turn).2.2
    exact hq ((arrows_of_decides hd _ _).elim _ _)

end Arche.Developments.FingerOnTheCorner.Claim3
