import Arche.Developments.ThereAndBack.Claim4
import Arche.Developments.WhatDecides.Claim1
import Arche.Developments.WhatDecides.Claim4
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Arche.Drills.Items.WhatDecides

open CategoryTheory Arche.Lessons.Category
open Arche.Developments.WhatDecides.Claim1 FunctionCategories
open Arche.Developments.WhatDecides.Claim4 (Colour)

universe u

/-!
Certificates for the drills of `library/drills/dev.cat.cancel.iso-criteria.what-decides.yaml`.

`PosRat` is the set of the positive rational numbers with multiplication. Mathlib's `f ≫ g` is the prose
`g ∘ f`, first `f` and then `g`. A left inverse of `f` is an `l` with `f ≫ l = 𝟙 A`, and a right inverse
is an `r` with `r ≫ f = 𝟙 B`.
-/

/-! ### What follows from what you know? -/

/-- Drill `dev.cat.cancel.iso-criteria.what-decides/values-at-fractions`. If `F(xy) = F(x) + F(y)` for all
positive rational numbers, `F(2) = 3` and `F(5) = 1`, then `F(1) = 0`, `F(1/2) = -3`, `F(4/5) = 5` and
`F(1000) = 12`. The steps of the explanation hold, and there is such a function. -/
theorem values_at_fractions :
    (∀ F : PosRat → ℤ, (∀ x y, F (x * y) = F x + F y) → F (whole 2) = 3 → F (whole 5) = 1 →
      (F (whole 1) = 0 ∧ F (frac 1 2) = -3 ∧ F (frac 4 5) = 5 ∧ F (whole 1000) = 12) ∧
      F (whole 1) + F (whole 1) = F (whole 1) ∧ F (whole 4) = 6) ∧
    (frac 1 2 * whole 2 = whole 1 ∧ frac 4 5 * whole 5 = whole 4 ∧ 1000 = 2 ^ 3 * 5 ^ 3) ∧
    ∃ F : PosRat → ℤ, (∀ x y, F (x * y) = F x + F y) ∧ F (whole 2) = 3 ∧ F (whole 5) = 1 := by
  refine ⟨fun F h h2 h5 => ?_, ⟨frac_mul 1 2, frac_mul 4 5, by norm_num⟩, ?_⟩
  · have mul (m n : ℕ+) : F (whole (m * n)) = F (whole m) + F (whole n) := by rw [whole_mul, h]
    have h1 : F (whole 1) + F (whole 1) = F (whole 1) := (mul 1 1).symm
    have h4 : F (whole 4) = F (whole 2) + F (whole 2) := mul 2 2
    have h10 : F (whole 10) = F (whole 2) + F (whole 5) := mul 2 5
    have h100 : F (whole 100) = F (whole 10) + F (whole 10) := mul 10 10
    have h1000 : F (whole 1000) = F (whole 100) + F (whole 10) := mul 100 10
    have a := Adds.frac h 1 2
    have b := Adds.frac h 4 5
    omega
  · have : Fact ((2 : ℕ+) : ℕ).Prime := ⟨Nat.prime_two⟩
    have : Fact ((5 : ℕ+) : ℕ).Prime := ⟨Nat.prime_five⟩
    exact ⟨_, weigh_adds (2 : ℕ+) (5 : ℕ+) 3 1, weigh_values 2 5 (by decide) 3 1⟩

/-- A homomorphism from the integers with addition to a group: `f(m + n) = f(m)f(n)`. -/
def IsHom {G : Type*} [Group G] (f : ℤ → G) : Prop := ∀ m n, f (m + n) = f m * f n

/-- The values at the numbers of `S` decide all values, whatever the group and the homomorphism are: two
homomorphisms to the same group that agree on `S` are equal. -/
def Decides (S : Set ℤ) : Prop :=
  ∀ (G : Type u) [Group G] (f g : ℤ → G), IsHom f → IsHom g → (∀ n ∈ S, f n = g n) → f = g

section Homs

variable {G : Type*} [Group G] {f : ℤ → G}

theorem IsHom.zero (h : IsHom f) : f 0 = 1 := by
  have := h 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this

theorem IsHom.neg (h : IsHom f) (n : ℤ) : f (-n) = (f n)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← h, neg_add_cancel, h.zero]

/-- Every value is a power of the value at `1`. -/
theorem IsHom.zpow (h : IsHom f) (n : ℤ) : f n = f 1 ^ n := by
  have := map_zpow (MonoidHom.mk' (fun x : Multiplicative ℤ => f x.toAdd) fun x y => h _ _)
    (Multiplicative.ofAdd 1) n
  change f (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ) ^ n)) = f 1 ^ n at this
  rwa [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at this

end Homs

theorem decides_of_one {S : Set ℤ}
    (h : ∀ (G : Type u) [Group G] (f g : ℤ → G), IsHom f → IsHom g → (∀ n ∈ S, f n = g n) →
      f 1 = g 1) : Decides.{u} S := by
  intro G _ f g hf hg e
  funext n
  rw [hf.zpow, hg.zpow, h G f g hf hg e]

/-- The numbers `1` and `-1` with multiplication, in any universe. -/
abbrev Signs : Type u := ULift.{u} ℤˣ

/-- Odd numbers go to `-1` and even ones to `1`. -/
def parity (n : ℤ) : Signs.{u} := ⟨n.negOnePow⟩

theorem parity_hom : IsHom parity.{u} := fun m n => congrArg ULift.up (Int.negOnePow_add m n)

theorem one_hom : IsHom fun _ => (1 : Signs.{u}) := fun _ _ => (one_mul 1).symm

theorem parity_even {n : ℤ} (h : Even n) : parity.{u} n = 1 :=
  congrArg ULift.up (Int.negOnePow_even n h)

theorem parity_odd {n : ℤ} (h : Odd n) : parity.{u} n = ⟨-1⟩ :=
  congrArg ULift.up (Int.negOnePow_odd n h)

theorem parity_ne : parity.{u} ≠ fun _ => 1 := by
  intro h
  have : (-1 : ℤˣ) = 1 := congrArg ULift.down (congrFun h 1)
  exact absurd this (by decide)

/-- Even numbers alone do not decide. -/
theorem not_decides {S : Set ℤ} (h : ∀ n ∈ S, Even n) : ¬ Decides.{u} S := fun d =>
  parity_ne (d Signs parity (fun _ => 1) parity_hom one_hom fun n hn => parity_even (h n hn))

/-- Drill `dev.cat.cancel.iso-criteria.what-decides/which-sets-decide`. The values at `1`, at `2, 3` and at
`6, 10, 15` decide a homomorphism from the integers to any group, and the values at `2` and at `4, 6` do
not. All values are powers of `f(1)`, and `f(1) = f(3)f(2)⁻¹ = f(6)f(10)f(-15)`. The homomorphism that
sends all to `1` and the one that sends odd numbers to `-1` and even ones to `1` agree at all even
numbers, so no set of even numbers decides. -/
theorem which_sets_decide :
    (Decides.{u} {1} ∧ ¬ Decides.{u} {2} ∧ Decides.{u} {2, 3} ∧ ¬ Decides.{u} {4, 6} ∧
      Decides.{u} {6, 10, 15}) ∧
    (∀ (G : Type u) [Group G] (f : ℤ → G), IsHom f → (∀ n, f n = f 1 ^ n) ∧
      (f 1 = f 3 * f (-2) ∧ f 3 * f (-2) = f 3 * (f 2)⁻¹) ∧ f 1 = f 6 * f 10 * f (-15)) ∧
    (IsHom (fun _ => (1 : Signs.{u})) ∧ IsHom parity.{u} ∧ (parity.{u} ≠ fun _ => 1) ∧
      ∀ n, (Even n → parity.{u} n = 1) ∧ (Odd n → parity.{u} n = ⟨-1⟩)) ∧
    ∀ S : Set ℤ, (∀ n ∈ S, Even n) → ¬ Decides.{u} S := by
  have two (G : Type u) [Group G] (f : ℤ → G) (h : IsHom f) : f 1 = f 3 * f (-2) := by
    rw [← h]
    rfl
  have three (G : Type u) [Group G] (f : ℤ → G) (h : IsHom f) : f 1 = f 6 * f 10 * f (-15) := by
    rw [← h, ← h]
    rfl
  refine ⟨⟨decides_of_one fun G _ f g _ _ e => e 1 rfl, not_decides ?_,
    decides_of_one fun G _ f g hf hg e => ?_, not_decides ?_,
    decides_of_one fun G _ f g hf hg e => ?_⟩, fun G _ f h => ⟨h.zpow, ⟨two G f h, ?_⟩, three G f h⟩,
    ⟨one_hom, parity_hom, parity_ne, fun _ => ⟨parity_even, parity_odd⟩⟩, fun S => not_decides⟩
  · rintro n rfl
    decide
  · rw [two G f hf, two G g hg, hf.neg, hg.neg, e 2 (by simp), e 3 (by simp)]
  · rintro n (rfl | rfl) <;> decide
  · rw [three G f hf, three G g hg, hf.neg, hg.neg, e 6 (by simp), e 10 (by simp), e 15 (by simp)]
  · rw [h.neg]

/-! ### Two arrows, one test -/

/-- The map `f(1) = f(2) = p`, `f(3) = q`. The elements `1, 2, 3` of `A` are `0, 1, 2` in `Fin 3`, and `p, q`
are `0, 1` in `Fin 2`. -/
def f : Fin 3 → Fin 2 := ![0, 0, 1]

/-- The pairs of maps from `X` may be counted for `X = {0, 1}`. -/
def onTwo {X : Type*} (e : X ≃ Fin 2) : (X → Fin 3) × (X → Fin 3) ≃ (Fin 2 → Fin 3) × (Fin 2 → Fin 3) :=
  (e.arrowCongr (Equiv.refl _)).prodCongr (e.arrowCongr (Equiv.refl _))

theorem onTwo_agree {X : Type*} (e : X ≃ Fin 2) (p : (X → Fin 3) × (X → Fin 3)) :
    f ∘ p.1 = f ∘ p.2 ↔ f ∘ (onTwo e p).1 = f ∘ (onTwo e p).2 :=
  (e.symm.surjective.injective_comp_right.eq_iff (a := f ∘ p.1) (b := f ∘ p.2)).symm

theorem onTwo_eq {X : Type*} (e : X ≃ Fin 2) (p : (X → Fin 3) × (X → Fin 3)) :
    p.1 = p.2 ↔ (onTwo e p).1 = (onTwo e p).2 :=
  (e.symm.surjective.injective_comp_right.eq_iff (a := p.1) (b := p.2)).symm

set_option maxRecDepth 4000 in
/-- Drill `dev.cat.cancel.iso-criteria.what-decides/count-pairs`. For every set `X` with two elements there
are `25` pairs `(u, v)` of maps from `X` to `A` with `f ∘ u = f ∘ v`, in `16` of them `u ≠ v` and in `9`
`u = v`. There is no pair of different maps `u, v` from `B` to `X` with `u ∘ f = v ∘ f`, because `f`
reaches `p` and `q`. Of the pairs of elements of `A` that `f` sends to one place, `4` lie over `p` and `1`
over `q`. -/
theorem count_pairs (X : Type*) (hX : Nat.card X = 2) :
    (Nat.card {p : (X → Fin 3) × (X → Fin 3) // f ∘ p.1 = f ∘ p.2} = 25 ∧
      Nat.card {p : (X → Fin 3) × (X → Fin 3) // f ∘ p.1 = f ∘ p.2 ∧ p.1 ≠ p.2} = 16 ∧
      Nat.card {p : (Fin 2 → X) × (Fin 2 → X) // p.1 ≠ p.2 ∧ p.1 ∘ f = p.2 ∘ f} = 0) ∧
    Nat.card {p : (X → Fin 3) × (X → Fin 3) // f ∘ p.1 = f ∘ p.2 ∧ p.1 = p.2} = 9 ∧
    (Nat.card {a : Fin 3 × Fin 3 // f a.1 = 0 ∧ f a.2 = 0} = 4 ∧
      Nat.card {a : Fin 3 × Fin 3 // f a.1 = 1 ∧ f a.2 = 1} = 1) ∧
    Function.Surjective f ∧ ∀ u v : Fin 2 → X, u ∘ f = v ∘ f → u = v := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have e : X ≃ Fin 2 := Finite.equivFinOfCardEq hX
  have onto : Function.Surjective f := by decide
  have same : ∀ u v : Fin 2 → X, u ∘ f = v ∘ f → u = v := fun u v h => onto.injective_comp_right h
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, onto, same⟩
  · rw [Nat.card_congr ((onTwo e).subtypeEquiv (q := fun p => f ∘ p.1 = f ∘ p.2) (onTwo_agree e)),
      Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr ((onTwo e).subtypeEquiv (q := fun p => f ∘ p.1 = f ∘ p.2 ∧ p.1 ≠ p.2)
      fun p => and_congr (onTwo_agree e p) (not_congr (onTwo_eq e p))), Nat.card_eq_fintype_card]
    decide
  · have : IsEmpty {p : (Fin 2 → X) × (Fin 2 → X) // p.1 ≠ p.2 ∧ p.1 ∘ f = p.2 ∘ f} :=
      ⟨fun p => p.2.1 (same _ _ p.2.2)⟩
    exact Nat.card_of_isEmpty
  · rw [Nat.card_congr ((onTwo e).subtypeEquiv (q := fun p => f ∘ p.1 = f ∘ p.2 ∧ p.1 = p.2)
      fun p => and_congr (onTwo_agree e p) (onTwo_eq e p)), Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_eq_fintype_card]
    decide

/-! ### In the mirror -/

section Mirror

variable (C : Type*) [Category* C]

/-- The sentence of the question: if `g ∘ f` has a left inverse, then `f` has a left inverse. -/
def Sentence : Prop := ∀ (A B D : C) (f : A ⟶ B) (g : B ⟶ D),
  (∃ l : D ⟶ A, (f ≫ g) ≫ l = 𝟙 A) → ∃ l : B ⟶ A, f ≫ l = 𝟙 A

/-- Option 0: if `g ∘ f` has a right inverse, then `f` has a right inverse. -/
def Option0 : Prop := ∀ (A B D : C) (f : A ⟶ B) (g : B ⟶ D),
  (∃ r : D ⟶ A, r ≫ (f ≫ g) = 𝟙 D) → ∃ r : B ⟶ A, r ≫ f = 𝟙 B

/-- Option 1: if `g ∘ f` has a right inverse, then `g` has a right inverse. -/
def Option1 : Prop := ∀ (A B D : C) (f : A ⟶ B) (g : B ⟶ D),
  (∃ r : D ⟶ A, r ≫ (f ≫ g) = 𝟙 D) → ∃ r : D ⟶ B, r ≫ g = 𝟙 D

/-- Option 2: if `g ∘ f` has a left inverse, then `g` has a left inverse. -/
def Option2 : Prop := ∀ (A B D : C) (f : A ⟶ B) (g : B ⟶ D),
  (∃ l : D ⟶ A, (f ≫ g) ≫ l = 𝟙 A) → ∃ l : D ⟶ B, g ≫ l = 𝟙 B

/-- Option 3: if `f` has a right inverse, then `g ∘ f` has a right inverse. -/
def Option3 : Prop := ∀ (A B D : C) (f : A ⟶ B) (g : B ⟶ D),
  (∃ r : B ⟶ A, r ≫ f = 𝟙 B) → ∃ r : D ⟶ A, r ≫ (f ≫ g) = 𝟙 D

theorem sentence : Sentence C := by
  rintro A B D f g ⟨l, h⟩
  exact ⟨g ≫ l, by rw [← Category.assoc, h]⟩

/-- Option 1 for `C` is the sentence for the opposite category, read back in `C`. -/
theorem mirror : Sentence Cᵒᵖ ↔ Option1 C := by
  constructor
  · intro h A B D f g ⟨r, hr⟩
    obtain ⟨l, hl⟩ := h (.op D) (.op B) (.op A) g.op f.op ⟨r.op, congrArg Quiver.Hom.op hr⟩
    exact ⟨l.unop, congrArg Quiver.Hom.unop hl⟩
  · intro h A B D f g ⟨l, hl⟩
    obtain ⟨r, hr⟩ := h D.unop B.unop A.unop g.unop f.unop ⟨l.unop, congrArg Quiver.Hom.unop hl⟩
    exact ⟨r.op, congrArg Quiver.Hom.op hr⟩

end Mirror

/-- The map from `{0}` to `{0, 1}` that sends `0` to `0`. -/
def up : Fin 1 ⟶ Fin 2 := TypeCat.ofHom fun _ => 0

/-- The only map from `{0, 1}` to `{0}`. -/
def down : Fin 2 ⟶ Fin 1 := TypeCat.ofHom fun _ => 0

theorem up_down : up ≫ down = 𝟙 _ := TypeCat.homEquiv.injective (funext fun _ => Subsingleton.elim _ _)

theorem up_none : ¬ ∃ r : Fin 2 ⟶ Fin 1, r ≫ up = 𝟙 _ := by
  rintro ⟨r, h⟩
  have : (0 : Fin 2) = 1 := types_congr_hom h (1 : Fin 2)
  exact absurd this (by decide)

theorem down_none : ¬ ∃ l : Fin 1 ⟶ Fin 2, down ≫ l = 𝟙 _ := by
  rintro ⟨l, h⟩
  have h0 : l (0 : Fin 1) = (0 : Fin 2) := types_congr_hom h (0 : Fin 2)
  have h1 : l (0 : Fin 1) = (1 : Fin 2) := types_congr_hom h (1 : Fin 2)
  exact absurd (h0.symm.trans h1) (by decide)

/-- Drill `dev.cat.cancel.iso-criteria.what-decides/mirror-sentence`. The sentence holds in every category.
For every category `C`, the sentence about the opposite of `C` says about `C` what option 1 says, and
option 1 holds in every category. Options 0, 2 and 3 fail for sets, so none of them is the sentence with
all arrows turned round. In the turned proof `(g ∘ f) ∘ r = 1` gives `g ∘ (f ∘ r) = 1`. -/
theorem mirror_sentence :
    (∀ (C : Type*) [Category* C], Sentence C ∧ (Sentence Cᵒᵖ ↔ Option1 C) ∧ Option1 C) ∧
    (¬ Option0 Type ∧ ¬ Option2 Type ∧ ¬ Option3 Type) ∧
    (¬ (Sentence Typeᵒᵖ ↔ Option0 Type) ∧ ¬ (Sentence Typeᵒᵖ ↔ Option2 Type) ∧
      ¬ (Sentence Typeᵒᵖ ↔ Option3 Type)) ∧
    (∀ (C : Type*) [Category* C] (A B D : C) (f : A ⟶ B) (g : B ⟶ D) (r : D ⟶ A),
      r ≫ (f ≫ g) = 𝟙 D → (r ≫ f) ≫ g = 𝟙 D) := by
  have n0 : ¬ Option0 Type := fun h =>
    up_none (h _ _ _ up down ⟨𝟙 _, (Category.id_comp _).trans up_down⟩)
  have n2 : ¬ Option2 Type := fun h =>
    down_none (h _ _ _ up down ⟨𝟙 _, (Category.comp_id _).trans up_down⟩)
  have n3 : ¬ Option3 Type := fun h => by
    obtain ⟨r, hr⟩ := h _ _ _ (𝟙 (Fin 1)) up ⟨𝟙 _, Category.id_comp _⟩
    exact up_none ⟨r, by rwa [Category.id_comp] at hr⟩
  exact ⟨fun C _ => ⟨sentence C, mirror C, (mirror C).1 (sentence Cᵒᵖ)⟩, ⟨n0, n2, n3⟩,
    ⟨fun h => n0 (h.1 (sentence _)), fun h => n2 (h.1 (sentence _)), fun h => n3 (h.1 (sentence _))⟩,
    fun C _ A B D f g r h => (Category.assoc _ _ _).trans h⟩

/-- Drill `dev.cat.cancel.iso-criteria.what-decides/from-the-empty-set`. From an empty set there is exactly
one map to each set. It is false that from each set there is exactly one map to the empty set: a set with
an element has none. With all arrows turned round one gets a true sentence about the opposite of the
category of sets: there each object has exactly one arrow to the empty set. -/
theorem from_the_empty_set (E : Type u) [IsEmpty E] :
    (∀ X : Type u, ∃! _f : E → X, True) ∧
    (¬ ∀ X : Type u, ∃! _f : X → E, True) ∧
    (∀ X : Type u, Nonempty X → IsEmpty (X → E)) ∧
    ∀ X : (Type u)ᵒᵖ, ∃! _f : X ⟶ Opposite.op E, True := by
  have none (X : Type u) (h : Nonempty X) : IsEmpty (X → E) := h.elim fun x => ⟨fun f => isEmptyElim (f x)⟩
  refine ⟨fun X => ⟨isEmptyElim, trivial, fun _ _ => funext isEmptyElim⟩, fun h => ?_, none, fun X => ?_⟩
  · obtain ⟨f, _⟩ := h PUnit
    exact (none PUnit ⟨⟨⟩⟩).false f
  · refine ⟨(TypeCat.ofHom (isEmptyElim : E → X.unop)).op, trivial, fun g _ => ?_⟩
    exact Quiver.Hom.unop_inj (TypeCat.homEquiv.injective (funext isEmptyElim))

/-! ### Does the paint hold? -/

/-- A homomorphism `f` of monoids is epic: `u ∘ f = v ∘ f` implies `u = v`, for all monoids `Y` and all
homomorphisms `u, v` to `Y`. -/
def Epic {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) : Prop :=
  ∀ (Y : Type u) [Monoid Y] (u v : N →* Y), u.comp f = v.comp f → u = v

/-- For monoids of one universe this is epic in Mathlib's category of monoids. -/
theorem epi_iff {M N : Type u} [Monoid M] [Monoid N] (f : M →* N) :
    Epi (MonCat.ofHom f) ↔ Epic.{u} f := by
  constructor
  · intro _ Y _ a b h
    exact congrArg MonCat.Hom.hom
      ((cancel_epi (MonCat.ofHom f)).1 (MonCat.hom_ext h : _ ≫ MonCat.ofHom a = _ ≫ MonCat.ofHom b))
  · exact fun h => ⟨fun a b e => MonCat.hom_ext (h _ _ _ (congrArg MonCat.Hom.hom e))⟩

/-- An element that undoes an image has a decided value. -/
theorem undone {M N Y : Type*} [Monoid M] [Monoid N] [Monoid Y] {f : M →* N} {u v : N →* Y}
    (h : u.comp f = v.comp f) {a : M} {y : N} (l : y * f a = 1) (r : f a * y = 1) : u y = v y := by
  have e : u (f a) = v (f a) := DFunLike.congr_fun h a
  refine left_inv_eq_right_inv (a := u (f a)) ?_ ?_
  · rw [← map_mul, l, map_one]
  · rw [e, ← map_mul, r, map_one]

/-- Option 0: `0, 1, 2, …` in all integers, with addition. -/
def naturals : Multiplicative ℕ →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ)

/-- The even integers, with addition. -/
def evens : AddSubmonoid ℤ where
  carrier := {n | Even n}
  zero_mem' := Even.zero
  add_mem' := Even.add

/-- Option 1: the even integers in all integers, with addition. -/
def evensIn : Multiplicative evens →* Multiplicative ℤ := AddMonoidHom.toMultiplicative evens.subtype

/-- The powers `2 ^ k` with an integer `k`, with multiplication. -/
def allPowers : Submonoid ℚ where
  carrier := {q | ∃ k : ℤ, (2 : ℚ) ^ k = q}
  one_mem' := ⟨0, zpow_zero _⟩
  mul_mem' := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, zpow_add₀ two_ne_zero k l⟩

/-- Option 2: `1, 2, 4, 8, …` in all powers `2 ^ k`. -/
def powersIn : Submonoid.powers (2 : ℚ) →* allPowers :=
  Submonoid.inclusion (by rintro _ ⟨n, rfl⟩; exact ⟨n, zpow_natCast _ _⟩)

/-- Option 3: `1, 2, 4, 8, …` in the positive integers, with multiplication. -/
def powersInWhole : Submonoid.powers (2 : ℕ+) →* ℕ+ := (Submonoid.powers (2 : ℕ+)).subtype

theorem naturals_epic : Epic.{u} naturals := by
  intro Y _ a b h
  have at_nat (n : ℕ) : a (naturals (.ofAdd n)) = b (naturals (.ofAdd n)) := DFunLike.congr_fun h _
  refine MonoidHom.ext fun x => ?_
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg x.toAdd
  · have : x = naturals (.ofAdd n) := hn
    rw [this, at_nat]
  · have : x = (naturals (.ofAdd n))⁻¹ := hn
    rw [this]
    exact undone h (inv_mul_cancel _) (mul_inv_cancel _)

theorem powersIn_epic : Epic.{u} powersIn := by
  intro Y _ a b h
  refine MonoidHom.ext fun ⟨x, k, hk⟩ => ?_
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg k
  · have : (⟨x, k, hk⟩ : allPowers) = powersIn ⟨2 ^ n, n, rfl⟩ :=
      Subtype.ext (show x = 2 ^ n by rw [← hk, hn, zpow_natCast])
    rw [this]
    exact DFunLike.congr_fun h _
  · have e : x * 2 ^ n = 1 := by
      rw [← hk, hn, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
    exact undone h (a := ⟨2 ^ n, n, rfl⟩) (Subtype.ext e) (Subtype.ext ((mul_comm _ _).trans e))

theorem evensIn_not_epic : ¬ Epic.{u} evensIn := by
  intro h
  have := h Signs.{u} (MonoidHom.mk' (fun x => parity x.toAdd) fun x y => parity_hom _ _) 1
    (MonoidHom.ext fun x => parity_even x.toAdd.2)
  exact parity_ne (funext fun n => DFunLike.congr_fun this (Multiplicative.ofAdd n))

/-- The homomorphism that sends `3 ^ k · n` to `2 ^ k`, if `3` does not divide `n`. -/
noncomputable def threes : ℕ+ →* ℕ+ where
  toFun n := 2 ^ multiplicity 3 (n : ℕ)
  map_one' := by simp
  map_mul' m n := by
    rw [PNat.mul_coe, Nat.prime_three.prime |> multiplicity_mul, pow_add]
    exact Nat.finiteMultiplicity_iff.2 ⟨by decide, mul_pos m.pos n.pos⟩

theorem threes_spec (k : ℕ) (n : ℕ+) (h : ¬ 3 ∣ (n : ℕ)) : threes (3 ^ k * n) = 2 ^ k := by
  have h3 : threes 3 = 2 := by
    change (2 : ℕ+) ^ multiplicity 3 3 = 2
    have fin : FiniteMultiplicity 3 3 := Nat.finiteMultiplicity_iff.2 ⟨by decide, by decide⟩
    rw [multiplicity_self fin, pow_one]
  have hn : threes n = 1 := by
    change (2 : ℕ+) ^ multiplicity 3 (n : ℕ) = 1
    rw [(multiplicity_eq_zero (Nat.finiteMultiplicity_iff.2 ⟨by decide, n.pos⟩)).2 h, pow_zero]
  rw [map_mul, map_pow, h3, hn, mul_one]

theorem threes_powers (x : Submonoid.powers (2 : ℕ+)) : threes x = 1 := by
  obtain ⟨_, n, rfl⟩ := x
  have := threes_spec 0 (2 ^ n) (by
    rw [PNat.pow_coe]
    exact fun h => absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide))
  rwa [pow_zero, one_mul] at this

theorem threes_ne : threes ≠ 1 := by
  intro h
  have := threes_spec 1 1 (by decide)
  rw [h] at this
  exact absurd this (by decide)

theorem powersInWhole_not_epic : ¬ Epic.{u} powersInWhole := by
  intro h
  let i : ℕ+ →* ULift.{u} ℕ+ := MulEquiv.ulift.symm.toMonoidHom
  have := h _ (i.comp threes) (i.comp 1) (MonoidHom.ext fun x => congrArg i (threes_powers x))
  exact threes_ne (MonoidHom.ext fun n => congrArg ULift.down (DFunLike.congr_fun this n))

/-- Drill `dev.cat.cancel.iso-criteria.what-decides/which-inclusions`. The inclusions of options 0 and 2 are
epic, for test monoids in any universe, and those of options 1 and 3 are not. The first line says what the
four maps do. Then come the reasons: in the second case the homomorphism that sends odd integers to `-1`
and even ones to `1`, and in the last case the homomorphism that sends `3 ^ k · n` to `2 ^ k` if `3` does
not divide `n`; it sends `1, 2, 4, 8, …` to `1`, and it does not send everything to `1`. -/
theorem which_inclusions :
    (Epic.{u} naturals ∧ ¬ Epic.{u} evensIn ∧ Epic.{u} powersIn ∧ ¬ Epic.{u} powersInWhole) ∧
    (Epi (MonCat.ofHom naturals) ∧ ¬ Epi (MonCat.ofHom evensIn) ∧ Epi (MonCat.ofHom powersIn) ∧
      ¬ Epi (MonCat.ofHom powersInWhole)) ∧
    ((∀ n : ℕ, (naturals (.ofAdd n)).toAdd = n) ∧ (∀ x, (evensIn x).toAdd = x.toAdd.1) ∧
      (∀ x, (powersIn x).1 = x.1) ∧ ∀ x, powersInWhole x = x.1) ∧
    (IsHom parity.{0} ∧ ∀ n, (Even n → parity.{0} n = 1) ∧ (Odd n → parity.{0} n = ⟨-1⟩)) ∧
    (∀ (k : ℕ) (n : ℕ+), ¬ 3 ∣ (n : ℕ) → threes (3 ^ k * n) = 2 ^ k) ∧
    (∀ x, threes (powersInWhole x) = 1) ∧ threes ≠ 1 :=
  ⟨⟨naturals_epic, evensIn_not_epic, powersIn_epic, powersInWhole_not_epic⟩,
    ⟨(epi_iff _).2 naturals_epic, fun h => evensIn_not_epic ((epi_iff _).1 h),
      (epi_iff _).2 powersIn_epic, fun h => powersInWhole_not_epic ((epi_iff _).1 h)⟩,
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    ⟨parity_hom, fun _ => ⟨parity_even, parity_odd⟩⟩, threes_spec, threes_powers, threes_ne⟩

open Classical in
/-- The painting `v`: blue what `f` reaches, and gold the rest. -/
noncomputable def painting {M N : Type*} (f : M → N) (n : N) : Colour :=
  if ∃ a, f a = n then .blue else .gold

theorem painting_blue {M N : Type*} (f : M → N) (a : M) : painting f (f a) = .blue := by
  classical exact ite_eq_left ⟨a, rfl⟩

theorem painting_gold {M N : Type*} {f : M → N} {n : N} (h : ∀ a, f a ≠ n) : painting f n = .gold := by
  classical exact ite_eq_right fun ⟨a, e⟩ => h a e

/-- The whole numbers among the positive rational numbers, a homomorphism of monoids. -/
def inclusion : ℕ+ →* PosRat := positives.hom

theorem misses_third : ∀ n, inclusion n ≠ frac 2 3 := by
  intro n h
  have value : ((n : ℕ) : ℚ) = 2 / 3 := congrArg Subtype.val h
  have large : (1 : ℚ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  rw [value] at large
  norm_num at large

theorem misses_one_third : ∀ n, inclusion n ≠ frac 1 3 := by
  intro n h
  have value : ((n : ℕ) : ℚ) = 1 / 3 := by
    have := congrArg Subtype.val h
    simpa [frac, inclusion, positives] using this
  have large : (1 : ℚ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  rw [value] at large
  norm_num at large

theorem misses_half : ∀ n, inclusion n ≠ frac 1 2 := by
  intro n h
  have value : ((n : ℕ) : ℚ) = 1 / 2 := by
    have := congrArg Subtype.val h
    simpa [frac, inclusion, positives] using this
  have large : (1 : ℚ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  rw [value] at large
  norm_num at large

/-- Drill `dev.cat.cancel.iso-criteria.what-decides/tempting-proof`. Line 1 is right for all monoids: if `f`
does not reach `n`, the two paintings are different maps and agree after `f`. Line 3 follows from line 2,
with `u` and `v` homomorphisms. Line 2 does not follow, and the claim is false: the inclusion of the
positive integers in the positive rational numbers does not reach `1/2`, no two different homomorphisms
agree after it, and it is epic. There the painting is blue at `2`, `2 · 1/2 = 1` and gold at `1/2`, `1/3`,
`2 · 1/3`, so no product of colours, associative or not, is respected by it. -/
theorem tempting_proof :
    (∀ (M N : Type*) [Monoid M] [Monoid N] (f : M →* N) (n : N), (∀ a, f a ≠ n) →
      (fun _ => Colour.blue) ≠ painting f ∧ (fun _ => Colour.blue) ∘ f = painting f ∘ f) ∧
    (∀ (M N : Type*) [Monoid M] [Monoid N] (f : M →* N),
      (∃ (Y : Type u) (_ : Monoid Y) (u v : N →* Y), u ≠ v ∧ u.comp f = v.comp f) → ¬ Epic.{u} f) ∧
    ((∀ a, inclusion a ≠ frac 1 2) ∧ Epic.{u} inclusion ∧ Epi (MonCat.ofHom inclusion) ∧
      ¬ ∃ (Y : Type u) (_ : Monoid Y) (u v : PosRat →* Y),
        u ≠ v ∧ u.comp inclusion = v.comp inclusion) ∧
    ((whole 2 * frac 1 2 = whole 1 ∧ whole 2 * frac 1 3 = frac 2 3) ∧
      (painting inclusion (whole 2) = .blue ∧ painting inclusion (frac 1 2) = .gold ∧
        painting inclusion (whole 1) = .blue) ∧
      (painting inclusion (frac 1 3) = .gold ∧ painting inclusion (frac 2 3) = .gold)) ∧
    ¬ ∃ times : Colour → Colour → Colour, ∀ x y,
      painting inclusion (x * y) = times (painting inclusion x) (painting inclusion y) := by
  have epic : Epic.{u} inclusion := fun Y _ a b h => positivesTest a b fun n => DFunLike.congr_fun h n
  have e1 : whole 2 * frac 1 2 = whole 1 := (mul_comm _ _).trans (frac_mul 1 2)
  have e2 : whole 2 * frac 1 3 = frac 2 3 := by
    apply Subtype.ext
    change (((2 : ℕ+) : ℕ) : ℚ) * (((1 : ℕ+) : ℕ) / ((3 : ℕ+) : ℕ)) = ((2 : ℕ+) : ℕ) / ((3 : ℕ+) : ℕ)
    rw [PNat.one_coe, Nat.cast_one, mul_one_div]
  have b2 : painting inclusion (whole 2) = .blue := painting_blue inclusion 2
  have b1 : painting inclusion (whole 1) = .blue := painting_blue inclusion 1
  have g2 := painting_gold misses_half
  have g3 := painting_gold misses_one_third
  have g23 := painting_gold misses_third
  refine ⟨fun M N _ _ f n h => ⟨fun e => ?_, funext fun a => (painting_blue f a).symm⟩, ?_,
    ⟨misses_half, epic, positivesEpic, ?_⟩, ⟨⟨e1, e2⟩, ⟨b2, g2, b1⟩, g3, g23⟩, ?_⟩
  · have := congrFun e n
    rw [painting_gold h] at this
    cases this
  · rintro M N _ _ f ⟨Y, _, a, b, ne, same⟩ h
    exact ne (h Y a b same)
  · rintro ⟨Y, _, a, b, ne, same⟩
    exact ne (epic Y a b same)
  · rintro ⟨times, h⟩
    have x := h (whole 2) (frac 1 2)
    have y := h (whole 2) (frac 1 3)
    rw [e1, b1, b2, g2] at x
    rw [e2, g23, b2, g3, ← x] at y
    cases y

/-! ### What has to be added? -/

open Arche.Developments.ThereAndBack.Claim4 (Pieces pieces_le shift unshift)
open IsomorphismRules

/-- The facts on the moved pairs, from the reading in which this order was built. -/
theorem moved : Function.LeftInverse unshift shift ∧ Function.RightInverse unshift shift ∧
    (∀ p q, p ≤ q → shift p ≤ shift q) ∧ ¬ ∀ p q, p ≤ q → unshift p ≤ unshift q :=
  have ⟨_, _, h1, h2, h3, _, h4⟩ := Arche.Developments.ThereAndBack.Claim4.certificate.{0}.2
  ⟨h1, h2, h3, h4⟩

/-- Moving each pair to the next, as an arrow from the ordered set of pairs to itself. -/
def next : PartOrd.of Pieces ⟶ PartOrd.of Pieces :=
  PartOrd.ofHom ⟨shift, moved.2.2.1⟩

theorem next_bijective : Function.Bijective next :=
  ⟨moved.1.injective, moved.2.1.surjective⟩

theorem next_not_iso : ¬ IsIso next := by
  intro iso
  obtain ⟨_, g, back, _⟩ := (criterion (ofConcrete PartOrd.{0}) _).2.mp iso
  have value (p : Pieces) : g.hom p = unshift p := by
    obtain ⟨q, rfl⟩ := moved.2.1.surjective p
    exact (back q).trans (moved.1 q).symm
  refine moved.2.2.2 fun p q h => ?_
  rw [← value, ← value]
  exact g.hom.monotone h

/-- Drill `dev.cat.cancel.iso-criteria.what-decides/enough-for-iso`. In every category, if `f` is monic and
epic, an arrow `r` with `r ∘ f = 1_A` makes `f` an isomorphism, and so does an `s` with `f ∘ s = 1_B`; the
step `f ∘ r ∘ f = f` and its result are stated. Options 2 and 3 are not enough: moving each pair to the
next, in the ordered set of pairs of the explanation, is a monic and epic arrow from an object to itself
and no isomorphism, while there is an isomorphism, the identity, between its ends. The pairs with a number
`n ≥ 0` are comparable and the others are not. -/
theorem enough_for_iso :
    (∀ (C : Type*) [Category* C] (A B : C) (f : A ⟶ B), Mono f → Epi f →
      ((∃ r : B ⟶ A, f ≫ r = 𝟙 A) → IsIso f) ∧ ((∃ s : B ⟶ A, s ≫ f = 𝟙 B) → IsIso f) ∧
      ∀ r : B ⟶ A, f ≫ r = 𝟙 A → f ≫ r ≫ f = f ∧ r ≫ f = 𝟙 B) ∧
    (¬ ∀ (C : Type 1) [Category.{0} C] (A : C) (f : A ⟶ A), Mono f → Epi f → IsIso f) ∧
    (¬ ∀ (C : Type 1) [Category.{0} C] (A B : C) (f : A ⟶ B), Mono f → Epi f → Nonempty (A ≅ B) →
      IsIso f) ∧
    (Mono next ∧ Epi next ∧ Function.Bijective next ∧ ¬ IsIso next) ∧
    (∀ p : Pieces, next p = (⟨p.n + 1, p.i⟩ : Pieces)) ∧
    (∀ n : ℤ, (⟨n, 0⟩ : Pieces) ≤ ⟨n, 1⟩ ∨ (⟨n, 1⟩ : Pieces) ≤ ⟨n, 0⟩ ↔ 0 ≤ n) ∧
    ∀ p q : Pieces, p ≤ q → p.n = q.n := by
  have m : Mono next := monicOfInjective (ofConcrete PartOrd.{0}) _ next_bijective.1
  have e : Epi next := epicOfSurjective (ofConcrete PartOrd.{0}) _ next_bijective.2
  refine ⟨fun C _ A B f hm he => ⟨fun h => ((CancelRules.isoCriteria f).2.1).2 ⟨he, h⟩,
    fun h => ((CancelRules.isoCriteria f).1).2 ⟨hm, h⟩, fun r h => ⟨?_, ?_⟩⟩,
    fun h => next_not_iso (h PartOrd _ next m e),
    fun h => next_not_iso (h PartOrd _ _ next m e ⟨Iso.refl _⟩), ⟨m, e, next_bijective, next_not_iso⟩,
    fun _ => rfl, fun n => ?_, ?_⟩
  · rw [← Category.assoc, h, Category.id_comp]
  · exact (CancelRules.epicWithLeftInverse f r he h).2
  · rw [pieces_le, pieces_le]
    simp
  · rintro p q (rfl | h)
    · rfl
    · exact h.1

end Arche.Drills.Items.WhatDecides
