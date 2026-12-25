import Arche.Developments.OneAfterAnother.Claim2
import Arche.Developments.OneAfterAnother.Claim5
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OneAfterAnother

/-!
Certificates for the drills of
`library/drills/dev.cat.products.arrows.one-after-another.yaml`.

A table with `r` rows and `c` columns is a `Matrix (Fin r) (Fin c) _`. For the drills about the laws in
any category, `Category` is Mathlib's, where `f ≫ g` is first `f`, then `g`, so the `g ∘ f` of the text.
For the drills that ask whether given arrows form a category, `CatOn Hom` is the data (identities and
composites) and the laws of a category whose arrows from `a` to `b` are the elements of `Hom a b`;
`K.comp f g` is again first `f`, then `g`. `FormsCategory U Adm` says that the maps allowed by `Adm`
between the sets `U A` are the arrows of a category in which they are composed as maps.
-/

open CategoryTheory Arche.Lessons.Category.Thin Arche.Lessons.Category.ConcreteCategories
open Arche.Developments.OneAfterAnother.Claim5 (FormsCategory formsCategory)
open Arche.Developments.OneAfterAnother.Claim2 (after table)

/-! ### One table for two -/

/-- Drill `dev.cat.products.arrows.one-after-another/spokes`. A bicycle has `2` wheels and `1` frame, a
tricycle `3` and `1`; a wheel takes `20` spokes and `4` screws, a frame `0` and `6`. The four numbers are
`40`, `14`, `60`, `18`, and they are the entries of the product of the two tables. -/
theorem spokes :
    (20 * 2 + 0 * 1 = 40 ∧ 4 * 2 + 6 * 1 = 14 ∧ 20 * 3 + 0 * 1 = 60 ∧ 4 * 3 + 6 * 1 = 18) ∧
    (!![20, 0; 4, 6] * !![2, 3; 1, 1] : Matrix (Fin 2) (Fin 2) ℕ) = !![40, 60; 14, 18] := by
  decide

/-- A column of real numbers, of any length. -/
abbrev Column : Type := Σ n : ℕ, Fin n → ℝ

/-- A table of real numbers, with any number of rows and of columns. -/
structure Table where
  rows : ℕ
  cols : ℕ
  entry : Matrix (Fin rows) (Fin cols) ℝ

/-- The table as a machine. It takes a column with as many numbers as the table has columns, and no
other, and gives back a column with as many numbers as the table has rows. -/
def Table.run (T : Table) (v : Column) : Option Column :=
  if h : v.1 = T.cols then some ⟨T.rows, T.entry.mulVec fun j => v.2 (Fin.cast h.symm j)⟩ else none

/-- `P` does the work of first `A`, then `B`: what comes out of `A` is put into `B`. -/
def DoesBoth (P A B : Table) : Prop := ∀ v, P.run v = (A.run v).bind B.run

theorem run_some (T : Table) (v : Fin T.cols → ℝ) :
    T.run ⟨T.cols, v⟩ = some ⟨T.rows, T.entry.mulVec v⟩ := by
  simp [Table.run]

theorem run_none (T : Table) {n : ℕ} (h : n ≠ T.cols) (v : Fin n → ℝ) : T.run ⟨n, v⟩ = none := by
  simp [Table.run, h]

/-- Drill `dev.cat.products.arrows.one-after-another/which-fit`, for every table `A` with `2` rows and
`3` columns and every `B` with `4` rows and `2` columns. There is exactly one table `BA` that does the work
of first `A`, then `B`, and every such table has `4` rows and `3` columns, so not `3` and `4` (option 0)
and not `2` and `2` (option 2). Option 3: `A` takes nothing that comes out of `B`, and no table does the
work of first `B`, then `A`. -/
theorem which_fit (a : Matrix (Fin 2) (Fin 3) ℝ) (b : Matrix (Fin 4) (Fin 2) ℝ) :
    let A : Table := ⟨2, 3, a⟩
    let B : Table := ⟨4, 2, b⟩
    (∃! P : Table, DoesBoth P A B) ∧
    (∀ P : Table, DoesBoth P A B → P.rows = 4 ∧ P.cols = 3) ∧
    DoesBoth ⟨4, 3, b * a⟩ A B ∧
    (∀ v, (B.run v).bind A.run = none) ∧
    ¬ ∃ P : Table, DoesBoth P B A := by
  intro A B
  have works : DoesBoth ⟨4, 3, b * a⟩ A B := by
    rintro ⟨n, v⟩
    by_cases h : n = 3
    · subst h
      rw [show A.run ⟨3, v⟩ = _ from run_some A v, Option.bind_some,
        show B.run ⟨A.rows, _⟩ = _ from run_some B _]
      refine (run_some ⟨4, 3, b * a⟩ v).trans ?_
      rw [← Matrix.mulVec_mulVec]
    · rw [run_none A h, run_none _ h]
      rfl
  have only : ∀ P : Table, DoesBoth P A B → P = ⟨4, 3, b * a⟩ := by
    rintro ⟨r, c, p⟩ hP
    have eq : ∀ v, Table.run ⟨r, c, p⟩ v = Table.run ⟨4, 3, b * a⟩ v :=
      fun v => (hP v).trans (works v).symm
    have hc : c = 3 := by
      by_contra h
      have := eq ⟨c, 0⟩
      rw [run_some ⟨r, c, p⟩ 0, run_none ⟨4, 3, b * a⟩ h] at this
      cases this
    subst hc
    have both : ∀ v, (⟨r, p.mulVec v⟩ : Column) = ⟨4, (b * a).mulVec v⟩ := fun v =>
      Option.some.inj ((run_some ⟨r, 3, p⟩ v).symm.trans
        ((eq ⟨3, v⟩).trans (run_some ⟨4, 3, b * a⟩ v)))
    obtain rfl : r = 4 := congrArg Sigma.fst (both 0)
    have : p = b * a := Matrix.ext_of_mulVec_single fun j =>
      eq_of_heq (Sigma.mk.inj (both (Pi.single j 1))).2
    rw [this]
  have never : ∀ v, (B.run v).bind A.run = none := by
    rintro ⟨n, v⟩
    by_cases h : n = 2
    · subst h
      rw [show B.run ⟨2, v⟩ = _ from run_some B v, Option.bind_some]
      exact run_none A (by decide : (4 : ℕ) ≠ 3) _
    · rw [run_none B h]
      rfl
  refine ⟨⟨_, works, only⟩, fun P hP => ?_, works, never, ?_⟩
  · rw [only P hP]
    exact ⟨rfl, rfl⟩
  · rintro ⟨P, hP⟩
    have := (hP ⟨P.cols, 0⟩).trans (never _)
    rw [run_some] at this
    cases this

/-! ### With the laws alone -/

/-- An arrow of a category together with the object where it begins and the object where it ends. -/
structure AnyArrow (C : Type*) [Category C] where
  start : C
  stop : C
  arrow : start ⟶ stop

/-- `f` with its ends. -/
def withEnds {C : Type*} [Category C] {A B : C} (f : A ⟶ B) : AnyArrow C := ⟨A, B, f⟩

/-- Arrows, listed in the order in which they are done, can be composed: each one begins where the one
before it ends. -/
def Defined {C : Type*} [Category C] (l : List (AnyArrow C)) : Prop :=
  l.IsChain fun f g => f.stop = g.start

/-- Drill `dev.cat.products.arrows.one-after-another/which-make-sense`, for every category, any three
different objects and any arrows `f : A → B`, `g : B → C`, `h : C → A`. The lists are in the order in which
the arrows are done. `h ∘ g ∘ f` and `g ∘ f ∘ h` are defined, `f ∘ g` and `g ∘ h ∘ f` are not. The first
goes from `A` to `A` and the third from `C` to `C`. `g` ends at `C`, where `f` does not begin, and `f` ends
at `B`, where `h` does not begin. -/
theorem which_make_sense {Ob : Type*} [Category Ob] {A B C : Ob}
    (_ : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ A) :
    (Defined [withEnds f, withEnds g, withEnds h] ∧ ¬ Defined [withEnds g, withEnds f] ∧
      Defined [withEnds h, withEnds f, withEnds g] ∧
      ¬ Defined [withEnds f, withEnds h, withEnds g]) ∧
    ((∃ k : A ⟶ A, k = (f ≫ g) ≫ h ∧ k = f ≫ g ≫ h) ∧
      ∃ k : C ⟶ C, k = (h ≫ f) ≫ g ∧ k = h ≫ f ≫ g) ∧
    ((withEnds g).stop = C ∧ (withEnds f).start ≠ C) ∧
    ((withEnds f).stop = B ∧ (withEnds h).start ≠ B) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨⟨_, rfl, Category.assoc _ _ _⟩, ⟨_, rfl, Category.assoc _ _ _⟩⟩,
    ⟨rfl, hAC⟩, rfl, hBC.symm⟩
  · simp [Defined, withEnds]
  · simpa [Defined, withEnds] using hAC.symm
  · simp [Defined, withEnds]
  · simp [Defined, withEnds, hBC]

/-- Drill `dev.cat.products.arrows.one-after-another/twice-is-once`. It is not true in every category that
an arrow `i : A → A` with `i ∘ i = i` is the identity. In the category of sets let `i` send `0` and `1` to
`0`: then `i ∘ i = i`, and `i` sends `1` to something else. In every category `i : A → A` is the identity
exactly when it changes no arrow that ends at `A`. -/
theorem twice_is_once :
    (¬ ∀ (C : Type 1) [Category.{0} C] (A : C) (i : A ⟶ A), i ≫ i = i → i = 𝟙 A) ∧
    (let i : Fin 2 → Fin 2 := fun _ => 0;
      i ∘ i = i ∧ i 1 ≠ 1 ∧ (↾i : (Fin 2 : Type) ⟶ Fin 2) ≫ ↾i = ↾i ∧
        (↾i : (Fin 2 : Type) ⟶ Fin 2) ≠ 𝟙 (Fin 2 : Type)) ∧
    (∀ (C : Type*) [Category C] (A : C) (i : A ⟶ A),
      (∀ (X : C) (f : X ⟶ A), f ≫ i = f) ↔ i = 𝟙 A) := by
  have ne : (↾(fun _ => 0 : Fin 2 → Fin 2) : (Fin 2 : Type) ⟶ Fin 2) ≠ 𝟙 (Fin 2 : Type) := by
    intro h
    have := congrArg (fun k : (Fin 2 : Type) ⟶ Fin 2 => k 1) h
    exact absurd this (by decide : (0 : Fin 2) ≠ 1)
  refine ⟨fun h => ne (h Type (Fin 2) _ rfl), ⟨rfl, by decide, rfl, ne⟩, fun C _ A i => ⟨fun h => ?_, ?_⟩⟩
  · rw [← h A (𝟙 A), Category.id_comp]
  · rintro rfl X f
    exact Category.comp_id f

/-! ### What may be missing? -/

/-- The functions in `S`, from the set of real numbers to itself, are the arrows of a category with this
one object, composed as functions. -/
def OnReals (S : Set (ℝ → ℝ)) : Prop :=
  FormsCategory (fun _ : Unit => ℝ) (fun _ _ f => f ∈ S)

/-- In words: some function in `S` changes no function in `S`, on either side, and `S` contains with two
functions their composite. -/
theorem onReals_iff (S : Set (ℝ → ℝ)) :
    OnReals S ↔ (∃ e ∈ S, ∀ f ∈ S, e ∘ f = f ∧ f ∘ e = f) ∧ ∀ f ∈ S, ∀ g ∈ S, g ∘ f ∈ S := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨⟨(K.id ()).fn, (K.id ()).adm, fun f hf => ⟨?_, ?_⟩⟩, fun f hf g hg => ?_⟩
    · exact (hK () () () ⟨f, hf⟩ (K.id ())).symm.trans (congrArg Arrow.fn (K.comp_id _))
    · exact (hK () () () (K.id ()) ⟨f, hf⟩).symm.trans (congrArg Arrow.fn (K.id_comp _))
    · have := (K.comp (a := ()) (b := ()) (c := ()) ⟨f, hf⟩ ⟨g, hg⟩).adm
      rwa [hK] at this
  · rintro ⟨⟨e, he, h⟩, hS⟩
    exact ⟨{ id := fun _ => ⟨e, he⟩
             comp := fun f g => ⟨g.fn ∘ f.fn, hS _ f.adm _ g.adm⟩
             id_comp := fun f => Arrow.eq fun x => congrFun (h _ f.adm).2 x
             comp_id := fun f => Arrow.eq fun x => congrFun (h _ f.adm).1 x
             assoc := fun _ _ _ => rfl }, fun _ _ _ _ _ => rfl⟩

/-- Drill `dev.cat.products.arrows.one-after-another/which-functions`. The functions that keep `≤`
(option 0) and those with `f(x) ≥ x` (option 2) form a category; those that reverse `≤` (option 1), those
with `f(x) ≥ 0` (option 3) and those with `|f(x) - x| ≤ 1` (option 4) do not. In options 0 and 2 the
function `x ↦ x` is allowed and with two functions their composite. In options 1 and 3 it is not allowed,
and no allowed function changes nothing in its place. Two functions that reverse `≤` keep it, one after
the other. In option 4 `x ↦ x` and `x ↦ x + 1` are allowed, and `x ↦ x + 2` is not. -/
theorem which_functions :
    let S0 : Set (ℝ → ℝ) := {f | ∀ x y, x ≤ y → f x ≤ f y}
    let S1 : Set (ℝ → ℝ) := {f | ∀ x y, x ≤ y → f x ≥ f y}
    let S2 : Set (ℝ → ℝ) := {f | ∀ x, f x ≥ x}
    let S3 : Set (ℝ → ℝ) := {f | ∀ x, f x ≥ 0}
    let S4 : Set (ℝ → ℝ) := {f | ∀ x, |f x - x| ≤ 1}
    (OnReals S0 ∧ ¬ OnReals S1 ∧ OnReals S2 ∧ ¬ OnReals S3 ∧ ¬ OnReals S4) ∧
    (((fun x => x) ∈ S0 ∧ ∀ f ∈ S0, ∀ g ∈ S0, g ∘ f ∈ S0) ∧
      ((fun x => x) ∈ S2 ∧ ∀ f ∈ S2, ∀ g ∈ S2, g ∘ f ∈ S2)) ∧
    (((fun x => x) ∉ S1 ∧ ¬ ∃ e ∈ S1, ∀ f ∈ S1, e ∘ f = f ∧ f ∘ e = f) ∧
      ((fun x => x) ∉ S3 ∧ ¬ ∃ e ∈ S3, ∀ f ∈ S3, e ∘ f = f ∧ f ∘ e = f)) ∧
    (∀ f ∈ S1, ∀ g ∈ S1, g ∘ f ∈ S0) ∧
    ((fun x => x) ∈ S4 ∧ (fun x => x + 1) ∈ S4 ∧
      (fun x : ℝ => x + 1) ∘ (fun x => x + 1) = (fun x => x + 2) ∧ (fun x => x + 2) ∉ S4) := by
  intro S0 S1 S2 S3 S4
  have h0 : (fun x => x) ∈ S0 ∧ ∀ f ∈ S0, ∀ g ∈ S0, g ∘ f ∈ S0 :=
    ⟨fun _ _ h => h, fun f hf g hg x y h => hg _ _ (hf x y h)⟩
  have h2 : (fun x => x) ∈ S2 ∧ ∀ f ∈ S2, ∀ g ∈ S2, g ∘ f ∈ S2 :=
    ⟨fun _ => le_rfl, fun f hf g hg x => (hf x).trans (hg _)⟩
  have h1 : (fun x => x) ∉ S1 := fun h => by
    have := h 0 1 zero_le_one
    norm_num at this
  have h3 : (fun x => x) ∉ S3 := fun h => by
    have := h (-1)
    norm_num at this
  have n1 : ¬ ∃ e ∈ S1, ∀ f ∈ S1, e ∘ f = f ∧ f ∘ e = f := by
    rintro ⟨e, he, h⟩
    have neg : (fun x : ℝ => -x) ∈ S1 := fun x y hxy => neg_le_neg hxy
    refine h1 ?_
    convert he using 1
    funext x
    have := congrFun (h _ neg).1 (-x)
    simpa using this.symm
  have n3 : ¬ ∃ e ∈ S3, ∀ f ∈ S3, e ∘ f = f ∧ f ∘ e = f := by
    rintro ⟨e, he, h⟩
    refine h3 ?_
    convert he using 1
    funext x
    exact (Real.exp_injective (congrFun (h Real.exp fun x => (Real.exp_pos x).le).2 x)).symm
  have i4 : (fun x => x) ∈ S4 := fun x => by simp
  have a4 : (fun x => x + 1) ∈ S4 := fun x => by simp
  have b4 : (fun x => x + 2) ∉ S4 := fun h => by
    have := h 0
    norm_num at this
  have two : (fun x : ℝ => x + 1) ∘ (fun x => x + 1) = (fun x => x + 2) := by
    funext x
    simp only [Function.comp]
    ring
  simp only [onReals_iff]
  refine ⟨⟨⟨⟨_, h0.1, fun _ _ => ⟨rfl, rfl⟩⟩, h0.2⟩, fun h => n1 h.1,
    ⟨⟨_, h2.1, fun _ _ => ⟨rfl, rfl⟩⟩, h2.2⟩, fun h => n3 h.1, fun h => b4 ?_⟩,
    ⟨h0, h2⟩, ⟨⟨h1, n1⟩, h3, n3⟩, fun f hf g hg x y hxy => hg _ _ (hf x y hxy), i4, a4, two, b4⟩
  rw [← two]
  exact h.2 _ a4 _ a4

/-- Drill `dev.cat.products.arrows.one-after-another/at-most-double`. The objects are all sets of real
numbers. The maps with `|f(x) - f(y)| ≤ 2|x - y|` do not form a category. The identity maps are allowed;
`x ↦ 2x` is allowed on the set of all real numbers, and twice this map is `x ↦ 4x`, which is not. With
`|f(x) - f(y)| ≤ |x - y|` it is a category, and also with `|f(x) - f(y)| ≤ c|x - y|` for some number `c`
that may depend on the map. -/
theorem at_most_double :
    let D : ∀ A B : Set ℝ, (A → B) → Prop :=
      fun _ _ f => ∀ x y, |(f x : ℝ) - f y| ≤ 2 * |(x : ℝ) - y|
    let double : ↥(Set.univ : Set ℝ) → ↥(Set.univ : Set ℝ) := fun x => ⟨2 * x, trivial⟩
    ¬ FormsCategory (fun A : Set ℝ => A) D ∧
    (∀ A, D A A fun x => x) ∧ D _ _ double ∧ (∀ x, ((double ∘ double) x : ℝ) = 4 * x) ∧
    ¬ D _ _ (double ∘ double) ∧
    FormsCategory (fun A : Set ℝ => A) (fun _ _ f => ∀ x y, |(f x : ℝ) - f y| ≤ |(x : ℝ) - y|) ∧
    FormsCategory (fun A : Set ℝ => A)
      (fun _ _ f => ∃ c : ℝ, ∀ x y, |(f x : ℝ) - f y| ≤ c * |(x : ℝ) - y|) := by
  intro D double
  have hd : D _ _ double := fun x y => by
    change |2 * (x : ℝ) - 2 * y| ≤ _
    rw [← mul_sub, abs_mul, abs_two]
  have four : ∀ x, ((double ∘ double) x : ℝ) = 4 * x := fun x => by
    change 2 * (2 * (x : ℝ)) = _
    ring
  have hdd : ¬ D _ _ (double ∘ double) := fun h => by
    have := h ⟨1, trivial⟩ ⟨0, trivial⟩
    rw [four, four] at this
    norm_num at this
  refine ⟨?_, fun A x y => ?_, hd, four, hdd, formsCategory ⟨fun A x y => le_rfl, ?_⟩,
    formsCategory ⟨fun A => ⟨1, fun x y => (one_mul _).ge⟩, ?_⟩⟩
  · rintro ⟨K, hK⟩
    refine hdd ?_
    have := (K.comp (a := Set.univ) (b := Set.univ) (c := Set.univ) ⟨double, hd⟩ ⟨double, hd⟩).adm
    rwa [hK] at this
  · have := abs_nonneg ((x : ℝ) - y)
    linarith
  · exact fun A B C f g hf hg x y => (hg _ _).trans (hf x y)
  · rintro A B C f g ⟨c, hf⟩ ⟨d, hg⟩
    refine ⟨|d| * c, fun x y => (hg _ _).trans ?_⟩
    calc d * |(f x : ℝ) - f y| ≤ |d| * |(f x : ℝ) - f y| :=
          mul_le_mul_of_nonneg_right (le_abs_self d) (abs_nonneg _)
      _ ≤ |d| * (c * |(x : ℝ) - y|) := mul_le_mul_of_nonneg_left (hf x y) (abs_nonneg d)
      _ = |d| * c * |(x : ℝ) - y| := (mul_assoc _ _ _).symm

/-! ### Ways and facts -/

/-- The three languages. -/
inductive Language | p | q | r
  deriving DecidableEq, Fintype

/-- The two towns. -/
inductive Town | u | v
  deriving DecidableEq, Fintype

/-- Who speaks what. The persons `1`, `2`, `3` are `0`, `1`, `2` in `Fin 3`. -/
def speaks : Fin 3 → Language → Bool
  | 0, .p => true
  | 0, .q => true
  | 1, .q => true
  | 1, .r => true
  | _, _ => false

/-- What is spoken where. -/
def spokenIn : Language → Town → Bool
  | .p, .u => true
  | .q, .u => true
  | .q, .v => true
  | .r, .v => true
  | _, _ => false

/-- The ways from a person to a town: the languages that this person speaks and that are spoken there. -/
abbrev Way (a : Fin 3) (t : Town) : Type := {l : Language // speaks a l ∧ spokenIn l t}

/-- Drill `dev.cat.products.arrows.one-after-another/ways-and-pairs`. There are `2` ways from `1` to `u`,
`6` ways in all, and `4` pairs of a person and a town with a way. From `1` there are `2` ways to `u` and `1`
to `v`, from `2` there are `1` and `2`, and from `3` none. The pairs with a way are those that belong to
the composite of the two relations. -/
theorem ways_and_pairs :
    (Fintype.card (Way 0 .u) = 2 ∧ Fintype.card (Σ x : Fin 3 × Town, Way x.1 x.2) = 6 ∧
      Fintype.card {x : Fin 3 × Town // ∃ l, speaks x.1 l ∧ spokenIn l x.2} = 4) ∧
    (Fintype.card (Way 0 .u) = 2 ∧ Fintype.card (Way 0 .v) = 1 ∧ Fintype.card (Way 1 .u) = 1 ∧
      Fintype.card (Way 1 .v) = 2 ∧ ∀ t, Fintype.card (Way 2 t) = 0) ∧
    (∀ a t, after (fun l t => spokenIn l t = true) (fun a l => speaks a l = true) a t ↔
      (a, t) = (0, .u) ∨ (a, t) = (0, .v) ∨ (a, t) = (1, .u) ∨ (a, t) = (1, .v)) := by
  unfold after
  decide

/-- Drill `dev.cat.products.arrows.one-after-another/back-and-forth`. `r a b` is `a ∼ b`, and `Arr r a b`
has one element if `a ∼ b` and none otherwise.
The claim is false: on the integers let `a ∼ b` mean that both are even; the two properties hold, these are
not the arrows of a category, and `1 ∼ 1` is false.
Lines 0 and 1 are right for every such relation: with `a → b` and `b → c` there is exactly one arrow
`a → c`, any two arrows with the same ends are equal, and as soon as every element has an arrow to itself
there is a category.
Line 2 is the one that does not follow: in the example there is no `b` with `1 ∼ b`.
Line 3 follows from line 2: `a ∼ b` gives `b ∼ a` and `a ∼ a`. In all, these are the arrows of a category
exactly when each `a` has some `b` with `a ∼ b`. -/
theorem back_and_forth :
    (let e : ℤ → ℤ → Prop := fun a b => Even a ∧ Even b;
      (∀ a b, e a b → e b a) ∧ (∀ a b c, e a b → e b c → e a c) ∧ ¬ Nonempty (CatOn (Arr e)) ∧
        ¬ e 1 1 ∧ ¬ ∃ b, e 1 b) ∧
    (∀ (X : Type*) (r : X → X → Prop), (∀ a b, r a b → r b a) → (∀ a b c, r a b → r b c → r a c) →
      (∀ a b c, Arr r a b → Arr r b c → ∃! _ : Arr r a c, True) ∧
      ((∀ a b (f g : Arr r a b), f = g) ∧
        ((∀ a, Nonempty (Arr r a a)) → Nonempty (CatOn (Arr r)))) ∧
      (∀ a b, r a b → r b a ∧ r a a) ∧
      (Nonempty (CatOn (Arr r)) ↔ ∀ a, ∃ b, r a b)) := by
  constructor
  · intro e
    have h1 : ¬ ∃ b, e 1 b := fun ⟨_, h, _⟩ => absurd h (by decide)
    exact ⟨fun _ _ h => ⟨h.2, h.1⟩, fun _ _ _ h k => ⟨h.1, k.2⟩,
      fun ⟨K⟩ => h1 ⟨1, (K.id 1).holds⟩, fun h => h1 ⟨1, h⟩, h1⟩
  · intro X r symm trans
    have make : (∀ a, Nonempty (Arr r a a)) → Nonempty (CatOn (Arr r)) :=
      fun h => ⟨thinCat (fun a => exists_arrow.1 (h a)) trans⟩
    have self : ∀ a b, r a b → r b a ∧ r a a := fun a b h =>
      ⟨symm a b h, trans a b a h (symm a b h)⟩
    exact ⟨fun a b c f g => ⟨⟨trans a b c f.holds g.holds⟩, trivial, fun _ _ => ends _ _⟩,
      ⟨fun _ _ => ends, make⟩, self,
      fun ⟨K⟩ a => ⟨a, (K.id a).holds⟩, fun h => make fun a =>
        (h a).elim fun b hb => ⟨⟨(self a b hb).2⟩⟩⟩

/-! ### How much is left open? -/

/-- A way of saying what the composites are, for given objects, arrows and identities, so that a category
results. `comp f g` is first `f`, then `g`. -/
structure Completion {Ob : Type} (Hom : Ob → Ob → Type) (one : ∀ A, Hom A A) where
  comp : ∀ A B C, Hom A B → Hom B C → Hom A C
  one_first : ∀ A B (f : Hom A B), comp A A B (one A) f = f
  one_last : ∀ A B (f : Hom A B), comp A B B f (one B) = f
  brackets : ∀ A B C D (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp A C D (comp A B C f g) h = comp A B D f (comp B C D g h)

theorem Completion.eq {Ob : Type} {Hom : Ob → Ob → Type} {one : ∀ A, Hom A A}
    {K L : Completion Hom one} (h : ∀ A B C f g, K.comp A B C f g = L.comp A B C f g) : K = L := by
  obtain ⟨k, _, _, _⟩ := K
  obtain ⟨l, _, _, _⟩ := L
  obtain rfl : k = l := by
    funext A B C f g
    exact h A B C f g
  rfl

/-- The arrows `1` and `a` of the first case. -/
inductive OneA | one | a
  deriving DecidableEq, Fintype

/-- The objects `X` and `Y` of the other two cases. -/
inductive XY | X | Y

/-- The arrows of the second case. -/
inductive Parallel : XY → XY → Type
  | oneX : Parallel .X .X
  | oneY : Parallel .Y .Y
  | first : Parallel .X .Y
  | second : Parallel .X .Y

/-- The arrows of the third case. `out` is the arrow `f` and `back` the arrow `g`. -/
inductive ThereAndBack : XY → XY → Type
  | oneX : ThereAndBack .X .X
  | oneY : ThereAndBack .Y .Y
  | out : ThereAndBack .X .Y
  | back : ThereAndBack .Y .X

/-- The identities of the second case. -/
def Parallel.one : ∀ A, Parallel A A
  | .X => .oneX
  | .Y => .oneY

/-- The identities of the third case. -/
def ThereAndBack.one : ∀ A, ThereAndBack A A
  | .X => .oneX
  | .Y => .oneY

/-- The first case with `x` as the composite of `a` with itself. -/
def withSquare (x : OneA) : Completion (fun _ _ : Unit => OneA) (fun _ => .one) where
  comp _ _ _ f g := match f, g with
    | .one, g => g
    | .a, .one => .a
    | .a, .a => x
  one_first _ _ _ := rfl
  one_last _ _ f := by cases f <;> rfl
  brackets _ _ _ _ f g h := by cases x <;> cases f <;> cases g <;> cases h <;> rfl

/-- In the first case the composite of `a` with itself decides everything, and it can be `1` or `a`. -/
def squareEquiv : Completion (fun _ _ : Unit => OneA) (fun _ => .one) ≃ OneA where
  toFun K := K.comp () () () .a .a
  invFun := withSquare
  left_inv K := Completion.eq fun A B C f g => by
    cases f
    · exact (K.one_first A C g).symm
    · cases g
      · exact (K.one_last A C .a).symm
      · rfl
  right_inv _ := rfl

/-- In the second case the composites are forced. -/
def parallel : Completion Parallel Parallel.one where
  comp _ _ _ f g := match f, g with
    | .oneX, g => g
    | .oneY, g => g
    | .first, .oneY => .first
    | .second, .oneY => .second
  one_first A _ _ := by cases A <;> rfl
  one_last _ _ f := by cases f <;> rfl
  brackets _ _ _ _ f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- In the third case the composites are forced. -/
def thereAndBack : Completion ThereAndBack ThereAndBack.one where
  comp _ _ _ f g := match f, g with
    | .oneX, g => g
    | .oneY, g => g
    | .out, .oneY => .out
    | .back, .oneX => .back
    | .out, .back => .oneX
    | .back, .out => .oneY
  one_first A _ _ := by cases A <;> rfl
  one_last _ _ f := by cases f <;> rfl
  brackets _ _ _ _ f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- Drill `dev.cat.products.arrows.one-after-another/how-many-completions`. A completion says what each
composite is, so that the laws hold. There are `2` for one object with the arrows `1` and `a`, `1` for two
parallel arrows, and `1` for an arrow in each direction. In the first case `a ∘ a` can be `1` and can be
`a`. In the second case of any two arrows that can be composed one is an identity. In the third case
always `g ∘ f = 1_X` and `f ∘ g = 1_Y`, and `1_X` is the only arrow from `X` to `X`, `1_Y` the only one from
`Y` to `Y`. -/
theorem how_many_completions :
    (Nat.card (Completion (fun _ _ : Unit => OneA) (fun _ => .one)) = 2 ∧
      Nat.card (Completion Parallel Parallel.one) = 1 ∧
      Nat.card (Completion ThereAndBack ThereAndBack.one) = 1) ∧
    (∀ x : OneA, ∃ K : Completion (fun _ _ : Unit => OneA) (fun _ => .one),
      K.comp () () () .a .a = x) ∧
    (∀ A B C (f : Parallel A B) (g : Parallel B C),
      (∃ h : A = B, h ▸ f = Parallel.one B) ∨ ∃ h : C = B, h ▸ g = Parallel.one B) ∧
    ((∀ k : ThereAndBack .X .X, k = .oneX) ∧ (∀ k : ThereAndBack .Y .Y, k = .oneY) ∧
      ∀ K : Completion ThereAndBack ThereAndBack.one,
        K.comp _ _ _ .out .back = .oneX ∧ K.comp _ _ _ .back .out = .oneY) := by
  have hX : ∀ k : ThereAndBack .X .X, k = .oneX := by rintro ⟨⟩; rfl
  have hY : ∀ k : ThereAndBack .Y .Y, k = .oneY := by rintro ⟨⟩; rfl
  have two : ∀ K : Completion Parallel Parallel.one, K = parallel := fun K =>
    Completion.eq fun A B C f g => by
      cases f with
      | oneX => exact K.one_first .X C g
      | oneY => exact K.one_first .Y C g
      | first => cases g; exact K.one_last .X .Y .first
      | second => cases g; exact K.one_last .X .Y .second
  have three : ∀ K : Completion ThereAndBack ThereAndBack.one, K = thereAndBack := fun K =>
    Completion.eq fun A B C f g => by
      cases f with
      | oneX => exact K.one_first .X C g
      | oneY => exact K.one_first .Y C g
      | out =>
        cases g with
        | oneY => exact K.one_last .X .Y .out
        | back => exact hX _
      | back =>
        cases g with
        | oneX => exact K.one_last .Y .X .back
        | out => exact hY _
  refine ⟨⟨?_, ?_, ?_⟩, fun x => ⟨withSquare x, rfl⟩, ?_, hX, hY, fun K => ⟨hX _, hY _⟩⟩
  · rw [Nat.card_congr squareEquiv, Nat.card_eq_fintype_card]
    rfl
  · exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun K L => (two K).trans (two L).symm⟩, ⟨parallel⟩⟩
  · exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun K L => (three K).trans (three L).symm⟩, ⟨thereAndBack⟩⟩
  · intro A B C f g
    cases f with
    | oneX => exact .inl ⟨rfl, rfl⟩
    | oneY => exact .inl ⟨rfl, rfl⟩
    | first => cases g; exact .inr ⟨rfl, rfl⟩
    | second => cases g; exact .inr ⟨rfl, rfl⟩

/-- With one object and the numbers `0, 1, 2, …` as its arrows, the rule `op` for the composites gives a
category, for some choice of the identity. -/
def GivesCategory (op : ℕ → ℕ → ℕ) : Prop :=
  ∃ K : CatOn (fun _ _ : Unit => ℕ), ∀ m n : ℕ, K.comp (a := ()) (b := ()) (c := ()) m n = op m n

/-- In words: the brackets do not matter, and some number changes nothing, on either side. -/
theorem givesCategory_iff (op : ℕ → ℕ → ℕ) :
    GivesCategory op ↔
      (∀ l m n, op (op l m) n = op l (op m n)) ∧ ∃ e, ∀ n, op e n = n ∧ op n e = n := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨fun l m n => ?_, K.id (), fun n => ⟨?_, ?_⟩⟩
    · simpa only [hK] using K.assoc (a := ()) (b := ()) (c := ()) (d := ()) l m n
    · exact (hK _ _).symm.trans (K.id_comp (a := ()) (b := ()) n)
    · exact (hK _ _).symm.trans (K.comp_id (a := ()) (b := ()) n)
  · rintro ⟨h, e, he⟩
    exact ⟨{ id := fun _ => e
             comp := fun m n => op m n
             id_comp := fun n => (he n).1
             comp_id := fun n => (he n).2
             assoc := fun l m n => h l m n }, fun _ _ => rfl⟩

/-- Drill `dev.cat.products.arrows.one-after-another/numbers-as-arrows`. The sum, the product and the
larger of two numbers give a category; the smaller and the difference do not. The identity is `0` for the
sum and the larger number, and `1` for the product. For the smaller number the brackets do not matter, but
no number `e` gives `n` together with every `n`, since it fails for `n = e + 1`. For the difference `0`
is an identity, but `1, 1, 2` gives `2` with one way of setting brackets and `0` with the other. All five
rules give the same for `m, n` and for `n, m`, so it does not matter which arrow comes first. -/
theorem numbers_as_arrows :
    let diff : ℕ → ℕ → ℕ := fun m n => ((m : ℤ) - n).natAbs
    (GivesCategory (fun m n => m + n) ∧ GivesCategory (fun m n => m * n) ∧
      GivesCategory (fun m n => max m n) ∧ ¬ GivesCategory (fun m n => min m n) ∧
      ¬ GivesCategory diff) ∧
    (∀ n, (0 + n = n ∧ n + 0 = n) ∧ (max 0 n = n ∧ max n 0 = n) ∧ 1 * n = n ∧ n * 1 = n) ∧
    ((∀ l m n : ℕ, min (min l m) n = min l (min m n)) ∧ ∀ e : ℕ, min e (e + 1) ≠ e + 1) ∧
    ((∀ n, diff 0 n = n ∧ diff n 0 = n) ∧ diff (diff 1 1) 2 = 2 ∧ diff 1 (diff 1 2) = 0) ∧
    (∀ m n : ℕ, m + n = n + m ∧ m * n = n * m ∧ max m n = max n m ∧ min m n = min n m ∧
      diff m n = diff n m) := by
  intro diff
  have hmin : ∀ e : ℕ, min e (e + 1) ≠ e + 1 := fun e => by omega
  simp only [givesCategory_iff]
  refine ⟨⟨⟨Nat.add_assoc, 0, fun n => ⟨Nat.zero_add n, rfl⟩⟩,
    ⟨Nat.mul_assoc, 1, fun n => ⟨Nat.one_mul n, Nat.mul_one n⟩⟩,
    ⟨fun l m n => max_assoc l m n, 0, fun n => ⟨by omega, by omega⟩⟩,
    fun ⟨_, e, he⟩ => hmin e (he (e + 1)).1, fun h => absurd (h.1 1 1 2) (by decide)⟩,
    fun n => by omega, ⟨fun l m n => min_assoc l m n, hmin⟩,
    ⟨fun n => by simp only [diff]; omega, by decide, by decide⟩, fun m n => ?_⟩
  refine ⟨Nat.add_comm m n, Nat.mul_comm m n, max_comm m n, min_comm m n, ?_⟩
  simp only [diff]
  omega

end Arche.Drills.Items.OneAfterAnother
