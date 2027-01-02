import Arche.Lessons.Next.N6Glue.Loop
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
Making objects of small finite categories equal: x.cat.glue.small-category.solution. The notation is
that of `Loop`. The letters are the elements of `Bool`: `false` is the first and `true` the second.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.SmallCategory

open CategoryTheory Loop Limits

universe w v u

/-! ### (a) Two parallel arrows -/

section PartA
variable {M : Type u} [Monoid M]

/-- The functor that sends `f` and `g` to the two letters. -/
def twoArrows : WalkingParallelPair ⥤ SingleObj (FreeMonoid Bool) :=
  parallelPair (X := SingleObj.star _) (Y := SingleObj.star _) (.of false) (.of true)

/-- A functor on the category of (a) is determined by the values of `f` and `g`. -/
theorem determinedByPair (m m' : WalkingParallelPair ⥤ SingleObj M)
    (hf : val m WalkingParallelPairHom.left = val m' WalkingParallelPairHom.left)
    (hg : val m WalkingParallelPairHom.right = val m' WalkingParallelPairHom.right) :
    ∀ (i j : WalkingParallelPair) (f : i ⟶ j), val m f = val m' f := by
  intro i j f
  cases f
  · exact hf
  · exact hg
  · exact (val_id m _).trans (val_id m' _).symm

/-- Step 1. The result is the monoid of words in two letters. -/
theorem partA : IsCoequaliser.{w, v} (point WalkingParallelPair.zero) (point .one) twoArrows := by
  refine ⟨(point_iff _ _ _).2 rfl, fun C _ k hk => ?_⟩
  rw [point_iff] at hk
  have all (i : WalkingParallelPair) : k.obj i = k.obj .zero := by
    cases i
    exacts [rfl, hk.symm]
  refine factor twoArrows .zero k (fun y z => (all y).trans (all z).symm) fun N _ m => ?_
  obtain ⟨φ, hφ, unique⟩ := words fun l : Bool =>
    bif l then val m WalkingParallelPairHom.right else val m WalkingParallelPairHom.left
  exact ⟨φ, determinedByPair (twoArrows ⋙ φ.toFunctor) m (hφ false) (hφ true),
    fun ψ hψ => unique ψ fun l => by
      cases l
      exacts [hψ _ _ WalkingParallelPairHom.left, hψ _ _ WalkingParallelPairHom.right]⟩

end PartA

/-! ### (b) Two consecutive arrows -/

section PartB
variable {M : Type u} [Monoid M]

/-- The arrows `a : A → B` and `b : B → C` of the category of (b), which is the ordered set
`A < B < C`. -/
def a₃ : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
@[inherit_doc a₃] def b₃ : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)

/-- The arrows are the identities, `a`, `b` and `b ∘ a`. -/
theorem arrowsOfThree {P : ∀ i j : Fin 3, (i ⟶ j) → Prop} (id : ∀ i, P i i (𝟙 i)) (ha : P 0 1 a₃)
    (hb : P 1 2 b₃) (hba : P 0 2 (a₃ ≫ b₃)) : ∀ i j (f : i ⟶ j), P i j f := by
  intro i j f
  have hij := leOfHom f
  fin_cases i <;> fin_cases j
  · exact id 0
  · exact ha
  · exact hba
  · exact absurd hij (by decide)
  · exact id 1
  · exact hb
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact id 2

/-- A functor on the category of (b) is determined by the values of `a` and `b`: the value of `b ∘ a`
is no further choice. -/
theorem determinedByAB (m m' : Fin 3 ⥤ SingleObj M) (ha : val m a₃ = val m' a₃)
    (hb : val m b₃ = val m' b₃) : ∀ (i j : Fin 3) (f : i ⟶ j), val m f = val m' f :=
  arrowsOfThree (P := fun _ _ f => val m f = val m' f) (fun i => by rw [val_id, val_id]) ha hb
    (by rw [val_comp, val_comp, ha, hb])

/-- The functor that sends `a` and `b` to the two letters. -/
def twoSteps : Fin 3 ⥤ SingleObj (FreeMonoid Bool) :=
  ComposableArrows.mk₂ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _) (X₂ := SingleObj.star _)
    (.of false) (.of true)

theorem twoSteps_ba : val twoSteps (a₃ ≫ b₃) = .of true * .of false := val_comp _ _ _

/-- Step 2. The result is the monoid of words in the letters `a` and `b`. -/
theorem partB : IsCoequaliser.{w, v} (first (Fin 3)) (second (Fin 3)) twoSteps := by
  refine ⟨(all_iff _).2 fun _ _ => rfl, fun C _ k hk => ?_⟩
  refine factor twoSteps 0 k ((all_iff k).1 hk) fun N _ m => ?_
  obtain ⟨φ, hφ, unique⟩ := words fun l : Bool => bif l then val m b₃ else val m a₃
  exact ⟨φ, determinedByAB (twoSteps ⋙ φ.toFunctor) m (hφ false) (hφ true),
    fun ψ hψ => unique ψ fun l => by
      cases l
      exacts [hψ _ _ a₃, hψ _ _ b₃]⟩

end PartB

/-! ### (c) Only the ends become equal -/

section PartC

/-- The two objects of the quotient in (c): `A`, which is also `C`, and `B`. -/
inductive Two : Type
  | A
  | B
  deriving DecidableEq, Fintype

/-- The words in which `a : A → B` and `b : B → A` alternate, with an empty word at each object. A word
is written in the order in which its arrows are carried out: the next letter after a word that ends at
`A` is `a`, and after one that ends at `B` it is `b`. -/
inductive Word : Two → Two → Type
  | empty (X : Two) : Word X X
  | thenA {X : Two} (l : Word X .A) : Word X .B
  | thenB {X : Two} (l : Word X .B) : Word X .A

namespace Word

/-- Composition writes words one after the other. -/
def append {X Y : Two} (l : Word X Y) : ∀ {Z : Two}, Word Y Z → Word X Z
  | _, empty _ => l
  | _, thenA l' => thenA (append l l')
  | _, thenB l' => thenB (append l l')

/-- The number of letters. -/
def length {X : Two} : ∀ {Y : Two}, Word X Y → ℕ
  | _, empty _ => 0
  | _, thenA l => length l + 1
  | _, thenB l => length l + 1

theorem empty_append {X Y : Two} (l : Word X Y) : append (empty X) l = l := by
  induction l with
  | empty => rfl
  | thenA l ih => exact congrArg thenA ih
  | thenB l ih => exact congrArg thenB ih

theorem append_assoc {W X Y Z : Two} (l : Word W X) (l' : Word X Y) (l'' : Word Y Z) :
    append (append l l') l'' = append l (append l' l'') := by
  induction l'' with
  | empty => rfl
  | thenA l ih => exact congrArg thenA ih
  | thenB l ih => exact congrArg thenB ih

end Word

/-- The category `𝒬` of (c). -/
instance : SmallCategory Two where
  Hom := Word
  id := Word.empty
  comp l l' := Word.append l l'
  id_comp l := Word.empty_append l
  comp_id _ := rfl
  assoc l l' l'' := Word.append_assoc l l' l''

/-- The words `a` and `b` with one letter. -/
def wa : Two.A ⟶ Two.B := Word.thenA (.empty _)
@[inherit_doc wa] def wb : Two.B ⟶ Two.A := Word.thenB (.empty _)

/-- The power `(b ∘ a)ⁿ`. -/
def power : ℕ → (Two.A ⟶ Two.A)
  | 0 => 𝟙 _
  | n + 1 => power n ≫ wa ≫ wb

theorem power_length (n : ℕ) : (power n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (power n).length + 1 + 1 = _
    omega

/-- Step 3. The words from `A` to `A` are the powers of `b ∘ a`, one for each `n`. The words from `A`
to `B` are these powers followed by `a`. -/
theorem words_from_A : ∀ {Y : Two} (l : Word .A Y),
    match Y, l with
    | .A, l => ∃ n, l = power n
    | .B, l => ∃ n, l = power n ≫ wa
  | _, .empty _ => ⟨0, rfl⟩
  | _, .thenA l => (words_from_A l).imp fun _ hn => congrArg Word.thenA hn
  | _, .thenB l => let ⟨n, hn⟩ := words_from_A l; ⟨n + 1, congrArg Word.thenB hn⟩

theorem onlyPowers (l : Two.A ⟶ Two.A) : ∃! n, l = power n := by
  obtain ⟨n, hn⟩ := words_from_A l
  refine ⟨n, hn, fun n' hn' => ?_⟩
  have := congrArg Word.length (hn.symm.trans hn')
  rw [power_length, power_length] at this
  omega

/-- The functor from the category of (b) to `𝒬`. -/
def ends : Fin 3 ⥤ Two := ComposableArrows.mk₂ wa wb

variable {C : Type w} [Category.{v} C]

/-- The value of the functor on a word, for given `s : x → y` and `t : y → x`. -/
def wordValue {o : Two → C} (s : o .A ⟶ o .B) (t : o .B ⟶ o .A) {X : Two} :
    ∀ {Y : Two}, Word X Y → (o X ⟶ o Y)
  | _, .empty _ => 𝟙 _
  | _, .thenA l => wordValue s t l ≫ s
  | _, .thenB l => wordValue s t l ≫ t

/-- The objects `x` and `y` as values at `A` and `B`. -/
def objects (x y : C) : Two → C
  | .A => x
  | .B => y

/-- Step 3. The arrows `s` and `t` give a functor on `𝒬`. -/
def fromWords {o : Two → C} (s : o .A ⟶ o .B) (t : o .B ⟶ o .A) : Two ⥤ C where
  obj := o
  map := wordValue s t
  map_id _ := rfl
  map_comp {X Y Z} l l' := by
    change wordValue s t (Word.append l l') = wordValue s t l ≫ wordValue s t l'
    induction l' with
    | empty => exact (Category.comp_id _).symm
    | thenA l' ih =>
      exact (congrArg (· ≫ s) ih).trans (Category.assoc _ _ _)
    | thenB l' ih =>
      exact (congrArg (· ≫ t) ih).trans (Category.assoc _ _ _)

/-- Step 3. A functor on `𝒬` is determined by `s` and `t`. -/
theorem eq_fromWords (u : Two ⥤ C) : u = fromWords (o := u.obj) (u.map wa) (u.map wb) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun X Y l => ?_
  change u.map l = 𝟙 (u.obj X) ≫ wordValue (o := u.obj) (u.map wa) (u.map wb) l ≫ 𝟙 (u.obj Y)
  rw [Category.id_comp, Category.comp_id]
  change Word X Y at l
  induction l with
  | empty => exact u.map_id X
  | thenA l ih => exact (u.map_comp (Y := .A) l wa).trans (congrArg (· ≫ u.map wa) ih)
  | thenB l ih => exact (u.map_comp (Y := .B) l wb).trans (congrArg (· ≫ u.map wb) ih)

/-- A functor on the category of (b) with equal values at `A` and `C` is a choice of `x`, `y`,
`s : x → y` and `t : y → x`. -/
theorem choice (k : Fin 3 ⥤ C) (h : k.obj 0 = k.obj 2) :
    ∃ (x y : C) (s : x ⟶ y) (t : y ⟶ x), k = ComposableArrows.mk₂ s t := by
  refine ⟨k.obj 0, k.obj 1, k.map a₃, k.map b₃ ≫ eqToHom h.symm, ?_⟩
  exact ComposableArrows.ext₂ rfl rfl h.symm (by simp; rfl) (by simp; rfl)

/-- The choice is determined by the functor. -/
theorem choice_injective {x y : C} {s s' : x ⟶ y} {t t' : y ⟶ x}
    (h : (ComposableArrows.mk₂ s t : Fin 3 ⥤ C) = ComposableArrows.mk₂ s' t') : s = s' ∧ t = t' := by
  constructor
  · simpa using Functor.congr_hom h a₃
  · simpa using Functor.congr_hom h b₃

theorem ends_then {o : Two → C} (s : o .A ⟶ o .B) (t : o .B ⟶ o .A) :
    ends ⋙ fromWords s t = ComposableArrows.mk₂ s t :=
  ComposableArrows.ext₂ rfl rfl rfl
    (by change 𝟙 _ ≫ s = 𝟙 _ ≫ s ≫ 𝟙 _; rw [Category.comp_id])
    (by change 𝟙 _ ≫ t = 𝟙 _ ≫ t ≫ 𝟙 _; rw [Category.comp_id])

/-- Step 3. So there is at most one functor on `𝒬` that gives a chosen `k`. -/
theorem atMostOne {u u' : Two ⥤ C} (h : ends ⋙ u = ends ⋙ u') : u = u' := by
  obtain ⟨o, s, t, rfl⟩ : ∃ (o : Two → C) (s : o .A ⟶ o .B) (t : o .B ⟶ o .A),
    u = fromWords s t := ⟨_, _, _, eq_fromWords u⟩
  obtain ⟨o', s', t', rfl⟩ : ∃ (o : Two → C) (s : o .A ⟶ o .B) (t : o .B ⟶ o .A),
    u' = fromWords s t := ⟨_, _, _, eq_fromWords u'⟩
  obtain rfl : o = o' := by
    funext X
    cases X
    exacts [Functor.congr_obj h 0, Functor.congr_obj h 1]
  obtain ⟨rfl, rfl⟩ := choice_injective ((ends_then s t).symm.trans (h.trans (ends_then s' t')))
  rfl

/-- Step 3. The category `𝒬` is the result of making `A` and `C` equal. -/
theorem partC : IsCoequaliser.{w, v} (point (0 : Fin 3)) (point 2) ends := by
  refine ⟨(point_iff _ _ _).2 rfl, fun C _ k hk => ?_⟩
  rw [point_iff] at hk
  obtain ⟨x, y, s, t, rfl⟩ := choice k hk
  have h := ends_then (o := objects x y) s t
  exact ⟨fromWords (o := objects x y) s t, h, fun u hu => atMostOne (hu.trans h.symm)⟩

end PartC

/-! ### (d) Three isomorphic objects -/

section PartD
variable {M : Type u} [Monoid M]

/-- The category with three objects and exactly one arrow from each to each. -/
abbrev Three : Type := Codiscrete (Fin 3)

/-- The arrow from `i` to `j`. The objects are `0, 1, 2` here and `1, 2, 3` in the prose. -/
def arrow (i j : Fin 3) : (⟨i⟩ : Three) ⟶ ⟨j⟩ := (Codiscrete.iso _ _).hom

/-- The value at an arrow is invertible. -/
def unit (m : Three ⥤ SingleObj M) (i j : Fin 3) : Mˣ where
  val := val m (arrow i j)
  inv := val m (arrow j i)
  val_inv := (val_comp m (arrow j i) (arrow i j)).symm.trans (val_id m _)
  inv_val := (val_comp m (arrow i j) (arrow j i)).symm.trans (val_id m _)

/-- Step 4. Every arrow is an identity or a composite of `a : 1 → 2`, `b : 2 → 3` and their inverses,
so that the values at `a` and `b` determine the functor. -/
theorem determinedByTwo (m m' : Three ⥤ SingleObj M) (ha : val m (arrow 0 1) = val m' (arrow 0 1))
    (hb : val m (arrow 1 2) = val m' (arrow 1 2)) :
    ∀ (i j : Three) (f : i ⟶ j), val m f = val m' f := by
  have ha' : val m (arrow 1 0) = val m' (arrow 1 0) :=
    congrArg Units.inv (Units.ext ha : unit m 0 1 = unit m' 0 1)
  have hb' : val m (arrow 2 1) = val m' (arrow 2 1) :=
    congrArg Units.inv (Units.ext hb : unit m 1 2 = unit m' 1 2)
  have comp (i j l : Fin 3) (h : val m (arrow i j) = val m' (arrow i j))
      (h' : val m (arrow j l) = val m' (arrow j l)) : val m (arrow i l) = val m' (arrow i l) :=
    (val_comp m (arrow i j) (arrow j l)).trans
      ((congrArg₂ (· * ·) h' h).trans (val_comp m' (arrow i j) (arrow j l)).symm)
  have same (i : Fin 3) : val m (arrow i i) = val m' (arrow i i) :=
    (val_id m _).trans (val_id m' _).symm
  rintro ⟨i⟩ ⟨j⟩ f
  fin_cases i <;> fin_cases j
  · exact same 0
  · exact ha
  · exact comp 0 1 2 ha hb
  · exact ha'
  · exact same 1
  · exact hb
  · exact comp 2 1 0 hb' ha'
  · exact hb'
  · exact same 2

/-- Step 4. For two isomorphisms `s, t : x → x` the arrow from `i` to `j` goes to `r_j ∘ r_i⁻¹` with
`r₁ = 1`, `r₂ = s` and `r₃ = t ∘ s`. -/
def fromTwo {G : Type u} [Group G] (s t : G) : Three ⥤ SingleObj G := quotients ![1, s, t * s]

theorem fromTwo_values {G : Type u} [Group G] (s t : G) :
    val (fromTwo s t) (arrow 0 1) = s ∧ val (fromTwo s t) (arrow 1 2) = t := by
  constructor
  · change s * 1⁻¹ = s
    simp
  · change t * s * s⁻¹ = t
    simp

/-- Step 4. Any two isomorphisms `s, t : x → x` are allowed. -/
theorem anyTwo {C : Type w} [Category.{v} C] {x : C} (s t : x ≅ x) :
    ∃ k : Three ⥤ C, (∀ i, k.obj i = x) ∧ k.map (arrow 0 1) ≍ s.hom ∧ k.map (arrow 1 2) ≍ t.hom := by
  obtain ⟨h₁, h₂⟩ := fromTwo_values (Aut.of s) (Aut.of t)
  exact ⟨fromTwo (Aut.of s) (Aut.of t) ⋙ (Aut.toEnd (X := x)).toFunctor ⋙ loops x, fun _ => rfl,
    heq_of_eq (congrArg (fun e : Aut x => e.asIso.hom) h₁),
    heq_of_eq (congrArg (fun e : Aut x => e.asIso.hom) h₂)⟩

/-- The functor to the free group that sends `a` and `b` to the two letters. -/
def toFree : Three ⥤ SingleObj (FreeGroup Bool) := fromTwo (.of false) (.of true)

/-- Step 4. The result is the free group on two letters. -/
theorem partD : IsCoequaliser.{w, v} (first Three) (second Three) toFree := by
  refine ⟨(all_iff _).2 fun _ _ => rfl, fun C _ k hk => ?_⟩
  refine factor toFree ⟨0⟩ k ((all_iff k).1 hk) fun N _ m => ?_
  obtain ⟨φ, hφ, unique⟩ := reducedWords fun l : Bool => bif l then unit m 1 2 else unit m 0 1
  obtain ⟨h₁, h₂⟩ := fromTwo_values (FreeGroup.of false) (FreeGroup.of true)
  exact ⟨φ, determinedByTwo (toFree ⋙ φ.toFunctor) m
      ((congrArg φ h₁).trans (hφ false)) ((congrArg φ h₂).trans (hφ true)),
    fun ψ hψ => unique ψ fun l => by
      cases l
      · exact (congrArg ψ h₁).symm.trans (hψ _ _ (arrow 0 1))
      · exact (congrArg ψ h₂).symm.trans (hψ _ _ (arrow 1 2))⟩

end PartD

/-- x.cat.glue.small-category.solution. (a) The monoid of words in `f` and `g`. (b) The monoid of words
in `a` and `b`, where `b ∘ a` becomes a word with two letters. (c) The category of alternating words. It
has two objects, and the arrows from `A` to `A` are the powers of `b ∘ a`, one for each `n`. (d) The free
group on the letters `a : 1 → 2` and `b : 2 → 3`; any two isomorphisms `x → x` are allowed as values. -/
theorem smallCategory :
    (IsCoequaliser.{w, v} (point WalkingParallelPair.zero) (point .one) twoArrows ∧
      val twoArrows WalkingParallelPairHom.left = .of false ∧
      val twoArrows WalkingParallelPairHom.right = .of true) ∧
    (IsCoequaliser.{w, v} (first (Fin 3)) (second (Fin 3)) twoSteps ∧
      val twoSteps a₃ = .of false ∧ val twoSteps b₃ = .of true ∧
      val twoSteps (a₃ ≫ b₃) = .of true * .of false) ∧
    (IsCoequaliser.{w, v} (point (0 : Fin 3)) (point 2) ends ∧
      ends.map a₃ = wa ∧ ends.map b₃ = wb ∧ Fintype.card Two = 2 ∧
      ∀ l : Two.A ⟶ Two.A, ∃! n, l = power n) ∧
    (IsCoequaliser.{w, v} (first Three) (second Three) toFree ∧
      val toFree (arrow 0 1) = .of false ∧ val toFree (arrow 1 2) = .of true ∧
      ∀ (C : Type w) [Category.{v} C] (x : C) (s t : x ≅ x), ∃ k : Three ⥤ C,
        (∀ i, k.obj i = x) ∧ k.map (arrow 0 1) ≍ s.hom ∧ k.map (arrow 1 2) ≍ t.hom) :=
  ⟨⟨partA, rfl, rfl⟩, ⟨partB, rfl, rfl, twoSteps_ba⟩,
    ⟨partC, rfl, rfl, rfl, onlyPowers⟩,
    partD, (fromTwo_values _ _).1, (fromTwo_values _ _).2, fun _ _ _ s t => anyTwo s t⟩

end Arche.Lessons.Next.N6Glue.SmallCategory
