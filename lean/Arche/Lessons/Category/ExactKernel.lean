import Arche.Lessons.Category.QuotientSchemes
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
Certificates for cat.forks.exact-kernel and its problem (ticket 502). The relation `E` of the prose is
`QuotientSchemes.pairClosure f g`, the intersection of all equivalence relations that contain the
pairs `(f x, g x)`. Classes are the literal sets of classes of `SetQuotients`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.ExactKernel

open Function
open Arche.SetQuotients Arche.Forks
open QuotientSchemes (pairClosure pairRelated respectsPairs Scheme IsCoequaliser schemeForPair
  classScheme schemeIsCoequaliser)

universe u v w t

variable {X : Type t} {Y : Type u} {Z : Type w}

/-- The kernel of `k` is `E`: `E_k` and `E` relate the same elements. -/
def Exact (E : Setoid Y) (k : Y → Z) : Prop := ∀ y y', k y = k y' ↔ E.r y y'

/-- cat.forks.coequaliser. The only map on classes, for targets in any universe. -/
theorem onClasses (f g : X → Y) (k : Y → Z) (h : k ∘ f = k ∘ g) :
    ∃! r : Classes (pairClosure f g) → Z, r ∘ project (pairClosure f g) = k :=
  (schemeIsCoequaliser.{u, u, w} _ _ (classScheme (pairClosure f g))).2 Z k
    (funext fun p => respectsPairs f g k h _ _ p.property)

/-- cat.forks.exact-kernel.proof, steps 2 and 3 (classes, injective). -/
theorem injectiveIff (E : Setoid Y) (k : Y → Z) (contains : ∀ y y', E.r y y' → k y = k y')
    (r : Classes E → Z) (hr : r ∘ project E = k) : Exact E k ↔ Injective r := by
  -- Step 2.
  have value (y : Y) : r (project E y) = k y := congrFun hr y
  have values (y y' : Y) : r (project E y) = r (project E y') ↔ k y = k y' := by
    rw [value, value]
  have classes (y y' : Y) : project E y = project E y' ↔ E.r y y' := classTest E y y'
  -- Step 3.
  constructor
  · intro exact a b same
    obtain ⟨y, rfl⟩ := classOnto E a
    obtain ⟨y', rfl⟩ := classOnto E b
    exact (classes y y').mpr ((exact y y').mp ((values y y').mp same))
  · intro inj y y'
    exact ⟨fun e => (classes y y').mp (inj ((values y y').mpr e)), contains y y'⟩

/-- cat.forks.exact-kernel.proof, step 4 (scheme), for a map that closes the fork. -/
theorem surjectiveIff (f g : X → Y) (k : Y → Z) :
    IsCoequaliser.{u, w, max u v, t} f g k ↔ Exact (pairClosure f g) k ∧ Surjective k := by
  rw [schemeForPair.{u, w, v, t} f g k]
  exact ⟨fun s => ⟨fun y y' => ⟨s.separates y y', s.respects y y'⟩, s.onto⟩,
    fun ⟨e, onto⟩ => ⟨fun y y' => (e y y').mpr, fun y y' => (e y y').mp, onto⟩⟩

/-- cat.forks.exact-kernel, clauses 1 to 4 and the example. `imageOnto` says that `recordValue k`,
the map `k` with its target cut down to the image, is surjective. -/
theorem exactKernel :
    (∀ {X : Type t} {Y : Type u} {Z : Type w} (f g : X → Y) (k : Y → Z), k ∘ f = k ∘ g →
      (∀ y y', (pairClosure f g).r y y' → k y = k y') ∧
      (∃! r : Classes (pairClosure f g) → Z, r ∘ project (pairClosure f g) = k) ∧
      (∀ r : Classes (pairClosure f g) → Z, r ∘ project (pairClosure f g) = k →
        (Exact (pairClosure f g) k ↔ Injective r)) ∧
      (Exact (pairClosure f g) k ↔
        IsCoequaliser.{u, w, max u v, t} f g (fun y => (⟨k y, y, rfl⟩ : Set.range k))) ∧
      (IsCoequaliser.{u, w, max u v, t} f g k ↔ Exact (pairClosure f g) k ∧ Surjective k)) ∧
    (∀ {X : Type t} {Y : Type u} {Z : Type w} (f g : X → Y) (k : Y → Z),
      (∀ y y', k y = k y') → k ∘ f = k ∘ g ∧
        (Exact (pairClosure f g) k ↔ ∀ a b : Classes (pairClosure f g), a = b)) ∧
    ((folder Caption.a).val = {Caption.a, Caption.b, Caption.c} ∧
      (folder Caption.d).val = {Caption.d} ∧
      (∀ c : Classes R, c = folder Caption.a ∨ c = folder Caption.d) ∧
      cheap Caption.a = cheap Caption.d ∧ ¬ R.r Caption.a Caption.d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z f g k h
    -- Step 1.
    have contains := respectsPairs f g k h
    refine ⟨contains, onClasses f g k h, injectiveIff _ k contains, ?_, surjectiveIff f g k⟩
    -- Step 4. The map onto the image has the same kernel and is surjective.
    let k' : Y → Set.range k := fun y => ⟨k y, y, rfl⟩
    have kernel : Exact (pairClosure f g) k' ↔ Exact (pairClosure f g) k :=
      forall₂_congr fun y y' => iff_congr Subtype.ext_iff Iff.rfl
    have onto : Surjective k' := by
      rintro ⟨_, y, rfl⟩
      exact ⟨y, rfl⟩
    exact ⟨fun e => (surjectiveIff f g k').mpr ⟨kernel.mpr e, onto⟩,
      fun c => kernel.mp ((surjectiveIff f g k').mp c).1⟩
  · intro X Y Z f g k all
    -- Step 5.
    refine ⟨funext fun x => all (f x) (g x), ?_⟩
    constructor
    · intro exact a b
      obtain ⟨y, rfl⟩ := classOnto _ a
      obtain ⟨y', rfl⟩ := classOnto _ b
      exact (classTest _ y y').mpr ((exact y y').mp (all y y'))
    · exact fun one y y' => ⟨fun _ => (classTest _ y y').mp (one _ _), fun _ => all y y'⟩
  · refine ⟨folders.1, folders.2.1, folders.2.2.2.2, rfl, ?_⟩
    intro e
    have mem : Caption.a ∈ (folder Caption.d).val := e
    rw [folders.2.1] at mem
    cases mem

/-! ### The problem -/

/-- The pair of x.cat.forks.exact-kernel.solution (a): both maps pick 0 in `{0, 1}`. -/
def pick : Unit → Fin 2 := fun _ => 0

/-- Equality contains the only pair, so the generated relation is equality. -/
theorem pickEquality (y y' : Fin 2) : (pairClosure pick pick).r y y' ↔ y = y' := by
  constructor
  · intro h
    refine h ⟨Eq, fun _ => rfl, Eq.symm, Eq.trans⟩ ?_
    rintro _ _ ⟨x, rfl, rfl⟩
    rfl
  · rintro rfl
    exact (pairClosure pick pick).refl y

/-- The inclusion of `{0, 1}` in `{0, 1, 2}`. -/
def inclusion : Fin 2 → Fin 3 := Fin.castSucc

/-- x.cat.forks.exact-kernel.solution, parts (a), (b) and (c). In (c) the two factors are shown. -/
theorem solution :
    ((∀ {X : Type t} {Y : Type u} {Z : Type w} (f g : X → Y) (k : Y → Z), (∀ y y', k y = k y') →
        k ∘ f = k ∘ g) ∧
      (∀ y y', (pairClosure pick pick).r y y' ↔ y = y') ∧
      ¬ Exact (pairClosure pick pick) (fun _ : Fin 2 => ())) ∧
    (∀ {X : Type t} {Y : Type u} {Z : Type w} (f g : X → Y) (k : Y → Z), k ∘ f = k ∘ g →
      ∃ r : Classes (pairClosure f g) → Z, (∀ y, r (project _ y) = k y) ∧
        (Exact (pairClosure f g) k ↔ Injective r)) ∧
    (inclusion ∘ pick = inclusion ∘ pick ∧ Exact (pairClosure pick pick) inclusion ∧
      (∃ r s : Fin 3 → Fin 2, r ∘ inclusion = id ∧ s ∘ inclusion = id ∧ r ≠ s) ∧
      ¬ IsCoequaliser.{0, 0, 0, 0} pick pick inclusion) := by
  have factors : ∃ r s : Fin 3 → Fin 2, r ∘ inclusion = id ∧ s ∘ inclusion = id ∧ r ≠ s := by
    refine ⟨![0, 1, 0], ![0, 1, 1], ?_, ?_, fun e => ?_⟩
    · ext i
      fin_cases i <;> rfl
    · ext i
      fin_cases i <;> rfl
    · exact absurd (congrFun e 2) (by decide)
  refine ⟨⟨fun f g k all => funext fun x => all _ _, pickEquality, fun e => ?_⟩, ?_,
    rfl, fun y y' => ?_, factors, fun c => ?_⟩
  · exact absurd ((pickEquality 0 1).mp ((e 0 1).mp rfl)) (by decide)
  · intro X Y Z f g k h
    obtain ⟨r, hr, _⟩ := onClasses f g k h
    exact ⟨r, congrFun hr, injectiveIff _ k (respectsPairs f g k h) r hr⟩
  · rw [pickEquality]
    exact (Fin.castSucc_injective 2).eq_iff
  · obtain ⟨r, s, hr, hs, ne⟩ := factors
    exact ne ((c.2 (Fin 2) id rfl).unique hr hs)

end Arche.Lessons.Category.ExactKernel
