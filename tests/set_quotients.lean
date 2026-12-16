import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open CategoryTheory Function Arche.SetQuotients

universe u v
variable {A B Z : Type u} (R : Setoid A) (f : A → B)

-- No nonemptiness, choice of representatives, finiteness or surjectivity of f.
example (φ : A → Z) (ok : ∀ a b, R.r a b → φ a = φ b) :
    ∃! h : Classes R → Z, h ∘ project R = φ :=
  classLaw R φ ok

example (φ : A → Z) (ok : ∀ a b, f a = f b → φ a = φ b) :
    ∃! k : Set.range f → Z, k ∘ recordValue f = φ :=
  imageLaw f φ ok

example {C : Type u} [Category.{v} C] {P Q : C}
    (i : Initial P) (j : Initial Q) : ∃! _ : P ≅ Q, True :=
  initialIso i j

example (P Q : Candidate R) (i : Initial P) (j : Initial Q) :
    ∃! u : P.target → Q.target, u ∘ P.map = Q.map ∧ Bijective u :=
  compareInitial i j

example :
    ∃! u : Classes (same f) → Set.range f, u ∘ project (same f) = recordValue f ∧
      Bijective u ∧ (∀ t, t ∘ project (same f) = recordValue f → t = u) ∧
      Surjective (project (same f)) ∧ Injective (fun y : Set.range f => y.val) ∧
      (fun y : Set.range f => y.val) ∘ u ∘ project (same f) = f :=
  byArrows f

example : ∃! u, Comparison f u := byElements f

example (u v : Classes (same f) → Set.range f)
    (hu : Comparison f u) (hv : Comparison f v) : u = v :=
  agree f hu hv

open Lean in
run_cmd do
  for (decl, steps) in [
      (``classTest, [``Set.ext]),
      (``classLaw, [``forced, ``classTest, ``formula]),
      (``imageLaw, [``forced, ``formula]),
      (``pilesInitial, [``classLaw, ``initialTest]),
      (``valuesInitial, [``imageLaw, ``initialTest]),
      (``initialIso, [``selfMap, ``Iso.ext]),
      (``compareInitial, [``initialIso, ``bijective_iff_has_inverse]),
      (``byArrows, [``compareInitial, ``pilesInitial, ``valuesInitial, ``recover]),
      (``byElements, [``formula, ``classTest, ``forced, ``recover]),
      (``agree, [``forced])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

example (P : Candidate R) :
    (∀ Q : Candidate R, ∃! _ : Q ⟶ P, True) ↔ ∃ w : P.target, ∀ x, x = w :=
  finalObjects R P

-- When no tickets are issued, the unique empty map into ∅ still fails.
example (R₀ : Setoid Empty) : ¬ Final (piles R₀) := by
  intro h
  obtain ⟨⟨_, a, _⟩, _⟩ := (finalObjects R₀ _).mp h
  exact a.elim

open Ticket Stop
example : Bijective wrong ∧ wrong (pile a) = south ∧ wrong (pile c) = north ∧
    printed a = north ∧ wrong ∘ pile ≠ printed := failedTriangle

example : Bijective correct ∧ correct ∘ pile = printed ∧
    (∀ t, t ∘ pile = printed → t = correct) := repair

example (h : wrong ∘ pile = printed) : False := by
  exact failedTriangle.2.2.2.2 h

example : Initial (piles (same printed)) ∧ Initial destinations := bothInitial

open Lean in
run_cmd do
  for (decl, steps) in [
      (``twoRoutes, [``byElements, ``byArrows, ``agree]),
      (``ticketWitness, [``bothInitial, ``failedTriangle]),
      (``ticketSolution, [``failedTriangle, ``repair]),
      (``finalObjects, [``returnPoint, ``onePoint]),
      (``ticketData, [``classTest, ``classOnto]),
      (``bothInitial, [``pilesInitial, ``ticketData, ``forced, ``formula]),
      (``failedTriangle, [``countStamps, ``different, ``congrFun]),
      (``repair, [``ticketData, ``countStamps, ``different, ``congrFun])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

-- The solution and witness must contain all demands, not just their last equations.
example : ∃ u v, Comparison f u ∧ Comparison f v ∧ u = v := twoRoutes f

example : Initial (piles (same printed)) ∧ Initial destinations ∧
    Bijective wrong ∧ wrong (pile a) = south ∧ wrong (pile c) = north ∧
    printed a = north ∧ wrong ∘ pile ≠ printed := ticketWitness

example : Bijective wrong ∧ wrong ∘ pile ≠ printed ∧ Bijective correct ∧
    correct ∘ pile = printed ∧ ∀ t, t ∘ pile = printed → t = correct :=
  ticketSolution
