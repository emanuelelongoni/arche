import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Forks Arche.SetQuotients

universe u

section
variable {X Y Z : Type u} (f g : X → Y) (k : Y → Z)

example (P : Y → Y → Prop) (h : ∀ a b, P a b → k a = k b) :
    ∀ a b, (equivClosure P).r a b → k a = k b := respectsClosure P k h

example :
    project (generated f g) ∘ f = project (generated f g) ∘ g ∧
    ∀ (T : Type u) (l : Y → T), l ∘ f = l ∘ g →
      ∃! h : Classes (generated f g) → T, h ∘ project (generated f g) = l :=
  coequaliser f g

example :
    (∃ h : Classes (generated f g) → Z, h ∘ project (generated f g) = k) ↔
      k ∘ f = k ∘ g :=
  descends f g k

example :
    f ∘ includeRow f g = g ∘ includeRow f g ∧
    ∀ (W : Type u) (t : W → X), f ∘ t = g ∘ t →
      ∃! v : W → {x // f x = g x}, includeRow f g ∘ v = t :=
  equaliser f g
end
open Photo Caption Colour

example : ∀ i j, row oldName newName i j ↔
    (i = a ∧ j = b) ∨ (i = b ∧ j = c) ∨ (i = d ∧ j = d) := entries

example : row oldName newName a b ∧ row oldName newName b c ∧
    ¬row oldName newName a c ∧ ¬∀ i j l, row oldName newName i j →
      row oldName newName j l → row oldName newName i l := missing

example : (folder a).val = {a,b,c} ∧ (folder d).val = {d} ∧
    folder b = folder a ∧ folder c = folder a ∧
    ∀ x : Classes (generated oldName newName), x = folder a ∨ x = folder d := folders

example : (∀ x, oldName x = newName x ↔ x = three) ∧
    includeRow oldName newName ⟨three, rfl⟩ = three := unchanged

example :
    proposed (oldName one) = proposed (newName one) ∧
    proposed (oldName three) = proposed (newName three) ∧
    folder a = folder c ∧ proposed a ≠ proposed c ∧
    (¬∃ h, h ∘ folder = proposed) ∧ proposed (oldName two) ≠ proposed (newName two) :=
  conflict

example : RawList ∧ MissingPair ∧ TwoFolders ∧ Conflict ∧ Unchanged := filing

example :
    (∀ k : Caption → Colour, k b = red → k ∘ oldName = k ∘ newName → k c = red) ∧
    fixed a = red ∧ fixed b = red ∧ fixed c = red ∧ fixed d = blue ∧
    fixed ∘ oldName = fixed ∘ newName ∧
    (∃! h, h ∘ folder = fixed) ∧
    (∀ h, h ∘ folder = fixed → h (folder a) = red ∧ h (folder d) = blue) := repairOrder

example :
    cheap ∘ oldName = cheap ∘ newName ∧ (∃! h, h ∘ folder = cheap) ∧
    (¬∃ h, h ∘ cheap = fixed) ∧
    ¬(∀ (T : Type) (k : Caption → T), k ∘ oldName = k ∘ newName →
      ∃! h, h ∘ cheap = k) := discount

example : Repaired ∧ Discount := press

example (X Y : Type u) (f g : X → Y) :
    (project (generated f g) ∘ f = project (generated f g) ∘ g ∧
     ∀ (T : Type u) (k : Y → T), k ∘ f = k ∘ g →
       ∃! h : Classes (generated f g) → T, h ∘ project (generated f g) = k) ∧
    (∀ (T : Type u) (k : Y → T),
       (∃ h : Classes (generated f g) → T, h ∘ project (generated f g) = k) ↔ k ∘ f = k ∘ g) ∧
    (f ∘ includeRow f g = g ∘ includeRow f g ∧
     ∀ (W : Type u) (t : W → X), f ∘ t = g ∘ t →
       ∃! v : W → {x // f x = g x}, includeRow f g ∘ v = t) ∧
    TwoFolders ∧ Unchanged := bothTests f g

#check_failure (show proposed ∘ oldName = proposed ∘ newName from rfl)
#check_failure (show oldName ∘ includeRow oldName newName = includeRow oldName newName ∘ newName from rfl)

#print axioms Arche.Forks.respectsClosure
#print axioms Arche.Forks.respectsRows
#print axioms Arche.Forks.coequaliser
#print axioms Arche.Forks.descends
#print axioms Arche.Forks.equaliser
#print axioms Arche.Forks.missing
#print axioms Arche.Forks.folders
#print axioms Arche.Forks.conflict
#print axioms Arche.Forks.filing
#print axioms Arche.Forks.repairOrder
#print axioms Arche.Forks.discount
#print axioms Arche.Forks.press
#print axioms Arche.Forks.bothTests

open Lean in
run_cmd do
  for (decl, steps) in [
      (``respectsClosure, [``Arche.SetQuotients.same]),
      (``respectsRows, [``respectsClosure]),
      (``coequaliser, [``atRow, ``classTest, ``classLaw, ``respectsRows]),
      (``descends, [``coequaliser]),
      (``equaliser, [``Subtype.ext]),
      (``missing, [``entries]),
      (``folders, [``atRow, ``respectsRows, ``classTest, ``classOnto]),
      (``conflict, [``folders]),
      (``filing, [``entries, ``missing, ``folders, ``conflict, ``unchanged]),
      (``repairOrder, [``coequaliser]),
      (``discount, [``coequaliser, ``repairOrder]),
      (``press, [``repairOrder, ``discount]),
      (``bothTests, [``coequaliser, ``descends, ``equaliser, ``folders, ``unchanged])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"
