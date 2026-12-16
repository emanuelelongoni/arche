import Arche.Lessons.Category.SetQuotients

/-! M019. Smith §§16.1 and 17.1–2, 17.5–6, in Set.
Classes and the unique factor on them are those of Aluffi I.5.3 (#211). -/

namespace Arche.Forks

open Arche.SetQuotients

universe u

variable {X Y Z : Type u}

/-- The intersection of all equivalence relations containing P. -/
def equivClosure (P : Y → Y → Prop) : Setoid Y where
  r y z := ∀ R : Setoid Y, (∀ a b, P a b → R.r a b) → R.r y z
  iseqv := ⟨fun y R _ => R.refl y,
    fun h R rows => R.symm (h R rows),
    fun h₁ h₂ R rows => R.trans (h₁ R rows) (h₂ R rows)⟩

theorem contains {P : Y → Y → Prop} {a b : Y} (p : P a b) :
    (equivClosure P).r a b := fun _ rows => rows a b p

/-- Smith, Theorem 63. Use the equivalence kernel, not induction over chains. -/
theorem respectsClosure (P : Y → Y → Prop) (k : Y → Z)
    (ok : ∀ a b, P a b → k a = k b) :
    ∀ a b, (equivClosure P).r a b → k a = k b := by
  let kernel := same k
  have inside : ∀ a b, P a b → kernel.r a b := ok
  exact fun _ _ h => h kernel inside

variable (f g : X → Y)

def row (a b : Y) := ∃ x, f x = a ∧ g x = b

abbrev generated := equivClosure (row f g)

theorem atRow (x : X) : (generated f g).r (f x) (g x) :=
  contains ⟨x, rfl, rfl⟩

theorem respectsRows (k : Y → Z) (h : k ∘ f = k ∘ g) :
    ∀ a b, (generated f g).r a b → k a = k b := by
  apply respectsClosure (row f g) k
  rintro _ _ ⟨x, rfl, rfl⟩
  exact congrFun h x

/-- Every label is forced, and it is consistent, in that order. -/
theorem coequaliser :
    project (generated f g) ∘ f = project (generated f g) ∘ g ∧
    ∀ (T : Type u) (k : Y → T), k ∘ f = k ∘ g →
      ∃! h : Classes (generated f g) → T, h ∘ project (generated f g) = k := by
  have commute : project (generated f g) ∘ f = project (generated f g) ∘ g :=
    funext fun x => (classTest (generated f g) (f x) (g x)).mpr (atRow f g x)
  refine ⟨commute, ?_⟩
  intro T k hk
  exact classLaw (generated f g) k (respectsRows f g k hk)

theorem descends (k : Y → Z) :
    (∃ h : Classes (generated f g) → Z, h ∘ project (generated f g) = k) ↔
      k ∘ f = k ∘ g := by
  constructor
  · rintro ⟨h, rfl⟩
    exact funext fun x => congrArg h (congrFun (coequaliser f g).1 x)
  · exact fun hk => ((coequaliser f g).2 Z k hk).exists

def includeRow (x : {x // f x = g x}) : X := x.val

theorem equaliser :
    f ∘ includeRow f g = g ∘ includeRow f g ∧
    ∀ (W : Type u) (t : W → X), f ∘ t = g ∘ t →
      ∃! v : W → {x // f x = g x}, includeRow f g ∘ v = t := by
  refine ⟨funext fun x => x.property, ?_⟩
  intro W t ht
  have lands (w) : f (t w) = g (t w) := congrFun ht w
  let restrict : W → {x // f x = g x} := fun w => ⟨t w, lands w⟩
  refine ⟨restrict, rfl, ?_⟩
  intro v hv
  exact funext fun w => Subtype.ext (congrFun hv w)

inductive Photo | one | two | three
inductive Caption | a | b | c | d
inductive Colour | red | blue

open Photo Caption Colour

def oldName : Photo → Caption
  | one => a
  | two => b
  | three => d

def newName : Photo → Caption
  | one => b
  | two => c
  | three => d

abbrev P := row oldName newName
abbrev R := generated oldName newName
abbrev folder := project R

def RawList := ∀ i j, P i j ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = c) ∨ (i = d ∧ j = d)

theorem entries : RawList := by
  intro i j
  constructor
  · rintro ⟨x, rfl, rfl⟩
    cases x <;> simp [oldName, newName]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨one, rfl, rfl⟩
    · exact ⟨two, rfl, rfl⟩
    · exact ⟨three, rfl, rfl⟩

def MissingPair := P a b ∧ P b c ∧ ¬P a c ∧ ¬∀ i j l, P i j → P j l → P i l

theorem missing : MissingPair := by
  have ab : P a b := ⟨one, rfl, rfl⟩
  have bc : P b c := ⟨two, rfl, rfl⟩
  have ac : ¬P a c := by simp [entries a c]
  exact ⟨ab, bc, ac, fun trans => ac (trans a b c ab bc)⟩

/-- Two possible sitters, encoded as false and true. -/
def sitter : Caption → Bool
  | a | b | c => false
  | d => true

def TwoFolders :=
  (folder a).val = {a,b,c} ∧ (folder d).val = {d} ∧
  folder b = folder a ∧ folder c = folder a ∧
  ∀ x : Classes R, x = folder a ∨ x = folder d

theorem folders : TwoFolders := by
  have ab : R.r a b := atRow oldName newName one
  have bc : R.r b c := atRow oldName newName two
  have ac : R.r a c := R.trans ab bc
  have castOK : sitter ∘ oldName = sitter ∘ newName := by funext x; cases x <;> rfl
  have separate := respectsRows oldName newName sitter castOK
  have da : ¬ R.r d a := fun e => Bool.noConfusion (separate d a e)
  have bd : ¬ R.r b d := fun e => Bool.noConfusion (separate b d e)
  have cd : ¬ R.r c d := fun e => Bool.noConfusion (separate c d e)
  have ad : ¬ R.r a d := fun e => Bool.noConfusion (separate a d e)
  have first : (folder a).val = {a,b,c} := by
    ext x
    change R.r x a ↔ x ∈ ({a,b,c} : Set Caption)
    cases x <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      R.refl a, R.symm ab, R.symm ac, da] <;> simp
  have last : (folder d).val = {d} := by
    ext x
    change R.r x d ↔ x ∈ ({d} : Set Caption)
    cases x <;> simp only [Set.mem_singleton_iff, ad, bd, cd, R.refl d] <;> simp
  have ba : folder b = folder a := (classTest R b a).mpr (R.symm ab)
  have ca : folder c = folder a := (classTest R c a).mpr (R.symm ac)
  refine ⟨first, last, ba, ca, ?_⟩
  intro x
  obtain ⟨i, rfl⟩ := classOnto R x
  cases i
  · exact Or.inl rfl
  · exact Or.inl ba
  · exact Or.inl ca
  · exact Or.inr rfl

def proposed : Caption → Colour
  | a | b => red
  | c | d => blue

def Conflict :=
  proposed (oldName one) = proposed (newName one) ∧
  proposed (oldName three) = proposed (newName three) ∧
  folder a = folder c ∧ proposed a ≠ proposed c ∧
  (¬∃ h, h ∘ folder = proposed) ∧ proposed (oldName two) ≠ proposed (newName two)

theorem conflict : Conflict := by
  have ac := folders.2.2.2.1.symm
  have clash : proposed a ≠ proposed c := by intro e; cases e
  refine ⟨rfl, rfl, ac, clash, ?_, by intro e; cases e⟩
  rintro ⟨h, hh⟩
  exact clash ((congrFun hh a).symm.trans ((congrArg h ac).trans (congrFun hh c)))

def Unchanged := (∀ x, oldName x = newName x ↔ x = three) ∧
  includeRow oldName newName ⟨three, rfl⟩ = three

theorem unchanged : Unchanged := by
  refine ⟨?_, rfl⟩
  intro x
  cases x <;> simp [oldName, newName]

theorem filing : RawList ∧ MissingPair ∧ TwoFolders ∧ Conflict ∧ Unchanged :=
  ⟨entries, missing, folders, conflict, unchanged⟩

def fixed : Caption → Colour
  | a | b | c => red
  | d => blue

def Repaired :=
  (∀ k : Caption → Colour, k b = red → k ∘ oldName = k ∘ newName → k c = red) ∧
  fixed a = red ∧ fixed b = red ∧ fixed c = red ∧ fixed d = blue ∧
  fixed ∘ oldName = fixed ∘ newName ∧
  (∃! h, h ∘ folder = fixed) ∧
  (∀ h, h ∘ folder = fixed → h (folder a) = red ∧ h (folder d) = blue)

theorem repairOrder : Repaired := by
  have force (k : Caption → Colour) (hb : k b = red) (hk : k ∘ oldName = k ∘ newName) :
      k c = red := (congrFun hk two).symm.trans hb
  have rows : fixed ∘ oldName = fixed ∘ newName := by funext x; cases x <;> rfl
  have labelling := (coequaliser oldName newName).2 Colour fixed rows
  exact ⟨force, rfl, rfl, rfl, rfl, rows, labelling, fun _ h => ⟨congrFun h a, congrFun h d⟩⟩

def cheap (_ : Caption) : Unit := ()

def Discount :=
  cheap ∘ oldName = cheap ∘ newName ∧ (∃! h, h ∘ folder = cheap) ∧
  (¬∃ h, h ∘ cheap = fixed) ∧
  ¬(∀ (T : Type) (k : Caption → T), k ∘ oldName = k ∘ newName →
    ∃! h, h ∘ cheap = k)

theorem discount : Discount := by
  have rows : cheap ∘ oldName = cheap ∘ newName := rfl
  have labelling := (coequaliser oldName newName).2 Unit cheap rows
  have impossible : ¬∃ h, h ∘ cheap = fixed := by
    rintro ⟨h, hh⟩
    have e : red = blue := (congrFun hh a).symm.trans (congrFun hh d)
    cases e
  have ok := repairOrder.2.2.2.2.2.1
  exact ⟨rows, labelling, impossible, fun all => impossible (all Colour fixed ok).exists⟩

theorem press : Repaired ∧ Discount := ⟨repairOrder, discount⟩

/-- Both constructions in arbitrary Set, with their values on the ledger. -/
theorem bothTests :
    (project (generated f g) ∘ f = project (generated f g) ∘ g ∧
     ∀ (T : Type u) (k : Y → T), k ∘ f = k ∘ g →
       ∃! h : Classes (generated f g) → T, h ∘ project (generated f g) = k) ∧
    (∀ (T : Type u) (k : Y → T),
       (∃ h : Classes (generated f g) → T, h ∘ project (generated f g) = k) ↔ k ∘ f = k ∘ g) ∧
    (f ∘ includeRow f g = g ∘ includeRow f g ∧
     ∀ (W : Type u) (t : W → X), f ∘ t = g ∘ t →
       ∃! v : W → {x // f x = g x}, includeRow f g ∘ v = t) ∧
    TwoFolders ∧ Unchanged :=
  ⟨coequaliser f g, fun _ k => descends f g k, equaliser f g, folders, unchanged⟩

end Arche.Forks
