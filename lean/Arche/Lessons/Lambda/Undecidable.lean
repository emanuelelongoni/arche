import Mathlib
import Arche.Lessons.Lambda.Terms
import Arche.Lessons.Lambda.Numerals
import Arche.Lessons.Lambda.FixedPoint
import Arche.Lessons.Lambda.FalseNormal
import Arche.Lessons.Lambda.ChurchRosser

namespace Arche.Lessons.Lambda.Undecidable
open Terms Terms.T Numerals FixedPoint FalseNormal ChurchRosser

/-- Only the behavior on valid codes is needed. -/
structure Numbering (index : T → ℕ) : Prop where
  application : ∃ g, Comp 2 g ∧ ∀ x y, Closed x → Closed y →
    g [index x,index y] (index (ap x y))
  numeral : ∃ g, Comp 1 g ∧ ∀ n, g [n] (index (num n))

def Saturated (A : Set T) :=
  (∀ x ∈ A, Closed x) ∧ ∀ x ∈ A, ∀ y, Closed y → EqB x y → y ∈ A

-- A decision uses zero for yes, one for no.
def Decides (index : T → ℕ) (D : Set T) :=
  ∃ g, Comp 1 g ∧ ∀ x, Closed x →
    (x ∈ D → g [index x] 0) ∧ (x ∉ D → g [index x] 1)

variable {index : T → ℕ}

theorem diagonal (h : Numbering index) {f} (hf : Closed f) :
    ∃ x, Closed x ∧ EqB (ap f (num (index x))) x := by
  obtain ⟨g,cg,eg⟩ := h.application
  obtain ⟨j,cj,ej⟩ := h.numeral
  obtain ⟨A,ra⟩ := numerals cg
  obtain ⟨C,rc⟩ := numerals cj
  exact coded (num ∘ index) (fun _ _ => ⟨closedNum _ ,normalNum _⟩) A C ra.1 rc.1
    (fun x y hx hy => ra.2 _ rfl _ (eg x y hx hy))
    (fun x _ => rc.2 _ rfl _ (ej (index x))) f hf

/-- logic.lambda.undecidable.proof, no computable separator of the two classes. -/
theorem inseparable (h : Numbering index) {A B D : Set T}
    (na : A.Nonempty) (nb : B.Nonempty) (sa : Saturated A) (sb : Saturated B)
    (_disj : Disjoint A B) (incl : A ⊆ D) (avoid : Disjoint D B) : ¬ Decides index D := by
  rintro ⟨g,c,e⟩
  obtain ⟨a,ma⟩ := na
  obtain ⟨b,mb⟩ := nb
  have ha := sa.1 a ma
  have hb := sb.1 b mb
  obtain ⟨E,r⟩ := numerals c
  let p := ap (ap (ap Z (ap E (v 0))) b) a
  have hf : Closed (lam p) := by
    intro s
    simp only [p,sub,constZ,r.1 _,ha _,hb _]; rfl
  obtain ⟨x,hx,eq⟩ := diagonal h hf
  have l := beta p (num (index x))
  simp only [p,inst,sub,constZ,r.1 _,ha _,hb _,cons] at l
  have ans : ∀ n, g [index x] n → EqB (if n = 0 then b else a) x := by
    intro n en
    have d : EqB (ap E (num (index x))) (num n) := r.2 _ rfl _ en
    exact .trans _ _ _ (.symm _ _ (.trans _ _ _ l (.trans _ _ _
      (appB (appB (appB (.refl Z) d) (.refl b)) (.refl a)) (test n b a)))) eq
  by_cases dx : x ∈ D
  · have bx := sb.2 b mb x hx (ans 0 ((e x hx).1 dx))
    exact Set.disjoint_left.mp avoid dx bx
  · have ax := sa.2 a ma x hx (ans 1 ((e x hx).2 dx))
    exact dx (incl ax)

theorem nontrivial (h : Numbering index) {A : Set T} (sa : Saturated A)
    (na : A.Nonempty) (nb : ∃ x, Closed x ∧ x ∉ A) : ¬ Decides index A := by
  let B := {x | Closed x ∧ x ∉ A}
  have sb : Saturated B := by
    refine ⟨fun _ e => e.1,?_⟩
    intro x e y hy g
    exact ⟨hy,fun m => e.2 (sa.2 y m x e.1 (.symm _ _ g))⟩
  have d : Disjoint A B := Set.disjoint_left.mpr fun _ m e => e.2 m
  exact inseparable (B := B) h na nb sa sb d (Set.Subset.refl A) d

def Iden := lam (v 0)
def idClass := {x | Closed x ∧ EqB x Iden}
def normalClass := {x | Closed x ∧ ∃ y, Red x y ∧ Normal y}

theorem idExample (h : Numbering index) : ¬ Decides index idClass := by
  apply nontrivial h
  · exact ⟨fun _ e => e.1,fun _ e _ hy g =>
      ⟨hy,.trans _ _ _ (.symm _ _ g) e.2⟩⟩
  · exact ⟨Iden,fun _ => rfl,.refl _⟩
  · refine ⟨fstT,fun _ => rfl,fun e => ?_⟩
    cases uniqueB e.2 (lamN (lamN (varN 1))) (lamN (varN 0))

theorem redB {x y} (r : Red x y) : EqB x y := by
  induction r with
  | refl => exact .refl _
  | tail _ g i => exact .trans _ _ _ i (.rel _ _ g)

theorem normalExample (h : Numbering index) : ¬ Decides index normalClass := by
  apply nontrivial h
  · refine ⟨fun _ e => e.1,?_⟩
    rintro x ⟨_,z,r,n⟩ y hy g
    obtain ⟨w,u,v⟩ := joinB (.trans _ _ _ (.symm _ _ g) (redB r))
    have e := stop n v
    subst w
    exact ⟨hy,z,u,n⟩
  · exact ⟨Iden,fun _ => rfl,Iden,.refl,lamN (varN _)⟩
  · exact ⟨loop,fun _ => rfl,fun e => noNormal e.2⟩

def BinaryDecision (index : T → ℕ) :=
  ∃ g, Comp 2 g ∧ ∀ x y, Closed x → Closed y →
    (EqB x y → g [index x,index y] 0) ∧ (¬ EqB x y → g [index x,index y] 1)

theorem constComp (n : ℕ) : ∃ g, Comp 1 g ∧ ∀ i, g [i] n := by
  induction n with
  | zero => exact ⟨_,.zero 1,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨g,c,e⟩ := ih
    refine ⟨_,.comp (fun _ => g) .succ (fun _ => c),fun i =>
      ⟨fun _ => n,fun _ => e i,n,?_,rfl⟩⟩
    simp [List.ofFn_succ]

theorem binaryExample (h : Numbering index) : ¬ BinaryDecision index := by
  rintro ⟨g,c,e⟩
  obtain ⟨k,ck,ek⟩ := constComp (index Iden)
  let fs : Fin 2 → Graph := ![fun xs a => xs[0]? = some a,k]
  have cf : ∀ i, Comp 1 (fs i) := by
    intro i
    fin_cases i
    · exact .proj 1 0 (by decide)
    · exact ck
  apply idExample h
  refine ⟨_,.comp fs c cf,?_⟩
  intro x hx
  let ys : Fin 2 → ℕ := ![index x,index Iden]
  have ef : ∀ i, fs i [index x] (ys i) := by
    intro i
    fin_cases i
    · rfl
    · exact ek _
  have l : List.ofFn ys = [index x,index Iden] := by simp [List.ofFn_succ,ys]
  have d := e x Iden hx (fun _ => rfl)
  constructor
  · intro m
    exact ⟨ys,ef,l.symm ▸ d.1 m.2⟩
  · intro m
    exact ⟨ys,ef,l.symm ▸ d.2 (fun z => m ⟨hx,z⟩)⟩

/-- logic.lambda.undecidable.proof, both decision problems. -/
theorem examples (h : Numbering index) : ¬ BinaryDecision index ∧ ¬ Decides index normalClass :=
  ⟨binaryExample h,normalExample h⟩

/-- logic.lambda.undecidable.proof, inseparability and the two applications. -/
theorem undecidable (h : Numbering index) :
    (∀ {A B D : Set T}, A.Nonempty → B.Nonempty → Saturated A → Saturated B →
      Disjoint A B → A ⊆ D → Disjoint D B → ¬ Decides index D) ∧
    (¬ BinaryDecision index ∧ ¬ Decides index normalClass) :=
  ⟨fun {_ _ _} => inseparable h,examples h⟩
end Arche.Lessons.Lambda.Undecidable
