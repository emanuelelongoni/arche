import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Words

universe u
open FreeMonoid
abbrev T := MonCat.adj.{u}.toMonad
variable {A : Type u}

/-- cat.adjunction.eg-words: the unit inserts a single letter. -/
theorem singleton (x : A) : T.η.app A x = ofList [x] := rfl

/-- cat.adjunction.eg-words: the counit multiplies the inner words by concatenation. -/
theorem flatten (ws : List (FreeMonoid A)) :
    T.μ.app A (ofList ws) = ofList (ws.map toList).flatten := by
  change FreeMonoid.lift (id : FreeMonoid A → FreeMonoid A) (ofList ws) = _
  rw [FreeMonoid.lift_apply, toList_ofList, List.map_id, ← toList_prod, ofList_toList]

/-- cat.adjunction.eg-words: the middle empty word contributes no letters. -/
theorem exampleWords (x y z : A) :
    T.μ.app A (ofList [ofList [x,y], ofList [], ofList [z]]) = ofList [x,y,z] := by
  exact flatten [ofList [x,y], ofList [], ofList [z]]

def eval (B : T.Algebra) (w : List B.A) := B.a (ofList w)

theorem letter (B : T.Algebra) (x : B.A) : eval B [x] = x :=
  ConcreteCategory.congr_hom B.unit x

lemma point {X Y : Type u} {f g : X ⟶ Y} (h : f = g) (x : X) : f x = g x :=
  congrArg (fun p : X ⟶ Y => p x) h

theorem blocks (B : T.Algebra) (ws : List (List B.A)) :
    eval B (ws.map (eval B)) = eval B ws.flatten := by
  have law := point B.assoc (ofList (ws.map ofList) : FreeMonoid (FreeMonoid B.A))
  change B.a (T.μ.app B.A (ofList (ws.map ofList))) =
    B.a (ofList ((ws.map ofList).map (fun w => B.a w))) at law
  erw [flatten (ws.map ofList), List.map_map, toList_comp_ofList, List.map_id, List.map_map] at law
  exact law.symm

/-- cat.adjunction.eg-words: evaluate the two bracketings and the two empty blocks. -/
@[instance_reducible] def monoid (B : T.Algebra) : Monoid B.A where
  mul x y := eval B [x,y]
  one := eval B []
  mul_assoc x y z := by
    have l := blocks B [[x,y],[z]]
    have r := blocks B [[x],[y,z]]
    simp only [List.map_cons, List.map_nil, letter] at l r
    exact l.trans r.symm
  one_mul x := by
    have h := blocks B [[],[x]]
    simp only [List.map_cons, List.map_nil, letter] at h
    exact h.trans (letter B x)
  mul_one x := by
    have h := blocks B [[x],[]]
    simp only [List.map_cons, List.map_nil, letter] at h
    exact h.trans (letter B x)

/-- cat.adjunction.eg-words: word products define an algebra. -/
def algebra (A : Type u) [Monoid A] : T.Algebra where
  A := A
  a := ↾fun w : FreeMonoid A => w.toList.prod
  unit := by
    ext x
    change ([x] : List A).prod = x
    exact List.prod_singleton
  assoc := by
    ext w
    obtain ⟨ws⟩ := (show FreeMonoid (FreeMonoid A) from w)
    change (toList (T.μ.app A (ofList ws))).prod =
      (ws.map (fun v => v.toList.prod)).prod
    rw [flatten, toList_ofList, List.prod_flatten, List.map_map]
    rfl

/-- cat.adjunction.eg-words: induction removes one letter at a time. -/
theorem determined (B : T.Algebra) (w : List B.A) :
    letI := monoid B
    w.prod = eval B w := by
  let _ := monoid B
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.prod_cons, ih]
    have h := blocks B [[x],xs]
    simp only [List.map_cons, List.map_nil, letter] at h
    change eval B [x, eval B xs] = eval B (x :: xs)
    simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append] using h

lemma action_ext (X Y : T.Algebra) (p : X.A = Y.A) (q : HEq X.a Y.a) : X = Y := by
  cases X
  cases Y
  cases p
  cases q
  rfl

/-- cat.adjunction.eg-words: recovering the original action. -/
theorem recoverAction (B : T.Algebra) :
    letI := monoid B
    algebra B.A = B := by
  let _ := monoid B
  have h : (algebra B.A).a = B.a := by
    ext w
    exact determined B (toList w)
  exact action_ext _ _ rfl (heq_of_eq h)

/-- cat.adjunction.eg-words: recovering the original monoid. -/
theorem recoverMonoid (A : Type u) [m : Monoid A] : monoid (algebra A) = m := by
  apply Monoid.ext
  refine funext fun (x : A) => funext fun (y : A) => ?_
  change [x,y].prod = x * y
  simp

/-- cat.adjunction.eg-words: evaluate the algebra map law at lengths zero and two. -/
def hom {B D : T.Algebra} (f : B ⟶ D) :
    letI := monoid B
    letI := monoid D
    B.A →* D.A := by
  letI := monoid B
  letI := monoid D
  exact {
    toFun := f.f
    map_one' := (point f.h (ofList [] : FreeMonoid B.A)).symm
    map_mul' := fun x y => (point f.h (ofList [x,y] : FreeMonoid B.A)).symm }
end Arche.Lessons.Adjunctions.Words
