import Arche.Lessons.Monoidal.Action

/-! Mac Lane's coherence theorem. Steps 1 to 5 of the proof are in `Action.lean`; here is step 6.
No coherence tactic and no free monoidal category of Mathlib is used. -/

set_option autoImplicit false

open CategoryTheory MonoidalCategory Arche.Lessons.Monoidal.Strict Arche.Lessons.Monoidal.Action
namespace Arche.Lessons.Monoidal.Coherence
universe v u v' u'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Step 6. All formal arrows -/

/-- Bracketings: products of objects with brackets and additional factors `1`. -/
inductive Bracketing (C : Type u) : Type u
  | obj (X : C) : Bracketing C
  | unit : Bracketing C
  | times (P Q : Bracketing C) : Bracketing C

namespace Bracketing
/-- The list `X_1, …, X_n` of the objects that occur, in this order. -/
def objects : Bracketing C → List C
  | obj X => [X]
  | unit => []
  | times P Q => P.objects ++ Q.objects

/-- The object of `𝓒` that a bracketing describes. -/
def eval : Bracketing C → C
  | obj X => X
  | unit => 𝟙_ C
  | times P Q => P.eval ⊗ Q.eval
end Bracketing
open Bracketing

/-- Formal arrows between bracketings. -/
inductive Formal : Bracketing C → Bracketing C → Type u
  | id (P : Bracketing C) : Formal P P
  | comp {P Q R : Bracketing C} (f : Formal P Q) (g : Formal Q R) : Formal P R
  | tensor {P P' Q Q' : Bracketing C} (f : Formal P P') (g : Formal Q Q') :
      Formal (P.times Q) (P'.times Q')
  | assoc (P Q R : Bracketing C) : Formal ((P.times Q).times R) (P.times (Q.times R))
  | assocInv (P Q R : Bracketing C) : Formal (P.times (Q.times R)) ((P.times Q).times R)
  | left (P : Bracketing C) : Formal (unit.times P) P
  | leftInv (P : Bracketing C) : Formal P (unit.times P)
  | right (P : Bracketing C) : Formal (P.times unit) P
  | rightInv (P : Bracketing C) : Formal P (P.times unit)

namespace Formal
/-- The arrow of `𝓒` that a formal arrow describes. -/
def eval : {P Q : Bracketing C} → Formal P Q → (P.eval ⟶ Q.eval)
  | _, _, id P => 𝟙 P.eval
  | _, _, comp f g => f.eval ≫ g.eval
  | _, _, tensor f g => f.eval ⊗ₘ g.eval
  | _, _, assoc P Q R => (α_ P.eval Q.eval R.eval).hom
  | _, _, assocInv P Q R => (α_ P.eval Q.eval R.eval).inv
  | _, _, left P => (λ_ P.eval).hom
  | _, _, leftInv P => (λ_ P.eval).inv
  | _, _, right P => (ρ_ P.eval).hom
  | _, _, rightInv P => (ρ_ P.eval).inv

/-- The inverse formal arrow. -/
def symm : {P Q : Bracketing C} → Formal P Q → Formal Q P
  | _, _, id P => id P
  | _, _, comp f g => comp g.symm f.symm
  | _, _, tensor f g => tensor f.symm g.symm
  | _, _, assoc P Q R => assocInv P Q R
  | _, _, assocInv P Q R => assoc P Q R
  | _, _, left P => leftInv P
  | _, _, leftInv P => left P
  | _, _, right P => rightInv P
  | _, _, rightInv P => right P
end Formal

section strictification
variable {E : Type u'} [Category.{v'} E] [MonoidalCategory E] (F : C ⥤ E)
open Functor.LaxMonoidal

/-- The product `F(X_1) ⊗ ⋯ ⊗ F(X_n)`, with the brackets and units of `P`. In a strict category
it does not depend on them, see `source_eq`. -/
def source : Bracketing C → E
  | obj X => F.obj X
  | unit => 𝟙_ E
  | times P Q => source P ⊗ source Q

/-- The product `F(X_1) ⊗ ⋯ ⊗ F(X_n)` for a list of objects. -/
def product : List C → E
  | [] => 𝟙_ E
  | X :: w => F.obj X ⊗ product w

omit [MonoidalCategory C] in
lemma source_eq [IsStrict E] (P : Bracketing C) : source F P = product F P.objects := by
  have app (w x : List C) : product F (w ++ x) = product F w ⊗ product F x := by
    induction w with
    | nil => exact (IsStrict.one_tensor _).symm
    | cons X w ih => simp only [List.cons_append, product, ih, IsStrict.assoc]
  induction P with
  | obj X => exact (IsStrict.tensor_one _).symm
  | unit => rfl
  | times P Q ih ih' => rw [source, objects, app, ih, ih']

variable [F.Monoidal]

/-- The arrow `J_P : F(X_1) ⊗ ⋯ ⊗ F(X_n) ⟶ F(P)`. -/
def JJ : (P : Bracketing C) → (source F P ⟶ F.obj P.eval)
  | obj X => 𝟙 (F.obj X)
  | unit => ε F
  | times P Q => (JJ P ⊗ₘ JJ Q) ≫ μ F P.eval Q.eval

instance isIso_JJ (P : Bracketing C) : IsIso (JJ F P) := by
  induction P with
  | obj X => exact inferInstanceAs (IsIso (𝟙 (F.obj X)))
  | unit => exact inferInstanceAs (IsIso (ε F))
  | times P Q _ _ => exact inferInstanceAs (IsIso ((JJ F P ⊗ₘ JJ F Q) ≫ μ F P.eval Q.eval))

/-- `F(f) ∘ J_P = J_Q`, for arrows `p`, `q` in the places of `J_P`, `J_Q` whose sources are
equal objects. -/
def Fits {a b : E} {X Y : C} (p : a ⟶ F.obj X) (q : b ⟶ F.obj Y) (f : X ⟶ Y) : Prop :=
  ∃ h : a = b, p ≫ F.map f = eqToHom h ≫ q

variable {F} {a b c a' b' : E} {X Y Z X' Y' : C}

omit [MonoidalCategory C] [MonoidalCategory E] [F.Monoidal] in
lemma Fits.inv {p : a ⟶ F.obj X} {q : b ⟶ F.obj Y} (e : X ≅ Y) (h : Fits F p q e.hom) :
    Fits F q p e.inv := by
  obtain ⟨rfl, k⟩ := h
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.id_comp] at k ⊢
  rw [← k, Category.assoc, ← F.map_comp, e.hom_inv_id, F.map_id, Category.comp_id]

omit [MonoidalCategory C] [MonoidalCategory E] [F.Monoidal] in
lemma Fits.comp {p : a ⟶ F.obj X} {q : b ⟶ F.obj Y} {r : c ⟶ F.obj Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : Fits F p q f) (k : Fits F q r g) : Fits F p r (f ≫ g) := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, k⟩ := k
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.id_comp] at h k ⊢
  rw [F.map_comp, ← Category.assoc, h, k]

/-- The case `f ⊗ g`, by the naturality of `J_{P,P'}`. -/
lemma Fits.tensor {p : a ⟶ F.obj X} {q : b ⟶ F.obj Y} {p' : a' ⟶ F.obj X'} {q' : b' ⟶ F.obj Y'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : Fits F p q f) (k : Fits F p' q' g) :
    Fits F ((p ⊗ₘ p') ≫ μ F X X') ((q ⊗ₘ q') ≫ μ F Y Y') (f ⊗ₘ g) := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, k⟩ := k
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.id_comp] at h k ⊢
  rw [Category.assoc, ← μ_natural, ← Category.assoc, tensorHom_comp_tensorHom, h, k]

variable [IsStrict E]

/-- The case `α`, by the first equation for a monoidal functor. -/
lemma fits_assoc (p : a ⟶ F.obj X) (q : b ⟶ F.obj Y) (r : c ⟶ F.obj Z) :
    Fits F ((((p ⊗ₘ q) ≫ μ F X Y) ⊗ₘ r) ≫ μ F (X ⊗ Y) Z)
      ((p ⊗ₘ ((q ⊗ₘ r) ≫ μ F Y Z)) ≫ μ F X (Y ⊗ Z)) (α_ X Y Z).hom := by
  refine ⟨IsStrict.assoc a b c, ?_⟩
  have left : ((p ⊗ₘ q) ≫ μ F X Y) ⊗ₘ r = ((p ⊗ₘ q) ⊗ₘ r) ≫ μ F X Y ▷ F.obj Z := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have right : p ⊗ₘ ((q ⊗ₘ r) ≫ μ F Y Z) = (p ⊗ₘ (q ⊗ₘ r)) ≫ F.obj X ◁ μ F Y Z := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [left, right, Category.assoc, Category.assoc, associativity, ← Category.assoc,
    associator_naturality, IsStrict.associator_hom, Category.assoc, Category.assoc]

/-- The case `λ`, by the second equation. -/
lemma fits_left (p : a ⟶ F.obj X) : Fits F ((ε F ⊗ₘ p) ≫ μ F (𝟙_ C) X) p (λ_ X).hom := by
  refine ⟨IsStrict.one_tensor a, ?_⟩
  rw [tensorHom_def', Category.assoc, Category.assoc, ← left_unitality, leftUnitor_naturality,
    IsStrict.leftUnitor_hom]

/-- The case `ρ`, by the third equation. -/
lemma fits_right (p : a ⟶ F.obj X) : Fits F ((p ⊗ₘ ε F) ≫ μ F X (𝟙_ C)) p (ρ_ X).hom := by
  refine ⟨IsStrict.tensor_one a, ?_⟩
  rw [tensorHom_def, Category.assoc, Category.assoc, ← right_unitality, rightUnitor_naturality,
    IsStrict.rightUnitor_hom]

/-- Step 6. Every formal arrow `f : P ⟶ Q` satisfies `F(f) ∘ J_P = J_Q`. -/
theorem fits {P Q : Bracketing C} (f : Formal P Q) : Fits F (JJ F P) (JJ F Q) f.eval := by
  induction f with
  | id P => exact ⟨rfl, by rw [Formal.eval, F.map_id, eqToHom_refl, Category.comp_id,
      Category.id_comp]⟩
  | comp f g ih ih' => exact ih.comp ih'
  | tensor f g ih ih' => exact ih.tensor ih'
  | assoc P Q R => exact fits_assoc (JJ F P) (JJ F Q) (JJ F R)
  | assocInv P Q R => exact Fits.inv (α_ _ _ _) (fits_assoc (JJ F P) (JJ F Q) (JJ F R))
  | left P => exact fits_left (JJ F P)
  | leftInv P => exact Fits.inv (λ_ _) (fits_left (JJ F P))
  | right P => exact fits_right (JJ F P)
  | rightInv P => exact Fits.inv (ρ_ _) (fits_right (JJ F P))

end strictification

/-- cat.monoidal.coherence (b), the equality of formal arrows. -/
theorem formal_unique {P Q : Bracketing C} (f g : Formal P Q) : f.eval = g.eval := by
  let _ := monoidalToD (C := C)
  have eq := toD_equivalence (C := C)
  obtain ⟨h, k⟩ := fits (F := toD C) f
  obtain ⟨h', k'⟩ := fits (F := toD C) g
  apply eq.faithful.map_injective
  rw [← cancel_epi (JJ (toD C) P), k, k']

/-- The bracketing `X_1 ⊗ (X_2 ⊗ (⋯ ⊗ 1))`. -/
def normal : List C → Bracketing C
  | [] => unit
  | X :: w => (obj X).times (normal w)

/-- The product of two normal bracketings can be brought to the normal form. -/
def join : (w x : List C) → Formal ((normal w).times (normal x)) (normal (w ++ x))
  | [], _ => .left _
  | _ :: w, x => .comp (.assoc _ _ _) (.tensor (.id _) (join w x))

/-- Every bracketing can be brought to the normal form. -/
def normalize : (P : Bracketing C) → Formal P (normal P.objects)
  | obj _ => .rightInv _
  | unit => .id _
  | .times P Q => .comp (.tensor (normalize P) (normalize Q)) (join _ _)

omit [Category.{v} C] [MonoidalCategory C] in
/-- There is always a formal arrow between two bracketings of the same objects. -/
theorem formal_exists {P Q : Bracketing C} (h : P.objects = Q.objects) :
    Nonempty (Formal P Q) := by
  have f := normalize P
  rw [h] at f
  exact ⟨.comp f (normalize Q).symm⟩

omit [Category.{v} C] [MonoidalCategory C] in
lemma formal_objects {P Q : Bracketing C} (f : Formal P Q) : P.objects = Q.objects := by
  induction f <;> simp_all [objects]

/-- cat.monoidal.coherence.proof. (a) Every monoidal category is equivalent to a strict one by a
monoidal functor. (b) Two formal arrows between the same bracketings are equal in `𝓒`; two
bracketings are connected by a formal arrow exactly if they have the same objects in the same
order. -/
theorem coherence (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (∃ (D : Type (max u v)) (_ : Category.{max u v} D) (_ : MonoidalCategory D) (_ : IsStrict D)
      (F : C ⥤ D) (_ : F.Monoidal), F.IsEquivalence) ∧
    (∀ (P Q : Bracketing C) (f g : Formal P Q), f.eval = g.eval) ∧
    (∀ P Q : Bracketing C, Nonempty (Formal P Q) ↔ P.objects = Q.objects) :=
  ⟨⟨D C, inferInstance, inferInstance, inferInstance, toD C, monoidalToD, toD_equivalence⟩,
    fun _ _ => formal_unique, fun _ _ => ⟨fun ⟨f⟩ => formal_objects f, formal_exists⟩⟩

end Arche.Lessons.Monoidal.Coherence
