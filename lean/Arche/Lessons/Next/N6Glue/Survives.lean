import Arche.Lessons.Category.Pushouts

/-!
A set that is glued along an injective function. `Pushout f g i j` is the universal property of
`Universal`, in the category of sets; `f ≫ i` is the prose `i ∘ f`. The set `Q` of the prose is built
here as a disjoint union, and not as a set of classes.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.Survives

open CategoryTheory Arche.Lessons.Category.Universal

universe u

variable {X Y Z : Type u}

/-- The disjoint union of `Y` and `X \ f(Z)`. -/
abbrev Glued (f : Z → X) (Y : Type u) : Type u := Y ⊕ {x : X // x ∉ Set.range f}

/-- The inclusion of `Y`. -/
def legY (f : Z → X) : Y → Glued f Y := Sum.inl

open Classical in
/-- The map `i` sends `f(z)` to `g(z)` and leaves the other elements of `X` alone. -/
noncomputable def legX (f : Z → X) (g : Z → Y) (x : X) : Glued f Y :=
  if h : x ∈ Set.range f then Sum.inl (g h.choose) else Sum.inr ⟨x, h⟩

/-- Step 1. The value at `f(z)` is `g(z)`, since `f(z)` belongs to exactly one `z`. -/
theorem legX_image {f : Z → X} (hf : Function.Injective f) (g : Z → Y) (z : Z) :
    legX f g (f z) = Sum.inl (g z) := by
  have h : f z ∈ Set.range f := ⟨z, rfl⟩
  have one : h.choose = z := hf h.choose_spec
  rw [legX, dite_eq_left h, one]

theorem legX_rest (f : Z → X) (g : Z → Y) (x : X) (h : x ∉ Set.range f) :
    legX f g x = Sum.inr ⟨x, h⟩ := dite_eq_right h

/-- Step 2. The disjoint union with `i` and `j` is a pushout. -/
theorem glued_pushout {f : Z → X} (hf : Function.Injective f) (g : Z → Y) :
    Pushout (↾f) (↾g) (↾legX f g) (↾(legY f : Y → Glued f Y)) := by
  refine Arche.Lessons.Category.Pushouts.ofFunctions (funext (legX_image hf g)) fun T a b e => ?_
  -- `u` is `b` on `Y` and `a` on the rest of `X`
  refine ⟨Sum.elim b fun x => a x.1, ⟨funext fun x => ?_, rfl⟩, ?_⟩
  · by_cases h : x ∈ Set.range f
    · obtain ⟨z, rfl⟩ := h
      change Sum.elim b _ (legX f g (f z)) = a (f z)
      rw [legX_image hf]
      exact (congrFun e z).symm
    · change Sum.elim b _ (legX f g x) = a x
      rw [legX_rest f g x h]
      rfl
  · rintro u ⟨ha, hb⟩
    funext q
    rcases q with y | ⟨x, h⟩
    · exact congrFun hb y
    · have := congrFun ha x
      change u (legX f g x) = a x at this
      rwa [legX_rest f g x h] at this

/-- Step 3 for the set `Q` of (a). -/
theorem glued_meet {f : Z → X} (hf : Function.Injective f) (g : Z → Y) (x : X) (y : Y) :
    legX f g x = legY f y ↔ ∃ z, x = f z ∧ y = g z := by
  constructor
  · intro e
    by_cases h : x ∈ Set.range f
    · obtain ⟨z, rfl⟩ := h
      rw [legX_image hf] at e
      exact ⟨z, rfl, (Sum.inl_injective e).symm⟩
    · rw [legX_rest f g x h] at e
      cases e
  · rintro ⟨z, rfl, rfl⟩
    exact legX_image hf g z

/-- cat.glue.survives.proof. The first four parts are (a), and the last is (b). -/
theorem survives {f : Z → X} (hf : Function.Injective f) (g : Z → Y) :
    ((∀ z, legX f g (f z) = Sum.inl (g z)) ∧
      (∀ (x : X) (h : x ∉ Set.range f), legX f g x = Sum.inr ⟨x, h⟩) ∧
      (∀ y : Y, legY f y = Sum.inl y) ∧
      Pushout (↾f) (↾g) (↾legX f g) (↾(legY f : Y → Glued f Y))) ∧
    ∀ {Q : Type u} (i : X ⟶ Q) (j : Y ⟶ Q), Pushout (↾f) (↾g) i j →
      Function.Injective (fun y => j y) ∧ ∀ x y, i x = j y ↔ ∃ z, x = f z ∧ y = g z := by
  refine ⟨⟨legX_image hf g, legX_rest f g, fun _ => rfl, glued_pushout hf g⟩, fun {Q} i j h => ?_⟩
  -- Step 3. The bijection that respects the legs, by cat.pushouts.dual.
  obtain ⟨v, ⟨hi, hj⟩, iso, -⟩ :=
    (Arche.Lessons.Category.Pushouts.dual (Type u)).2.1 (glued_pushout hf g) h
  have inj : Function.Injective (fun q => v q) := ((isIso_iff_bijective v).mp iso).1
  have vi (x : X) : v (legX f g x) = i x := types_congr_hom hi x
  have vj (y : Y) : v (legY f y) = j y := types_congr_hom hj y
  constructor
  · intro y y' e
    change j y = j y' at e
    rw [← vj, ← vj] at e
    exact Sum.inl_injective (inj e)
  · intro x y
    rw [← vi, ← vj, ← glued_meet hf g]
    exact ⟨fun e => inj e, fun e => congrArg _ e⟩

end Arche.Lessons.Next.N6Glue.Survives
