import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic

/-!
Solutions of two problems on maps: three maps whose neighbouring composites are bijective, and
the number of right and left inverses of a map between finite sets.
-/

namespace Arche.Lessons.First.W1Maps.Problems

open Function

/-! ### Two composites that can be undone -/

section BothComposites

universe u₁ u₂ u₃ u₄

variable {W : Type u₁} {X : Type u₂} {Y : Type u₃} {Z : Type u₄}

/-- Step 1: the middle map is injective by one composite and surjective by the other. -/
lemma middle_bijective {f : W → X} {g : X → Y} {h : Y → Z}
    (hgf : Bijective (g ∘ f)) (hhg : Bijective (h ∘ g)) : Bijective g := by
  have inj : Injective g := hhg.injective.of_comp
  have surj : Surjective g := hgf.surjective.of_comp
  exact ⟨inj, surj⟩

/-- Step 2: with the inverse `g⁻¹` of `g`, `f = g⁻¹ ∘ (g ∘ f)` and `h = (h ∘ g) ∘ g⁻¹`. -/
lemma outer_bijective {f : W → X} {g : X → Y} {h : Y → Z}
    (hgf : Bijective (g ∘ f)) (hhg : Bijective (h ∘ g)) (hg : Bijective g) :
    Bijective f ∧ Bijective h ∧ Bijective (h ∘ g ∘ f) := by
  obtain ⟨g', hleft, hright⟩ := bijective_iff_has_inverse.mp hg
  have hg' : Bijective g' := bijective_iff_has_inverse.mpr ⟨g, hright, hleft⟩
  have ef : f = g' ∘ (g ∘ f) := by
    funext w
    exact (hleft (f w)).symm
  have eh : h = (h ∘ g) ∘ g' := by
    funext y
    exact (congrArg h (hright y)).symm
  have hf : Bijective f := by
    rw [ef]
    exact hg'.comp hgf
  have hh : Bijective h := by
    rw [eh]
    exact hhg.comp hg'
  exact ⟨hf, hh, hhg.comp hf⟩

/-- The map `{0} → {0, 1}` of part (b), with `f 0 = 0`. -/
def exF : Fin 1 → Fin 2 := fun _ => 0

/-- The only map `{0, 1} → {0}`. -/
def exG : Fin 2 → Fin 1 := fun _ => 0

/-- Step 3: the composite is the identity of `{0}`, `f` misses `1`, and `g` identifies `0`
and `1`. -/
lemma example_composite :
    exG ∘ exF = id ∧ Bijective (exG ∘ exF) ∧ ¬ Surjective exF ∧ ¬ Injective exG := by
  have e : exG ∘ exF = id := by
    funext x
    exact Subsingleton.elim _ _
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [e]
    exact bijective_id
  · intro hs
    obtain ⟨x, hx⟩ := hs 1
    exact absurd hx (by simp [exF])
  · intro hi
    have h01 : (0 : Fin 2) = 1 := hi rfl
    exact absurd h01 (by decide)

/-- `x.set.maps.both-composites.solution`: (a) if `g ∘ f` and `h ∘ g` are bijective, then `f`,
`g`, `h` and `h ∘ g ∘ f` are; (b) there are maps `f`, `g` with `g ∘ f` bijective and neither
`f` nor `g` bijective. -/
theorem both_composites_solution :
    (∀ (W : Type u₁) (X : Type u₂) (Y : Type u₃) (Z : Type u₄)
        (f : W → X) (g : X → Y) (h : Y → Z),
        Bijective (g ∘ f) → Bijective (h ∘ g) →
          Bijective f ∧ Bijective g ∧ Bijective h ∧ Bijective (h ∘ g ∘ f)) ∧
      ∃ (W X Y : Type) (f : W → X) (g : X → Y),
        Bijective (g ∘ f) ∧ ¬ Bijective f ∧ ¬ Bijective g := by
  constructor
  · intro W X Y Z f g h hgf hhg
    have hg := middle_bijective hgf hhg
    obtain ⟨hf, hh, hhgf⟩ := outer_bijective hgf hhg hg
    exact ⟨hf, hg, hh, hhgf⟩
  · obtain ⟨-, hb, hs, hi⟩ := example_composite
    exact ⟨Fin 1, Fin 2, Fin 1, exF, exG, hb, fun h => hs h.surjective, fun h => hi h.injective⟩

end BothComposites

/-! ### How many ways to undo a map -/

section CountInverses

universe u v

variable {X : Type u} {Y : Type v}

/-- Step 1: a right inverse is a choice of an element in every fibre. -/
def rightInverseEquiv (f : X → Y) : {s : Y → X // f ∘ s = id} ≃ ∀ y, {x : X // f x = y} where
  toFun s y := ⟨s.1 y, congrFun s.2 y⟩
  invFun c := ⟨fun y => (c y).1, funext fun y => (c y).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step 2: a left inverse of an injective map is fixed on the image and is an arbitrary map
outside it. -/
noncomputable def leftInverseEquiv (f : X → Y) (hf : Injective f) :
    {r : Y → X // r ∘ f = id} ≃ ({y : Y // y ∉ Set.range f} → X) := by
  classical
  exact
  { toFun := fun r y => r.1 y.1
    invFun := fun t =>
      ⟨fun y => if h : y ∈ Set.range f then h.choose else t ⟨y, h⟩, by
        funext x
        have hx : f x ∈ Set.range f := ⟨x, rfl⟩
        simp only [comp_apply, dite_eq_left hx, id_eq]
        -- no contradiction, since `f` is injective
        exact hf hx.choose_spec⟩
    left_inv := by
      rintro ⟨r, hr⟩
      apply Subtype.ext
      funext y
      by_cases h : y ∈ Set.range f
      · simp only [dite_eq_left h]
        calc h.choose = r (f h.choose) := (congrFun hr h.choose).symm
          _ = r y := congrArg r h.choose_spec
      · simp only [dite_eq_right h]
    right_inv := by
      intro t
      funext y
      simp only [dite_eq_right y.2] }

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
/-- Step 1, the number of right inverses. -/
lemma card_right (f : X → Y) :
    Fintype.card {s : Y → X // f ∘ s = id} = ∏ y, Fintype.card {x : X // f x = y} := by
  rw [Fintype.card_congr (rightInverseEquiv f), Fintype.card_pi]

/-- Step 2, the number of left inverses of an injective map. -/
lemma card_left (f : X → Y) (hf : Injective f) :
    Fintype.card {r : Y → X // r ∘ f = id} =
      Fintype.card X ^ (Fintype.card Y - Fintype.card X) := by
  classical
  have image : Fintype.card {y : Y // y ∈ Set.range f} = Fintype.card X :=
    (Fintype.card_congr (Equiv.ofInjective f hf)).symm
  have others : Fintype.card {y : Y // y ∉ Set.range f} = Fintype.card Y - Fintype.card X := by
    rw [Fintype.card_subtype_compl, image]
  rw [Fintype.card_congr (leftInverseEquiv f hf), Fintype.card_fun, others]

/-- Step 2, the degenerate cases: for `m = 0` there is no left inverse if `n > 0`, and one if
`n = 0`. -/
lemma card_left_of_empty (f : X → Y) (hX : Fintype.card X = 0) :
    (0 < Fintype.card Y → Fintype.card {r : Y → X // r ∘ f = id} = 0) ∧
      (Fintype.card Y = 0 → Fintype.card {r : Y → X // r ∘ f = id} = 1) := by
  have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
  have hf : Injective f := fun x => isEmptyElim x
  rw [card_left f hf, hX]
  exact ⟨fun h => by simpa using h.ne', fun h => by simp [h]⟩

omit [Fintype Y] [DecidableEq X] in
/-- Every fibre has exactly one element if and only if the map is bijective. -/
lemma fibres_one_iff (f : X → Y) :
    (∀ y, Fintype.card {x : X // f x = y} = 1) ↔ Bijective f := by
  rw [bijective_iff_existsUnique]
  refine forall_congr' fun y => ?_
  rw [Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨x, hx, fun x' hx' => congrArg Subtype.val (h ⟨x', hx'⟩)⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, fun x' => Subtype.ext (h x'.1 x'.2)⟩

omit [DecidableEq X] in
/-- Step 3, right inverses. -/
lemma one_right_iff (f : X → Y) :
    Fintype.card {s : Y → X // f ∘ s = id} = 1 ↔ Bijective f := by
  rw [card_right, ← fibres_one_iff]
  -- a product of natural numbers is `1` exactly when all factors are
  simp only [Finset.prod_eq_one_iff, Finset.mem_univ, true_imp_iff]

/-- Step 3: for `m ≤ n`, `m ^ (n - m) = 1` exactly if `m = 1` or `n = m`. -/
lemma pow_eq_one_cases {m n : ℕ} (hmn : m ≤ n) : m ^ (n - m) = 1 ↔ m = 1 ∨ n = m := by
  rw [Nat.pow_eq_one]
  omega

/-- Step 3, left inverses. -/
lemma one_left_iff (f : X → Y) :
    Fintype.card {r : Y → X // r ∘ f = id} = 1 ↔ Bijective f ∨ Fintype.card X = 1 := by
  constructor
  · intro h
    -- a map with a left inverse is injective
    obtain ⟨⟨r, hr⟩, -⟩ := Fintype.card_eq_one_iff.mp h
    have hf : Injective f := by
      intro x x' hxx
      calc x = r (f x) := (congrFun hr x).symm
        _ = r (f x') := by rw [hxx]
        _ = x' := congrFun hr x'
    have hmn : Fintype.card X ≤ Fintype.card Y := Fintype.card_le_of_injective f hf
    rw [card_left f hf, pow_eq_one_cases hmn] at h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, h.symm⟩)
  · intro h
    have hf : Injective f := by
      rcases h with h | h
      · exact h.injective
      · -- a map from a set with one element is injective
        have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp h.le
        exact injective_of_subsingleton f
    rw [card_left f hf, pow_eq_one_cases (Fintype.card_le_of_injective f hf)]
    rcases h with h | h
    · exact Or.inr (Fintype.card_of_bijective h).symm
    · exact Or.inl h

/-- `x.set.maps.count-inverses.solution`: for a map `f : X → Y` between sets with `m` and `n`
elements, (a) the number of right inverses is the product of the sizes of the fibres; (b) an
injective `f` has `m ^ (n - m)` left inverses, with `0 ^ 0 = 1`; (c) `f` has exactly one right
inverse iff it is bijective, and exactly one left inverse iff it is bijective or `m = 1`. -/
theorem count_inverses_solution (m n : ℕ) (hm : Fintype.card X = m) (hn : Fintype.card Y = n)
    (f : X → Y) :
    Fintype.card {s : Y → X // f ∘ s = id} = ∏ y, Fintype.card {x : X // f x = y} ∧
      (Injective f → Fintype.card {r : Y → X // r ∘ f = id} = m ^ (n - m)) ∧
      (Fintype.card {s : Y → X // f ∘ s = id} = 1 ↔ Bijective f) ∧
      (Fintype.card {r : Y → X // r ∘ f = id} = 1 ↔ Bijective f ∨ m = 1) := by
  subst hm hn
  exact ⟨card_right f, card_left f, one_right_iff f, one_left_iff f⟩

end CountInverses

end Arche.Lessons.First.W1Maps.Problems
