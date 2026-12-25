import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Arche.Lessons.First.W1Maps.InheritedChoice

/-!
One-sided inverses, the two proofs that injective and surjective agree on finite sets of one
size, and two false claims about inverses and composites.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Maps.InheritedInverses

open Function

universe u v w

variable {X : Type u} {Y : Type v}

/-! ### One-sided inverses -/

/-- Statement 1, first half. No non-emptiness is needed. -/
theorem injective_of_left {f : X → Y} {g : Y → X} (h : g ∘ f = id) : Injective f := by
  intro x x' e
  calc
    x = g (f x) := (congrFun h x).symm
    _ = g (f x') := congrArg g e
    _ = x' := congrFun h x'

/-- Statement 1, second half: values go back, the other points of `Y` go to `x₀`. -/
theorem left_of_injective {f : X → Y} (inj : Injective f) (x₀ : X) :
    ∃ g : Y → X, g ∘ f = id := by
  classical
  refine ⟨fun y => if h : ∃ x, f x = y then h.choose else x₀, funext fun x => ?_⟩
  have h : ∃ x', f x' = f x := ⟨x, rfl⟩
  exact (dite_eq_left h).trans (inj h.choose_spec)

/-- Statement 2, first half. -/
theorem surjective_of_right {f : X → Y} {h : Y → X} (e : f ∘ h = id) : Surjective f :=
  fun y => ⟨h y, congrFun e y⟩

/-- Statement 2, second half: a member of the product of the fibres, by the axiom of choice. -/
theorem right_of_surjective {f : X → Y} (sur : Surjective f) : ∃ h : Y → X, f ∘ h = id := by
  have fibres : ∀ y, Nonempty {x // f x = y} := fun y => (sur y).elim fun x hx => ⟨⟨x, hx⟩⟩
  obtain ⟨h⟩ : Nonempty (∀ y, {x // f x = y}) := ⟨fun y => Classical.choice (fibres y)⟩
  exact ⟨fun y => (h y).val, funext fun y => (h y).2⟩

/-- When `Y` is finite the choices need only induction (grp.order.finite-choice). -/
theorem right_of_surjective_finite [Finite Y] {f : X → Y} (sur : Surjective f) :
    ∃ h : Y → X, f ∘ h = id := by
  obtain ⟨h, hh⟩ := InheritedChoice.finite_choice (fun y => {x | f x = y}) sur
  exact ⟨h, funext hh⟩

/-- Statement 3, the computation. -/
theorem left_eq_right {f : X → Y} {g h : Y → X} (hg : g ∘ f = id) (hh : f ∘ h = id) : g = h :=
  calc
    g = g ∘ id := rfl
    _ = g ∘ (f ∘ h) := by rw [hh]
    _ = (g ∘ f) ∘ h := rfl
    _ = id ∘ h := by rw [hg]
    _ = h := rfl

/-- A bijection has a two-sided inverse: the unique point over `y`. -/
theorem two_sided_of_bijective {f : X → Y} (b : Bijective f) :
    ∃ k : Y → X, k ∘ f = id ∧ f ∘ k = id := by
  have one : ∀ y, ∃! x, f x = y := fun y =>
    (b.2 y).elim fun x hx => ⟨x, hx, fun _ hx' => b.1 (hx'.trans hx.symm)⟩
  exact ⟨fun y => (one y).choose, funext fun x => ((one (f x)).choose_spec.2 x rfl).symm,
    funext fun y => (one y).choose_spec.1⟩

/-- grp.order.one-sided-inverses.proof-send-each-value-back. -/
theorem one_sided_inverses (f : X → Y) :
    (Nonempty X → ((∃ g : Y → X, g ∘ f = id) ↔ Injective f)) ∧
    ((∃ h : Y → X, f ∘ h = id) ↔ Surjective f) ∧
    ((∀ g h : Y → X, g ∘ f = id → f ∘ h = id → g = h) ∧
      ((∃ k : Y → X, k ∘ f = id ∧ f ∘ k = id) ↔ Bijective f) ∧
      ∀ k k' : Y → X, k ∘ f = id ∧ f ∘ k = id → k' ∘ f = id ∧ f ∘ k' = id → k = k') ∧
    -- the hypothesis on `X` is not needed for this half of statement 1
    ((∃ g : Y → X, g ∘ f = id) → Injective f) :=
  ⟨fun ⟨x₀⟩ => ⟨fun ⟨_, h⟩ => injective_of_left h, fun i => left_of_injective i x₀⟩,
    ⟨fun ⟨_, h⟩ => surjective_of_right h, right_of_surjective⟩,
    ⟨fun _ _ => left_eq_right,
      ⟨fun ⟨_, l, r⟩ => ⟨injective_of_left l, surjective_of_right r⟩, two_sided_of_bijective⟩,
      fun _ _ h h' => left_eq_right h.1 h'.2⟩,
    fun ⟨_, h⟩ => injective_of_left h⟩

/-! ### Finite sets of one size, proof A: add up the fibres -/

/-- The fibres partition `X`, so their sizes add up to the size of `X`. -/
theorem card_eq_sum_fibres [Finite X] [Fintype Y] (f : X → Y) :
    Nat.card X = ∑ y, Nat.card {x // f x = y} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun x => ⟨f x, x, rfl⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨_, x, rfl⟩
        rfl }

/-- grp.order.finite-injective-iff-surjective.proof-add-up-the-fibres. -/
theorem finite_by_fibres [Finite X] [Finite Y] (size : Nat.card X = Nat.card Y) (f : X → Y) :
    (Injective f ↔ Surjective f) ∧ (Injective f ↔ Bijective f) := by
  have := Fintype.ofFinite Y
  let k : Y → ℕ := fun y => Nat.card {x // f x = y}
  -- a sum of `n` terms equal to `n`
  have total : ∑ y, k y = ∑ _y : Y, 1 := by
    rw [← card_eq_sum_fibres f, size, Nat.card_eq_fintype_card, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one]
  have inj : Injective f ↔ ∀ y, k y ≤ 1 := by
    constructor
    · intro i y
      exact Finite.card_le_one_iff_subsingleton.mpr
        ⟨fun a b => Subtype.ext (i (a.2.trans b.2.symm))⟩
    · intro h x x' e
      have := Finite.card_le_one_iff_subsingleton.mp (h (f x'))
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, e⟩ : {z // f z = f x'}) ⟨x', rfl⟩)
  have sur : Surjective f ↔ ∀ y, 1 ≤ k y := by
    constructor
    · intro s y
      obtain ⟨x, hx⟩ := s y
      have : Nonempty {x // f x = y} := ⟨⟨x, hx⟩⟩
      exact Nat.card_pos
    · intro h y
      obtain ⟨x, hx⟩ := (Nat.card_pos_iff.mp (h y)).1
      exact ⟨x, hx⟩
  have main : Injective f ↔ Surjective f := by
    rw [inj, sur]
    constructor
    · -- a term `0` would make the sum less than `n`
      intro le y₀
      by_contra h
      have : ∑ y, k y < ∑ _y : Y, 1 :=
        Finset.sum_lt_sum (fun y _ => le y) ⟨y₀, Finset.mem_univ _, by omega⟩
      omega
    · -- a term `≥ 2` would make the sum greater than `n`
      intro ge y₀
      by_contra h
      have : ∑ _y : Y, 1 < ∑ y, k y :=
        Finset.sum_lt_sum (fun y _ => ge y) ⟨y₀, Finset.mem_univ _, by omega⟩
      omega
  exact ⟨main, fun i => ⟨i, main.mp i⟩, fun b => b.1⟩

/-! ### Proof B: induct on the size, then pass to a right inverse -/

/-- Injective implies surjective, by induction on the common size. -/
theorem surjective_by_induction (n : ℕ) : ∀ (X : Type u) (Y : Type v) [Finite X] [Finite Y],
    Nat.card X = n → Nat.card Y = n → ∀ f : X → Y, Injective f → Surjective f := by
  induction n with
  | zero =>
    intro X Y _ _ _ hY f _ y
    have : IsEmpty Y := (Finite.card_eq_zero_iff).mp hY
    exact isEmptyElim y
  | succ n ih =>
    intro X Y _ _ hX hY f inj
    obtain ⟨x₀⟩ : Nonempty X := (Nat.card_pos_iff.mp (by omega)).1
    -- the restriction `X ∖ {x₀} → Y ∖ {f x₀}`
    let f' : {x // x ≠ x₀} → {y // y ≠ f x₀} := fun x => ⟨f x.val, fun e => x.2 (inj e)⟩
    have inj' : Injective f' := fun a b e => Subtype.ext (inj (congrArg Subtype.val e))
    have cX : Nat.card {x // x ≠ x₀} = n := by
      have := Set.ncard_add_ncard_compl ({x₀} : Set X)
      rw [Set.ncard_singleton, hX] at this
      have e : Nat.card {x // x ≠ x₀} = ({x₀}ᶜ : Set X).ncard := rfl
      omega
    have cY : Nat.card {y // y ≠ f x₀} = n := by
      have := Set.ncard_add_ncard_compl ({f x₀} : Set Y)
      rw [Set.ncard_singleton, hY] at this
      have e : Nat.card {y // y ≠ f x₀} = ({f x₀}ᶜ : Set Y).ncard := rfl
      omega
    have sur' := ih _ _ cX cY f' inj'
    intro y
    by_cases h : y = f x₀
    · exact ⟨x₀, h.symm⟩
    · obtain ⟨x, hx⟩ := sur' ⟨y, h⟩
      exact ⟨x.val, congrArg Subtype.val hx⟩

/-- grp.order.finite-injective-iff-surjective.proof-induct-on-the-size. -/
theorem finite_by_induction [Finite X] [Finite Y] (size : Nat.card X = Nat.card Y) (f : X → Y) :
    (Injective f ↔ Surjective f) ∧ (Injective f ↔ Bijective f) := by
  have there : Injective f → Surjective f := surjective_by_induction _ X Y size rfl f
  have back : Surjective f → Injective f := by
    intro sur
    -- a right inverse is injective, so surjective by the first part, so bijective
    obtain ⟨h, fh⟩ := right_of_surjective_finite sur
    have hinj : Injective h := injective_of_left fh
    have hsur : Surjective h := surjective_by_induction _ Y X size.symm rfl h hinj
    obtain ⟨k, kh, hk⟩ := two_sided_of_bijective ⟨hinj, hsur⟩
    have e : f = k :=
      calc
        f = f ∘ (h ∘ k) := by rw [hk]; rfl
        _ = (f ∘ h) ∘ k := rfl
        _ = k := by rw [fh]; rfl
    rw [e]
    exact injective_of_left hk
  exact ⟨⟨there, back⟩, fun i => ⟨i, there i⟩, fun b => b.1⟩

/-! ### A left inverse need not be unique -/

/-- The set `{1, 2}`. -/
abbrev Two := {n : ℕ // n = 1 ∨ n = 2}

/-- The set `{1, 2, 3}`. -/
abbrev Three := {n : ℕ // n = 1 ∨ n = 2 ∨ n = 3}

/-- The inclusion `{1, 2} → {1, 2, 3}`. -/
def incl : Two → Three := fun n => ⟨n.val, n.2.elim Or.inl fun h => Or.inr (Or.inl h)⟩

/-- The left inverse that sends `3` to `a`. -/
def back (a : Two) : Three → Two := fun n =>
  if h : n.val = 1 ∨ n.val = 2 then ⟨n.val, h⟩ else a

/-- A left inverse of an injective map with `m` points into `n` points is a free choice of
images for the `n - m` points outside the image. -/
theorem number_of_left_inverses [Finite X] [Finite Y] {f : X → Y} (inj : Injective f) :
    Nat.card {g : Y → X // g ∘ f = id} = Nat.card X ^ (Nat.card Y - Nat.card X) := by
  classical
  let e : {g : Y → X // g ∘ f = id} ≃ ({y // y ∈ (Set.range f)ᶜ} → X) :=
    { toFun := fun g y => g.val y.val
      invFun := fun c => ⟨fun y => if h : ∃ x, f x = y then h.choose else c ⟨y, h⟩,
        funext fun x => by
          have h : ∃ x', f x' = f x := ⟨x, rfl⟩
          exact (dite_eq_left h).trans (inj h.choose_spec)⟩
      left_inv := by
        rintro ⟨g, hg⟩
        refine Subtype.ext (funext fun y => ?_)
        by_cases h : ∃ x, f x = y
        · refine (dite_eq_left h).trans ?_
          have := congrFun hg h.choose
          exact this.symm.trans (congrArg g h.choose_spec)
        · exact dite_eq_right h
      right_inv := fun c => funext fun y => dite_eq_right y.2 }
  have out : Nat.card {y // y ∈ (Set.range f)ᶜ} = Nat.card Y - Nat.card X := by
    have h := Set.ncard_add_ncard_compl (Set.range f)
    have r : (Set.range f).ncard = Nat.card X := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]
    have s : Nat.card {y // y ∈ (Set.range f)ᶜ} = ((Set.range f)ᶜ).ncard := rfl
    omega
  rw [Nat.card_congr e, Nat.card_fun, out]

/-- No injective map with two left inverses has a domain with fewer than two points or a
codomain with fewer than three. -/
theorem left_inverse_witness_minimal {f : X → Y} (inj : Injective f) {g g' : Y → X}
    (hg : g ∘ f = id) (hg' : g' ∘ f = id) (ne : g ≠ g') :
    Nontrivial X ∧ (Finite Y → 3 ≤ Nat.card Y) := by
  -- with at most one point in `X` there is at most one map into it
  have nt : Nontrivial X := by
    by_contra h
    have : Subsingleton X := not_nontrivial_iff_subsingleton.mp h
    exact ne (funext fun y => Subsingleton.elim _ _)
  refine ⟨nt, fun _ => ?_⟩
  by_contra small
  have : Finite X := Finite.of_injective f inj
  have two : 1 < Nat.card X := Finite.one_lt_card_iff_nontrivial.mpr nt
  have le : Nat.card X ≤ Nat.card Y := Nat.card_le_card_of_injective f inj
  -- as many points on both sides, so `f` is a bijection and has one left inverse
  have b : Bijective f := (finite_by_fibres (by omega) f).2.mp inj
  obtain ⟨k, _, fk⟩ := two_sided_of_bijective b
  exact ne ((left_eq_right hg fk).trans (left_eq_right hg' fk).symm)

/-- grp.order.false-left-inverse-unique.witness. -/
theorem left_inverse_not_unique :
    (Injective incl ∧
      (let g₁ := back ⟨1, Or.inl rfl⟩
        let g₂ := back ⟨2, Or.inr rfl⟩
        g₁ ⟨3, Or.inr (Or.inr rfl)⟩ = ⟨1, Or.inl rfl⟩ ∧
        g₂ ⟨3, Or.inr (Or.inr rfl)⟩ = ⟨2, Or.inr rfl⟩ ∧ g₁ ≠ g₂ ∧
        ∀ g : Three → Two, g ∘ incl = id ↔ g = g₁ ∨ g = g₂)) ∧
    (∀ (X : Type u) (Y : Type v) (f : X → Y), Injective f → ∀ g g' : Y → X,
      g ∘ f = id → g' ∘ f = id → g ≠ g' → Nontrivial X ∧ (Finite Y → 3 ≤ Nat.card Y)) ∧
    (∀ (X : Type u) (Y : Type v) [Finite X] [Finite Y] (f : X → Y), Injective f →
      Nat.card {g : Y → X // g ∘ f = id} = Nat.card X ^ (Nat.card Y - Nat.card X)) ∧
    -- where the argument fails: only the values on the image of `f` are determined
    (∀ (X : Type u) (Y : Type v) (f : X → Y) (g g' : Y → X), g ∘ f = id →
      (g' ∘ f = id ↔ ∀ y ∈ Set.range f, g' y = g y)) := by
  have at3 : ∀ a, back a ⟨3, Or.inr (Or.inr rfl)⟩ = a := fun a => dite_eq_right (by decide)
  have isLeft : ∀ a, back a ∘ incl = id := fun a => funext fun n => dite_eq_left n.2
  refine ⟨⟨injective_of_left (isLeft ⟨1, Or.inl rfl⟩), at3 _, at3 _, ?_, ?_⟩,
    fun X Y f i g g' h h' ne => left_inverse_witness_minimal i h h' ne,
    fun X Y _ _ f i => number_of_left_inverses i, ?_⟩
  · intro e
    have := congrArg Subtype.val ((at3 _).symm.trans ((congrFun e _).trans (at3 _)))
    exact absurd this (by decide)
  · intro g
    constructor
    · intro hg
      -- `g` fixes `1` and `2`, and sends `3` to `1` or to `2`
      have only : g = back (g ⟨3, Or.inr (Or.inr rfl)⟩) := by
        funext n
        by_cases h : n.val = 1 ∨ n.val = 2
        · exact (congrFun hg ⟨n.val, h⟩).trans (dite_eq_left h).symm
        · obtain ⟨n, hn⟩ := n
          obtain rfl : n = 3 := by
            simp only at h
            omega
          exact (at3 _).symm
      rcases h3 : g ⟨3, Or.inr (Or.inr rfl)⟩ with ⟨n, rfl | rfl⟩
      · exact Or.inl (only.trans (congrArg back h3))
      · exact Or.inr (only.trans (congrArg back h3))
    · rintro (rfl | rfl) <;> exact isLeft _
  · intro X Y f g g' hg
    constructor
    · rintro hg' _ ⟨x, rfl⟩
      exact (congrFun hg' x).trans (congrFun hg x).symm
    · intro same
      exact funext fun x => (same _ ⟨x, rfl⟩).trans (congrFun hg x)

/-! ### A bijective composite of two maps that are not bijective -/

/-- The set `{1}`. -/
abbrev One := {n : ℕ // n = 1}

/-- The inclusion `{1} → {1, 2}`. -/
def inclOne : One → Two := fun n => ⟨n.val, Or.inl n.2⟩

/-- The constant map `{1, 2} → {1}`. -/
def constOne : Two → One := fun _ => ⟨1, rfl⟩

/-- grp.order.false-composite-bijective.witness. The example, what does follow in general, and
the case of a finite middle set of the size of the first. -/
theorem composite_bijective_fails :
    (constOne ∘ inclOne = id ∧ Bijective (constOne ∘ inclOne) ∧ ¬ Surjective inclOne ∧
      ¬ Injective constOne) ∧
    ∀ (X : Type u) (Y : Type v) (Z : Type w) (f : X → Y) (g : Y → Z), Bijective (g ∘ f) →
      Injective f ∧ Surjective g ∧
      (Finite X → Finite Y → Nat.card Y = Nat.card X → Bijective f ∧ Bijective g) := by
  have comp : constOne ∘ inclOne = id := funext fun n => Subtype.ext n.2.symm
  refine ⟨⟨comp, comp ▸ bijective_id, ?_, ?_⟩, ?_⟩
  · intro s
    obtain ⟨n, hn⟩ := s ⟨2, Or.inr rfl⟩
    have h2 : n.val = 2 := congrArg Subtype.val hn
    have h1 := n.2
    omega
  · intro i
    have := i (show constOne ⟨1, Or.inl rfl⟩ = constOne ⟨2, Or.inr rfl⟩ from rfl)
    exact absurd (congrArg Subtype.val this) (by decide)
  · intro X Y Z f g b
    have fi : Injective f := fun x x' e => b.1 (congrArg g e)
    have gs : Surjective g := fun z => (b.2 z).elim fun x hx => ⟨f x, hx⟩
    refine ⟨fi, gs, fun _ _ size => ?_⟩
    have fb : Bijective f := (finite_by_fibres size.symm f).2.mp fi
    obtain ⟨k, kf, fk⟩ := two_sided_of_bijective fb
    -- `g = (g ∘ f) ∘ f⁻¹`
    have e : g = (g ∘ f) ∘ k :=
      calc
        g = g ∘ (f ∘ k) := by rw [fk]; rfl
        _ = (g ∘ f) ∘ k := rfl
    refine ⟨fb, ?_⟩
    rw [e]
    exact b.comp ⟨injective_of_left fk, surjective_of_right kf⟩

end Arche.Lessons.First.W1Maps.InheritedInverses
