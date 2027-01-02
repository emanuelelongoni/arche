import Arche.Lessons.Next.N8Choice.Climb
import Arche.Lessons.Next.N8Choice.WellOrderedReals
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# However small the steps are

(a) The climb for the rule `(1 + sup A) / 2` on `[0, 1]`. (b) A climb of real numbers whose rule
passes every bounded set has a countable initial part without an upper bound.
-/

namespace Arche.Lessons.Next.N8Choice.SmallSteps

open Climb WellOrderedReals

/-- The interval `[0, 1]`. -/
abbrev I : Type := Set.Icc (0 : ℝ) 1

/-- The least upper bound of a set of points of `[0, 1]`, as a real number. -/
noncomputable def sup (A : Set I) : ℝ := sSup (Subtype.val '' A)

theorem isLUB_sup {A : Set I} (hA : A.Nonempty) : IsLUB (Subtype.val '' A) (sup A) :=
  isLUB_csSup (hA.image _) ⟨1, by rintro _ ⟨x, -, rfl⟩; exact x.2.2⟩

theorem sup_mem {A : Set I} (hA : A.Nonempty) : 0 ≤ sup A ∧ sup A ≤ 1 := by
  obtain ⟨a, ha⟩ := id hA
  exact ⟨a.2.1.trans ((isLUB_sup hA).1 ⟨a, ha, rfl⟩),
    (isLUB_sup hA).2 (by rintro _ ⟨x, -, rfl⟩; exact x.2.2)⟩

open Classical in
/-- The rule of (a): `f ∅ = 0`, and `f A = (1 + s) / 2` with `s` the least upper bound of `A`. -/
noncomputable def half (A : Set I) : I :=
  if h : A.Nonempty then
    ⟨(1 + sup A) / 2, by have := sup_mem h; constructor <;> linarith⟩
  else ⟨0, by norm_num⟩

theorem half_empty : ((half ∅ : I) : ℝ) = 0 := by simp [half]

theorem half_of_isLUB {A : Set I} (hA : A.Nonempty) {s : ℝ} (hs : IsLUB (Subtype.val '' A) s) :
    (half A : ℝ) = (1 + s) / 2 := by
  rw [half, dite_eq_left hA]
  change (1 + sup A) / 2 = (1 + s) / 2
  rw [(isLUB_sup hA).unique hs]

/-- The number `1 - 2⁻ⁿ`. -/
noncomputable def pt (n : ℕ) : I :=
  ⟨1 - (1 / 2) ^ n, by
    have h1 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have h2 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> linarith⟩

/-- The number `1`. -/
def one : I := ⟨1, by norm_num⟩

theorem pt_val (n : ℕ) : (pt n : ℝ) = 1 - (1 / 2) ^ n := rfl

theorem pt_strictMono : StrictMono pt := by
  intro m n h
  have : ((1 : ℝ) / 2) ^ n < (1 / 2) ^ m := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h
  change (pt m : ℝ) < pt n
  rw [pt_val, pt_val]; linarith

theorem pt_lt_one (n : ℕ) : pt n < one := by
  change (1 : ℝ) - (1 / 2) ^ n < 1
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  linarith

/-- The numbers `1 - 2⁻ⁿ` have the least upper bound `1`. -/
theorem isLUB_pts : IsLUB (Subtype.val '' Set.range pt) 1 := by
  constructor
  · rintro _ ⟨x, -, rfl⟩; exact x.2.2
  · intro b hb
    by_contra h
    replace h := not_le.mp h
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (1 : ℝ) / 2 < 1)
    have h1 : (pt n : ℝ) ≤ b := hb ⟨pt n, ⟨n, rfl⟩, rfl⟩
    rw [pt_val] at h1
    linarith

/-- The set in which the climb ends: all `1 - 2⁻ⁿ`, and `1`. -/
noncomputable def W : Set I := Set.range pt ∪ {one}

/-- The usual order on `W`. -/
def usual (y x : I) : Prop := y ∈ W ∧ x ∈ W ∧ y < x

theorem wellOrders_usual : WellOrders W usual where
  mem _ _ h := ⟨h.1, h.2.1⟩
  irrefl _ h := lt_irrefl _ h.2.2
  trans _ _ _ h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  total x hx y hy := by
    rcases lt_trichotomy x y with h | h | h
    · exact Or.inl ⟨hx, hy, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hy, hx, h⟩)
  least S hS hn := by
    classical
    by_cases h : ∃ n, pt n ∈ S
    · refine ⟨pt (Nat.find h), Nat.find_spec h, fun y hy => ?_⟩
      have hm : pt (Nat.find h) ∈ W := hS (Nat.find_spec h)
      rcases hS hy with ⟨n, rfl⟩ | h1
      · rcases (Nat.find_min' h hy).eq_or_lt with h2 | h2
        · exact Or.inl (congrArg pt h2)
        · exact Or.inr ⟨hm, hS hy, pt_strictMono h2⟩
      · have h1 : y = one := h1
        subst h1
        exact Or.inr ⟨hm, hS hy, pt_lt_one _⟩
    · have hall : ∀ y ∈ S, y = one := fun y hy =>
        (hS hy).resolve_left fun ⟨n, hn⟩ => h ⟨n, hn ▸ hy⟩
      obtain ⟨m, hm⟩ := hn
      exact ⟨m, hm, fun y hy => Or.inl ((hall m hm).trans (hall y hy).symm)⟩

theorem below_pt (n : ℕ) : below usual (pt n) = pt '' Set.Iio n := by
  ext y
  constructor
  · rintro ⟨⟨m, rfl⟩ | h, -, hlt⟩
    · exact ⟨m, pt_strictMono.lt_iff_lt.mp hlt, rfl⟩
    · have h : y = one := h
      subst h
      exact absurd hlt (pt_lt_one n).asymm
  · rintro ⟨m, hm, rfl⟩
    exact ⟨Or.inl ⟨m, rfl⟩, Or.inl ⟨n, rfl⟩, pt_strictMono hm⟩

theorem below_one : below usual one = Set.range pt := by
  ext y
  constructor
  · rintro ⟨h | h, -, hlt⟩
    · exact h
    · have h : y = one := h
      subst h
      exact absurd hlt (lt_irrefl _)
  · rintro ⟨m, rfl⟩
    exact ⟨Or.inl ⟨m, rfl⟩, Or.inr rfl, pt_lt_one m⟩

/-- The first values are `0, 1/2, 3/4, …`: after `pt 0, …, pt (n-1)` the rule names `pt n`. -/
theorem half_pts (n : ℕ) : half (pt '' Set.Iio n) = pt n := by
  apply Subtype.ext
  rcases n with _ | n
  · have : pt '' Set.Iio 0 = ∅ := by simp
    rw [this, half_empty, pt_val]; norm_num
  · have hl : IsLUB (Subtype.val '' (pt '' Set.Iio (n + 1))) (pt n : ℝ) := by
      apply IsGreatest.isLUB
      refine ⟨⟨pt n, ⟨n, Nat.lt_succ_self n, rfl⟩, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact pt_strictMono.monotone (Nat.lt_succ_iff.mp hm)
    have hne : (pt '' Set.Iio (n + 1)).Nonempty := ⟨pt n, n, Nat.lt_succ_self n, rfl⟩
    rw [half_of_isLUB hne hl, pt_val, pt_val, pow_succ]
    ring

/-- The value at the set of all `1 - 2⁻ⁿ` is `1`. -/
theorem half_range : half (Set.range pt) = one := by
  apply Subtype.ext
  rw [half_of_isLUB (Set.range_nonempty pt) isLUB_pts]
  change ((1 : ℝ) + 1) / 2 = 1
  norm_num

/-- The value at `W` is `1` again. -/
theorem half_W : half W = one := by
  have hl : IsLUB (Subtype.val '' W) 1 := by
    apply IsGreatest.isLUB
    exact ⟨⟨one, Or.inr rfl, rfl⟩, by rintro _ ⟨x, -, rfl⟩; exact x.2.2⟩
  apply Subtype.ext
  rw [half_of_isLUB ⟨one, Or.inr rfl⟩ hl]
  change ((1 : ℝ) + 1) / 2 = 1
  norm_num

/-- Step 1: `W` with the usual order is a climb. -/
theorem isClimb_W : IsClimb half W usual where
  toWellOrders := wellOrders_usual
  step := by
    rintro x (⟨n, rfl⟩ | h)
    · rw [below_pt, half_pts]
    · have h : x = one := h
      subst h
      rw [below_one, half_range]

section partB

variable {f : Set ℝ → ℝ} {V : Set ℝ} {r : ℝ → ℝ → Prop}

/-- The initial part `U` of Step 3: each element, with all before it, has an upper bound. -/
def U (V : Set ℝ) (r : ℝ → ℝ → Prop) : Set ℝ := {x | x ∈ V ∧ BddAbove (below r x ∪ {x})}

/-- Step 2: the climb has no upper bound. -/
theorem not_bddAbove (hf : ∀ A, BddAbove A → ∀ a ∈ A, a < f A) (hb : f V ∈ V) :
    ¬ BddAbove V := fun h => lt_irrefl _ (hf V h _ hb)

/-- `U` is an initial part. -/
theorem U_down (hV : IsClimb f V r) {x y : ℝ} (hx : x ∈ U V r) (hy : r y x) : y ∈ U V r := by
  refine ⟨(hV.mem _ _ hy).1, hx.2.mono ?_⟩
  rintro z (hz | hz)
  · exact Or.inl (hV.trans _ _ _ hz hy)
  · have hz : z = y := hz
    subst hz; exact Or.inl hy

/-- On `U` an element that comes later is larger. -/
theorem U_lt (hf : ∀ A, BddAbove A → ∀ a ∈ A, a < f A) (hV : IsClimb f V r) {x y : ℝ}
    (hx : x ∈ U V r) (hy : r y x) : y < x := by
  have h := hf (below r x) (hx.2.mono Set.subset_union_left) y hy
  rwa [hV.step x hx.1] at h

/-- On `U` the order of the climb is the usual order. -/
theorem U_order (hf : ∀ A, BddAbove A → ∀ a ∈ A, a < f A) (hV : IsClimb f V r) {x y : ℝ}
    (hx : x ∈ U V r) (hy : y ∈ U V r) : r y x ↔ y < x := by
  refine ⟨U_lt hf hV hx, fun h => ?_⟩
  rcases hV.total y hy.1 x hx.1 with h1 | h1 | h1
  · exact h1
  · exact absurd h1 h.ne
  · exact absurd (U_lt hf hV hy h1) h.asymm

/-- Step 3: `U` is countable, being well-ordered by the usual order. -/
theorem U_countable (hf : ∀ A, BddAbove A → ∀ a ∈ A, a < f A) (hV : IsClimb f V r) :
    (U V r).Countable := by
  refine countable_of_wellOrdered _ fun S hS hn => ?_
  obtain ⟨m, hm, hmin⟩ := hV.least S (fun x hx => (hS hx).1) hn
  exact ⟨m, hm, fun y hy => (hmin y hy).elim le_of_eq fun h => (U_lt hf hV (hS hy) h).le⟩

/-- Step 3: `U` has no upper bound. -/
theorem U_not_bddAbove (hf : ∀ A, BddAbove A → ∀ a ∈ A, a < f A) (hV : IsClimb f V r)
    (hb : f V ∈ V) : ¬ BddAbove (U V r) := by
  intro h
  have hne : U V r ≠ V := fun h' => not_bddAbove hf hb (h' ▸ h)
  obtain ⟨x, hx, hUx⟩ := eq_below (C := U V r) hV.toWellOrders (fun x hx => hx.1)
    (fun x hx y hy => U_down hV hx hy) hne
  have hxU : x ∈ U V r := ⟨hx, (hUx ▸ h).union bddAbove_singleton⟩
  rw [hUx] at hxU
  exact hV.irrefl x hxU

end partB

/-- **x.set.choice.small-steps.solution**. -/
theorem small_steps :
    -- (a): the rule, the set `W` with its order, and the two sets with the same value
    (((half ∅ : I) : ℝ) = 0 ∧
      (∀ A : Set I, A.Nonempty → ∀ s, IsLUB (Subtype.val '' A) s → (half A : ℝ) = (1 + s) / 2) ∧
      W = {x : I | (∃ n : ℕ, (x : ℝ) = 1 - (1 / 2) ^ n) ∨ (x : ℝ) = 1} ∧
      IsClimb half W usual ∧ half W ∈ W ∧
      (∀ V r, IsClimb half V r → half V ∈ V → V = W ∧ r = usual) ∧
      half {x : I | ∃ n : ℕ, (x : ℝ) = 1 - (1 / 2) ^ n} = half W ∧ (half W : ℝ) = 1 ∧
      {x : I | ∃ n : ℕ, (x : ℝ) = 1 - (1 / 2) ^ n} ≠ W) ∧
    -- (b) and (c): the climb and its countable initial part `U` pass every bound
    (∀ f : Set ℝ → ℝ, (∀ A, BddAbove A → ∀ a ∈ A, a < f A) →
      ∀ V r, IsClimb f V r → f V ∈ V →
        ¬ BddAbove V ∧ U V r ⊆ V ∧ (∀ x ∈ U V r, ∀ y, r y x → y ∈ U V r) ∧
        (∀ x ∈ U V r, ∀ y ∈ U V r, (r y x ↔ y < x)) ∧
        (U V r).Countable ∧ ¬ BddAbove (U V r)) := by
  have hr : {x : I | ∃ n : ℕ, (x : ℝ) = 1 - (1 / 2) ^ n} = Set.range pt := by
    ext x
    exact ⟨fun ⟨n, h⟩ => ⟨n, Subtype.ext h.symm⟩, fun ⟨n, h⟩ => ⟨n, h ▸ rfl⟩⟩
  have hb : half W ∈ W := by rw [half_W]; exact Or.inr rfl
  refine ⟨⟨half_empty, fun A hA s hs => half_of_isLUB hA hs, ?_, isClimb_W, hb, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have : {x : I | (∃ n : ℕ, (x : ℝ) = 1 - (1 / 2) ^ n) ∨ (x : ℝ) = 1}
        = {x : I | ∃ n : ℕ, (x : ℝ) = 1 - (1 / 2) ^ n} ∪ {one} := by
      ext x
      exact or_congr Iff.rfl ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [this, hr]; rfl
  · intro V r hV hVb
    obtain ⟨h1, h2⟩ := eq_top hV hVb
    obtain ⟨h3, h4⟩ := eq_top isClimb_W hb
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · rw [hr, half_range, half_W]
  · rw [half_W]; rfl
  · rw [hr]
    intro h
    have : one ∈ Set.range pt := h ▸ Or.inr rfl
    obtain ⟨n, hn⟩ := this
    exact (pt_lt_one n).ne hn
  · intro f hf V r hV hVb
    exact ⟨not_bddAbove hf hVb, fun x hx => hx.1, fun x hx y hy => U_down hV hx hy,
      fun x hx y hy => U_order hf hV hx hy, U_countable hf hV, U_not_bddAbove hf hV hVb⟩

end Arche.Lessons.Next.N8Choice.SmallSteps
