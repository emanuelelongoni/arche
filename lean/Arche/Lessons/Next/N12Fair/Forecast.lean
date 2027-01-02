import Arche.Lessons.Next.N12Fair.SharedE

/-!
# An honest forecast that fails

The forecast at the time `t` is the chance of the event `A`, given the values of the first `t`
observations: a quotient of the chances of two events.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.Forecast
open Finset Arche.Lessons.FiniteChance SharedE
open Martingale (cell Fair split_sum)
open scoped Classical

variable {Ω : Type} [Fintype Ω] {V : Type*}

/-- `M_t`, the chance of `A`, given the values that the first `t` observations have at `x`. -/
def forecast (P : Space.Law Ω) (X : ℕ → Ω → V) (A : Ω → Prop) (t : ℕ) (x : Ω) : ℝ :=
  Space.P P (fun y => A y ∧ past X t y = past X t x) / Space.P P (fun y => past X t y = past X t x)

variable {P : Space.Law Ω} {X : ℕ → Ω → V} {A : Ω → Prop}

lemma chance_eq (P : Space.Law Ω) (B : Ω → Prop) : Space.P P B = ∑ x, if B x then P.w x else 0 := by
  simp [Space.P, Space.E]

lemma forecast_known (t : ℕ) : Known X t (forecast P X A t) := fun x y e => by
  simp only [forecast, e]

/-- The sum of `M_t` over an event `B` that fixes the first `t` observations is `P(A ∩ B)`. -/
lemma on_cell (pos : ∀ x, 0 < P.w x) (t : ℕ) (i : History V) :
    ∑ x ∈ cell (past X) t i, P.w x * (forecast P X A t x - if A x then 1 else 0) = 0 := by
  rcases (cell (past X) t i).eq_empty_or_nonempty with e | ⟨y, hy⟩
  · rw [e, sum_empty]
  obtain rfl := (mem_filter.1 hy).2
  have pB : 0 < Space.P P fun x => past X t x = past X t y := by
    rw [chance_eq, ← sum_filter]
    exact sum_pos (fun x _ => pos x) ⟨y, by simp⟩
  have value : ∑ x ∈ cell (past X) t (past X t y), P.w x * forecast P X A t x =
      Space.P P fun x => A x ∧ past X t x = past X t y := by
    rw [sum_congr rfl (g := fun x => P.w x * forecast P X A t y) fun x hx => by
      rw [forecast_known t x y (mem_filter.1 hx).2], ← sum_mul]
    rw [forecast, cell, sum_filter, ← chance_eq, mul_div_cancel₀ _ pB.ne']
  simp only [mul_sub, sum_sub_distrib, value]
  rw [chance_eq, cell, sum_filter, sub_eq_zero]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : A x <;> by_cases b : past X t x = past X t y <;> simp [a, b]

/-- Step 1, part (a). -/
lemma martingale (pos : ∀ x, 0 < P.w x) (n : ℕ) : IsMartingale P X (forecast P X A) n := by
  refine ⟨fun t _ => forecast_known t, fun t _ i => ?_⟩
  -- `B` is a union of events that fix the next observation too
  have next : ∑ x ∈ cell (past X) t i,
      P.w x * (forecast P X A (t + 1) x - if A x then 1 else 0) = 0 := by
    refine Eq.trans ?_ (add_cells (K := fun x => if past X t x = i then 1 else 0) (fun x y e => by
      simp only [past_mono t.le_succ e]) (on_cell (X := X) (A := A) pos (t + 1)))
    rw [cell, sum_filter]
    exact sum_congr rfl fun x _ => by split <;> simp
  have now := on_cell (X := X) (A := A) pos t i
  simp only [mul_sub, sum_sub_distrib] at next now
  linarith

lemma start (x : Ω) : forecast P X A 0 x = Space.P P A := by
  have one : Space.P P (fun _ => True) = 1 := by simp [Space.P, Space.const]
  have e (y : Ω) : past X 0 y = past X 0 x := rfl
  simp only [forecast, e, and_true, one, div_one]

/-- `t` is the first time with a forecast of at least `r`. -/
def First (P : Space.Law Ω) (X : ℕ → Ω → V) (A : Ω → Prop) (r : ℝ) (t : ℕ) (x : Ω) : Prop :=
  r ≤ forecast P X A t x ∧ ∀ s < t, ¬ r ≤ forecast P X A s x

/-- `C`: the forecast is at least `r` at some time `t ≤ n`. -/
def High (P : Space.Law Ω) (X : ℕ → Ω → V) (A : Ω → Prop) (n : ℕ) (r : ℝ) (x : Ω) : Prop :=
  ∃ t ≤ n, r ≤ forecast P X A t x

lemma first_known (r : ℝ) (t : ℕ) : Known X t (First P X A r t) := fun x y e => by
  have k (s : ℕ) (hs : s ≤ t) : forecast P X A s x = forecast P X A s y :=
    forecast_known s x y (past_mono hs e)
  rw [First, First, k t le_rfl]
  exact propext (and_congr_right fun _ => forall₂_congr fun s hs => by rw [k s hs.le])

/-- `C` is the disjoint union of the events that `t` is the first time. -/
lemma high_split (n : ℕ) (r : ℝ) (x : Ω) (c : ℝ) :
    (if High P X A n r x then c else 0) =
      ∑ t ∈ range (n + 1), if First P X A r t x then c else 0 := by
  split_ifs with h
  · obtain ⟨t, tn, ht⟩ := h
    have e : ∃ t, r ≤ forecast P X A t x := ⟨t, ht⟩
    rw [sum_eq_single (Nat.find e), ite_eq_left ⟨Nat.find_spec e, fun s hs => Nat.find_min e hs⟩]
    · intro s _ ne
      refine ite_eq_right fun f => ne ?_
      exact ((Nat.find_eq_iff e).2 f).symm
    · intro no
      exact absurd (mem_range.2 (Nat.lt_succ_of_le ((Nat.find_min' e ht).trans tn))) no
  · exact (sum_eq_zero fun t ht => ite_eq_right fun f =>
      h ⟨t, Nat.lt_succ_iff.1 (mem_range.1 ht), f.1⟩).symm

/-- `P(A ∩ C) ≥ r P(C)`: add over the first times. -/
lemma likely (pos : ∀ x, 0 < P.w x) (n : ℕ) (r : ℝ) :
    r * Space.P P (High P X A n r) ≤ Space.P P fun x => A x ∧ High P X A n r x := by
  have split : Space.P P (fun x => A x ∧ High P X A n r x) =
      ∑ x, if High P X A n r x then P.w x * (if A x then 1 else 0) else 0 := by
    rw [chance_eq]
    exact sum_congr rfl fun x _ => by by_cases a : A x <;> simp [a]
  rw [split, chance_eq]
  simp only [high_split]
  rw [sum_comm, sum_comm (s := univ), mul_sum]
  refine sum_le_sum fun t _ => ?_
  have k := add_cells (K := fun x => if First P X A r t x then 1 else 0) (fun x y e => by
    simp only [first_known r t x y e]) (on_cell (X := X) (A := A) pos t)
  simp only [mul_sub, sum_sub_distrib, sub_eq_zero] at k
  calc r * ∑ x, (if First P X A r t x then P.w x else 0)
      ≤ ∑ x, (if First P X A r t x then 1 else 0) * (P.w x * forecast P X A t x) := by
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        split_ifs with f
        · have := mul_le_mul_of_nonneg_left f.1 (P.pos x); linarith
        · simp
    _ = _ := by
        rw [k]
        exact sum_congr rfl fun x _ => by simp only [ite_mul, one_mul, zero_mul]

/-- Step 2, part (b). -/
lemma rarely (pos : ∀ x, 0 < P.w x) (n : ℕ) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    Space.P P (fun x => High P X A n r x ∧ ¬ A x) ≤ (1 - r) / r * Space.P P A := by
  have k := likely (X := X) (A := A) pos n r
  have le : Space.P P (fun x => A x ∧ High P X A n r x) ≤ Space.P P A :=
    Space.eventMono P fun _ h => h.1
  have parts : Space.P P (fun x => High P X A n r x ∧ ¬ A x) =
      Space.P P (High P X A n r) - Space.P P fun x => A x ∧ High P X A n r x := by
    rw [chance_eq, chance_eq, chance_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases a : A x <;> by_cases b : High P X A n r x <;> simp [a, b]
  have small : Space.P P (High P X A n r) ≤ Space.P P A / r := by
    rw [le_div_iff₀ r0]; linarith
  calc _ ≤ (1 - r) * Space.P P (High P X A n r) := by rw [parts]; linarith
    _ ≤ (1 - r) * (Space.P P A / r) := mul_le_mul_of_nonneg_left small (by linarith)
    _ = _ := by ring

/-! ## Step 3: the bound is reached -/

/-- The chances of the three outcomes: `none` means that `M_1 = 0`, and `some b` means that `M_1 = r`
and that afterwards `A` happens or not, as `b` says. -/
def weight (p r : ℝ) : Option Bool → ℝ
  | none => 1 - p / r
  | some true => p / r * r
  | some false => p / r * (1 - r)

/-- The outcomes with a positive chance. -/
abbrev Outcome (p r : ℝ) := {x : Option Bool // 0 < weight p r x}

lemma sum_outcome {p r : ℝ} (w0 : ∀ x, 0 ≤ weight p r x) (B : Option Bool → Prop) :
    ∑ x : Outcome p r, (if B x then weight p r x else 0) =
      ∑ x, if B x then weight p r x else 0 := by
  rw [← sum_filter_of_ne (p := fun x => 0 < weight p r x) fun x _ h => (w0 x).lt_of_ne fun e =>
    h (by rw [← e, ite_self])]
  exact (sum_subtype (univ.filter fun x => 0 < weight p r x) (by simp)
    fun x => if B x then weight p r x else 0).symm

/-- The probability space with these outcomes. -/
def outcomes (p r : ℝ) (w0 : ∀ x, 0 ≤ weight p r x) : Space.Law (Outcome p r) where
  w x := weight p r x
  pos x := w0 x
  total := by
    have all : ∑ x : Outcome p r, weight p r x = ∑ x, weight p r x := by
      simpa using sum_outcome w0 fun _ => True
    rw [all, Fintype.sum_option, Fintype.sum_bool, weight, weight, weight]
    ring

/-- One sees first whether `M_1 = r`, and then whether `A` happens. -/
def seen {p r : ℝ} (t : ℕ) (x : Outcome p r) : Prop :=
  if t = 0 then x.1 ≠ none else x.1 = some true

/-- Step 3, part (c). -/
lemma reached (p r : ℝ) (p0 : 0 ≤ p) (pr : p ≤ r) (r0 : 0 < r) (r1 : r < 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (P : Space.Law Ω) (X : ℕ → Ω → Prop) (A : Ω → Prop),
      (∀ x, 0 < P.w x) ∧ Space.P P A = p ∧
      (∀ x, forecast P X A 1 x = r ∨ forecast P X A 1 x = 0) ∧
      Space.P P (fun x => forecast P X A 1 x = r) = p / r ∧
      (∀ x, forecast P X A 2 x = if A x then 1 else 0) ∧
      ∀ n, 1 ≤ n → Space.P P (fun x => High P X A n r x ∧ ¬ A x) = (1 - r) / r * p := by
  have w0 : ∀ x, 0 ≤ weight p r x := by
    have h1 : p / r ≤ 1 := (div_le_one r0).2 pr
    have h0 : 0 ≤ p / r := by positivity
    rintro (_ | _ | _) <;> simp only [weight]
    · linarith
    · exact mul_nonneg h0 (by linarith)
    · positivity
  let P := outcomes p r w0
  have chance (B : Option Bool → Prop) : Space.P P (fun x => B x.1) =
      (if B none then 1 - p / r else 0) + ((if B (some true) then p / r * r else 0) +
        if B (some false) then p / r * (1 - r) else 0) := by
    rw [chance_eq]
    refine (sum_outcome w0 B).trans ?_
    rw [Fintype.sum_option, Fintype.sum_bool]; rfl
  let A : Outcome p r → Prop := fun x => x.1 = some true
  have pA : Space.P P A = p := by
    rw [chance fun x => x = some true]; simp; field_simp
  -- the forecast after one observation
  have p1 (x y : Outcome p r) : past seen 1 x = past seen 1 y ↔ (x.1 = none ↔ y.1 = none) := by
    rw [past_iff]; simp [seen, not_iff_not]
  have one (x : Outcome p r) : forecast P seen A 1 x = if x.1 = none then 0 else r := by
    obtain ⟨x, hx⟩ := x
    simp only [forecast, p1]
    rw [chance fun y => y = some true ∧ (y = none ↔ x = none), chance fun y => (y = none ↔ x = none)]
    rcases x with _ | b
    · simp
    · have pos : 0 < p / r := by
        refine (div_nonneg p0 r0.le).lt_of_ne fun e => ?_
        cases b <;> simp [weight, ← e] at hx
      have ne : p ≠ 0 := by rintro rfl; simp at pos
      simp
      field_simp
      ring
  have p2 (t : ℕ) (x y : Outcome p r) : past seen (t + 2) x = past seen (t + 2) y ↔ x.1 = y.1 := by
    rw [past_iff]
    constructor
    · intro h
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      simp only [seen, ite_true, one_ne_zero, ite_false] at h0 h1
      rcases x with ⟨_ | _ | _, _⟩ <;> rcases y with ⟨_ | _ | _, _⟩ <;> simp_all
    · intro h i _
      simp only [seen, h]
  have two (t : ℕ) (x : Outcome p r) : forecast P seen A (t + 2) x = if A x then 1 else 0 := by
    have pos : 0 < Space.P P fun y => y.1 = x.1 := by
      rw [chance_eq]
      refine sum_pos' (fun y _ => by split; exacts [w0 _, le_rfl]) ⟨x, mem_univ _, ?_⟩
      rw [ite_eq_left rfl]; exact x.2
    simp only [forecast, p2]
    split_ifs with a
    · rw [div_eq_one_iff_eq pos.ne']
      congr 1
      ext y
      exact and_iff_right_of_imp fun e => e.trans a
    · rw [div_eq_zero_iff]; left
      have none (y : Outcome p r) : ¬ (A y ∧ y.1 = x.1) := fun h => a (h.2.symm.trans h.1)
      simp [Space.P, Space.E, none]
  refine ⟨Outcome p r, inferInstance, P, seen, A, fun x => x.2, pA, fun x => ?_, ?_, fun x => ?_,
    fun n hn => ?_⟩
  · rw [one]; split <;> simp
  · simp only [one]
    rw [chance fun x => (if x = none then 0 else r) = r]
    simp [r0.ne]
    ring
  · rw [two 0]; congr
  · -- high forecasts without `A`: exactly the outcome `M_1 = r` without `A`
    have e (x : Outcome p r) : (High P seen A n r x ∧ ¬ A x) ↔ x.1 = some false := by
      constructor
      · rintro ⟨⟨t, _, ht⟩, a⟩
        have some : x.1 ≠ none := by
          intro h
          rcases t with _ | _ | t
          · -- `p ≥ r` leaves no chance for `M_1 = 0`
            rw [start, pA] at ht
            have := x.2
            rw [h, weight, le_antisymm pr ht, div_self r0.ne'] at this
            simp at this
          · rw [one, ite_eq_left h] at ht; linarith
          · rw [two, ite_eq_right a] at ht; linarith
        rcases h : x.1 with _ | _ | _
        · exact absurd h some
        · rfl
        · exact absurd h a
      · intro h
        exact ⟨⟨1, hn, by simp [one, h]⟩, by simp [A, h]⟩
    simp only [e]
    rw [chance fun x => x = some false]
    simp; field_simp

/-- `prob.martingales.forecast.proof`. In (a) and (b) `X` is any sequence of observations on a finite
probability space in which every point has a positive chance, and `A` any event. In (c), for all
`0 ≤ p ≤ r`, such a space, two observations and an event `A` with the chance `p` are given, for which
`M_1` is `r` with the chance `p / r` and `0` otherwise, `M_2` tells whether `A` happens, and the bound
is attained, for `n = 1` already and for every larger `n`. -/
theorem forecast_fails.{u} {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    (∀ {Ω : Type} [Fintype Ω] {V : Type u} (P : Space.Law Ω), (∀ x, 0 < P.w x) →
      ∀ (X : ℕ → Ω → V) (A : Ω → Prop) (n : ℕ),
        (IsMartingale P X (forecast P X A) n ∧ ∀ x, forecast P X A 0 x = Space.P P A) ∧
        Space.P P (fun x => (∃ t ≤ n, r ≤ forecast P X A t x) ∧ ¬ A x) ≤
          (1 - r) / r * Space.P P A) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ r →
      ∃ (Ω : Type) (_ : Fintype Ω) (P : Space.Law Ω) (X : ℕ → Ω → Prop) (A : Ω → Prop),
        (∀ x, 0 < P.w x) ∧ Space.P P A = p ∧
        (∀ x, forecast P X A 1 x = r ∨ forecast P X A 1 x = 0) ∧
        Space.P P (fun x => forecast P X A 1 x = r) = p / r ∧
        (∀ x, forecast P X A 2 x = if A x then 1 else 0) ∧
        ∀ n, 1 ≤ n → Space.P P (fun x => (∃ t ≤ n, r ≤ forecast P X A t x) ∧ ¬ A x) =
          (1 - r) / r * p :=
  ⟨fun _ pos _ _ n => ⟨⟨martingale pos n, start⟩, rarely pos n r0 r1⟩,
    fun p p0 pr => reached p r p0 pr r0 r1⟩

end Arche.Lessons.Next.N12Fair.Forecast
