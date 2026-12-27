import Arche.Lessons.Next.N12Fair.Forecast
import Arche.Lessons.Next.N12Fair.Shared

/-!
# Two honest forecasts that contradict each other

What a forecaster knows is the value of a function `X` on the space, with values in any set. The cases
that this forecaster can tell apart are the events `X = v`; so any partition of the space can be
taken. Points may have the chance `0`, and on a case with the chance `0` a forecaster may say anything.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.TwoForecasts
open Finset Arche.Lessons.FiniteChance
open Forecast (chance_eq)
open scoped Classical

/-- `f` is the honest forecast of `A` by someone who knows `X`: at each point it is the chance of `A`,
given the value of `X`, if this value has a positive chance. -/
def Honest {Ω : Type} [Fintype Ω] {V : Type*} (P : Space.Law Ω) (X : Ω → V) (A : Ω → Prop)
    (f : Ω → ℝ) : Prop :=
  ∀ x, 0 < Space.P P (fun y => X y = X x) →
    f x = Space.P P (fun y => A y ∧ X y = X x) / Space.P P fun y => X y = X x

variable {Ω : Type} [Fintype Ω] {V : Type*} {P : Space.Law Ω} {X : Ω → V} {A : Ω → Prop}
  {f : Ω → ℝ}

lemma chance_nonneg (B : Ω → Prop) : 0 ≤ Space.P P B := by
  rw [chance_eq]
  exact sum_nonneg fun x _ => by split; exacts [P.pos x, le_rfl]

/-- The event `K` consists of whole cases of what is known, up to cases with the chance `0`. If in each
of them `B` has at most the share `c`, then so it has in `K`: add over the cases. -/
lemma add_cases {K B : Ω → Prop} {c : ℝ}
    (whole : ∀ x y, 0 < Space.P P (fun z => X z = X x) → X x = X y → K x → K y)
    (small : ∀ x, 0 < Space.P P (fun z => X z = X x) → K x →
      Space.P P (fun y => B y ∧ X y = X x) ≤ c * Space.P P fun y => X y = X x) :
    Space.P P (fun x => B x ∧ K x) ≤ c * Space.P P K := by
  rw [chance_eq, chance_eq, mul_sum,
    ← sum_fiberwise_of_maps_to (s := univ) (t := univ.image X) (g := X) (by simp),
    ← sum_fiberwise_of_maps_to (s := univ) (t := univ.image X) (g := X) (by simp)]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hv
  rcases (chance_nonneg (P := P) fun z => X z = X x).eq_or_lt with null | pos
  · -- a case with the chance `0`
    have w0 (y : Ω) (hy : X y = X x) : P.w y = 0 := by
      rw [chance_eq, eq_comm, sum_eq_zero_iff_of_nonneg fun z _ => by
        split; exacts [P.pos z, le_rfl]] at null
      simpa [hy] using null y (mem_univ y)
    refine le_of_eq (sum_congr rfl fun y hy => ?_)
    simp [w0 y (mem_filter.1 hy).2]
  · by_cases k : K x
    · have all (y : Ω) (hy : X y = X x) : K y := whole x y pos hy.symm k
      have := small x pos k
      rw [chance_eq, chance_eq, mul_sum] at this
      rw [sum_filter, sum_filter]
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;>
        refine sum_congr rfl fun y _ => ?_ <;>
        by_cases hy : X y = X x <;> simp [hy, all y]
    · have none (y : Ω) (hy : X y = X x) : ¬ K y := fun ky =>
        k (whole y x (by simpa only [hy] using pos) hy ky)
      refine le_of_eq (sum_congr rfl fun y hy => ?_)
      simp [none y (mem_filter.1 hy).2]

/-- An honest forecast has the same value on a whole case. -/
lemma Honest.same (h : Honest P X A f) {x y : Ω} (pos : 0 < Space.P P fun z => X z = X x)
    (e : X x = X y) : f x = f y := by
  rw [h x pos, h y (by simpa only [e] using pos)]
  simp only [e]

/-- An event and its opposite inside another event. -/
lemma parts (B K : Ω → Prop) :
    Space.P P (fun x => ¬ B x ∧ K x) = Space.P P K - Space.P P fun x => B x ∧ K x := by
  rw [chance_eq, chance_eq, chance_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases b : B x <;> by_cases k : K x <;> simp [b, k]

/-- Step 1. `F` happens and `A` fails with a chance of at most `P(F) / 10`. -/
lemma high_wrong (h : Honest P X A f) :
    Space.P P (fun x => ¬ A x ∧ 9 / 10 ≤ f x) ≤ 1 / 10 * Space.P P fun x => 9 / 10 ≤ f x := by
  refine add_cases (X := X) (fun x y pos e k => by rwa [← h.same pos e]) fun x pos k => ?_
  rw [h x pos, le_div_iff₀ pos] at k
  rw [parts]
  linarith

/-- Step 1. `G` and `A` happen together with a chance of at most `P(G) / 10`. -/
lemma low_wrong (h : Honest P X A f) :
    Space.P P (fun x => A x ∧ f x ≤ 1 / 10) ≤ 1 / 10 * Space.P P fun x => f x ≤ 1 / 10 := by
  refine add_cases (X := X) (fun x y pos e k => by rwa [← h.same pos e]) fun x pos k => ?_
  rwa [h x pos, div_le_iff₀ pos] at k

/-- Step 2, part (a). -/
lemma rare {W : Type*} {Y : Ω → W} {g : Ω → ℝ} (hf : Honest P X A f) (hg : Honest P Y A g) :
    Space.P P (fun x => 9 / 10 ≤ f x ∧ g x ≤ 1 / 10) ≤ 1 / 9 := by
  let F : Ω → Prop := fun x => 9 / 10 ≤ f x
  let G : Ω → Prop := fun x => g x ≤ 1 / 10
  have s1 : Space.P P (fun x => ¬ A x ∧ F x) ≤ 1 / 10 * Space.P P F := high_wrong hf
  have s2 : Space.P P (fun x => A x ∧ G x) ≤ 1 / 10 * Space.P P G := low_wrong hg
  -- if both happen, then `A` fails and `F` has happened, or `A` and `G` have happened
  have cover : Space.P P (fun x => F x ∧ G x) ≤
      Space.P P (fun x => ¬ A x ∧ F x) + Space.P P fun x => A x ∧ G x := by
    rw [chance_eq, chance_eq, chance_eq, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := P.pos x
    by_cases a : A x <;> by_cases b : F x <;> by_cases c : G x <;> simp [a, b, c, this]
  have both : Space.P P F + Space.P P G =
      Space.P P (fun x => F x ∨ G x) + Space.P P fun x => F x ∧ G x := by
    rw [chance_eq, chance_eq, chance_eq, chance_eq, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases b : F x <;> by_cases c : G x <;> simp [b, c]
  have one : Space.P P (fun x => F x ∨ G x) ≤ 1 :=
    (Space.eventMono P (B := fun _ => True) fun _ _ => trivial).trans_eq
      (by simp [Space.P, Space.const])
  change Space.P P (fun x => F x ∧ G x) ≤ 1 / 9
  linarith

/-! ## Step 3: an example -/

/-- A chance for `18` equally likely points is a number of points, divided by `18`. -/
lemma count (B : Fin 18 → Prop) [DecidablePred B] :
    Space.P (Space.uniform (Fin 18)) B = #{x | B x} / 18 := by
  rw [Shared.share, Fintype.card_fin]
  norm_num

/-- Step 3, part (b). The points `1, …, 18` of the prose are `0, …, 17` here. -/
lemma example_forecasts (x : Fin 18) :
    (Space.P (Space.uniform (Fin 18)) (fun y => y.val < 9 ∧ (y.val < 10 ↔ x.val < 10)) /
      Space.P (Space.uniform (Fin 18)) (fun y => (y.val < 10 ↔ x.val < 10)) =
        if x.val < 10 then 9 / 10 else 0) ∧
    (Space.P (Space.uniform (Fin 18)) (fun y => y.val < 9 ∧ (8 ≤ y.val ↔ 8 ≤ x.val)) /
      Space.P (Space.uniform (Fin 18)) (fun y => (8 ≤ y.val ↔ 8 ≤ x.val)) =
        if 8 ≤ x.val then 1 / 10 else 1) := by
  rw [count, count, count, count]
  constructor
  · by_cases h : x.val < 10
    · have a : #{y : Fin 18 | y.val < 9 ∧ (y.val < 10 ↔ x.val < 10)} = 9 := by
        simp only [h, iff_true]; decide
      have b : #{y : Fin 18 | (y.val < 10 ↔ x.val < 10)} = 10 := by
        simp only [h, iff_true]; decide
      rw [a, b, ite_eq_left h]; norm_num
    · have a : #{y : Fin 18 | y.val < 9 ∧ (y.val < 10 ↔ x.val < 10)} = 0 := by
        simp only [h, iff_false]; decide
      rw [a, ite_eq_right h]; simp
  · by_cases h : 8 ≤ x.val
    · have a : #{y : Fin 18 | y.val < 9 ∧ (8 ≤ y.val ↔ 8 ≤ x.val)} = 1 := by
        simp only [h, iff_true]; decide
      have b : #{y : Fin 18 | (8 ≤ y.val ↔ 8 ≤ x.val)} = 10 := by
        simp only [h, iff_true]; decide
      rw [a, b, ite_eq_left h]; norm_num
    · have a : #{y : Fin 18 | y.val < 9 ∧ (8 ≤ y.val ↔ 8 ≤ x.val)} = 8 := by
        simp only [h, iff_false]; decide
      have b : #{y : Fin 18 | (8 ≤ y.val ↔ 8 ≤ x.val)} = 8 := by
        simp only [h, iff_false]; decide
      rw [a, b, ite_eq_right h]; norm_num

/-- `x.prob.martingales.two-forecasts.solution`.
(a) On any finite probability space, let `f` and `g` be the honest forecasts of `A` by two forecasters
who know `X` and `Y`. Then `f ≥ 9/10` and `g ≤ 1/10` happen together with a chance of at most `1/9`.
(b) For `18` equally likely points, the event `A` of the first `9` points, a first forecaster who learns
whether the point is one of the first `10`, and a second who learns whether it is one of the last `10`,
this chance is `1/9`. -/
theorem two_forecasts.{u, v} :
    (∀ {Ω : Type} [Fintype Ω] {V : Type u} {W : Type v} (P : Space.Law Ω) (X : Ω → V) (Y : Ω → W)
      (A : Ω → Prop) (f g : Ω → ℝ), Honest P X A f → Honest P Y A g →
        Space.P P (fun x => 9 / 10 ≤ f x ∧ g x ≤ 1 / 10) ≤ 1 / 9) ∧
    ∃ f g : Fin 18 → ℝ,
      Honest (Space.uniform (Fin 18)) (fun x => x.val < 10) (fun x => x.val < 9) f ∧
      Honest (Space.uniform (Fin 18)) (fun x => 8 ≤ x.val) (fun x => x.val < 9) g ∧
      (∀ x, x.val < 10 → f x = 9 / 10) ∧ (∀ x, 8 ≤ x.val → g x = 1 / 10) ∧
      Space.P (Space.uniform (Fin 18)) (fun x => 9 / 10 ≤ f x ∧ g x ≤ 1 / 10) = 1 / 9 := by
  refine ⟨fun P X Y A f g hf hg => rare hf hg,
    fun x => if x.val < 10 then 9 / 10 else 0, fun x => if 8 ≤ x.val then 1 / 10 else 1,
    fun x _ => ?_, fun x _ => ?_, fun x h => ite_eq_left h, fun x h => ite_eq_left h, ?_⟩
  · simp only [eq_iff_iff]; exact (example_forecasts x).1.symm
  · simp only [eq_iff_iff]; exact (example_forecasts x).2.symm
  · have e (x : Fin 18) : (9 / 10 ≤ (if x.val < 10 then 9 / 10 else 0 : ℝ) ∧
        (if 8 ≤ x.val then 1 / 10 else 1 : ℝ) ≤ 1 / 10) ↔ x.val < 10 ∧ 8 ≤ x.val := by
      refine and_congr ?_ ?_ <;> split_ifs with h <;> simp [h]; norm_num
    simp only [e]
    rw [count, show #{x : Fin 18 | x.val < 10 ∧ 8 ≤ x.val} = 2 by decide]
    norm_num

end Arche.Lessons.Next.N12Fair.TwoForecasts
