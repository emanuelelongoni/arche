import Mathlib
import Arche.Lessons.LimitTheorems.PoissonCoupling
import Arche.Lessons.RandomGraphs.GiantEquation

/-! Auxiliary for `Giant`, Step 4: the family in which the numbers of children are independent with the
Poisson distribution with the parameter `c > 1`.

The family is explored member by member. `survive c k a` is the probability that `a` members whose
children are not yet counted, with all their descendants, are at least `k` persons, that is, that
somebody is waiting before each of the first `k` steps. So `ρ_k = survive c k 1`.

The certified theorem `FiniteChance.GaltonWatson` is only for finitely many possible numbers of
children. For the Poisson distribution the recursion `q_{t+1} = f(q_t)` with `f(s) = exp (c (s - 1))`
and the convergence to the least fixed point are proved here in the same way. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace Arche.Lessons.RandomGraphs.GiantFamilies
open Arche.Lessons.LimitTheorems.PoissonCoupling Arche.Lessons.RandomGraphs.GiantEquation

/-- The probability that `a` waiting members and their descendants are at least `k` persons. -/
def survive (c : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | k + 1, a + 1 => ∑' j, q c j * survive c k (a + j)

/-- The probability that they are fewer than `k` persons. -/
def die (c : ℝ) (k a : ℕ) : ℝ := 1 - survive c k a

variable {c : ℝ} (hc : 0 ≤ c)
include hc

lemma summable_q {x : ℕ → ℝ} (h : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) : Summable fun j => q c j * x j :=
  summ hc h

lemma tsum_mem {x : ℕ → ℝ} (h : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    ∑' j, q c j * x j ∈ Set.Icc (0 : ℝ) 1 := bounded hc h

lemma tsum_mono {x y : ℕ → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (h : ∀ j, x j ≤ y j) :
    ∑' j, q c j * x j ≤ ∑' j, q c j * y j :=
  (summable_q hc hx).tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (h j) (nn hc j))
    (summable_q hc hy)

lemma survive_mem (k : ℕ) : ∀ a, survive c k a ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => intro a; simp [survive]
  | succ k ih =>
    intro a
    cases a with
    | zero => simp [survive]
    | succ a => exact tsum_mem hc fun j => ih (a + j)

lemma die_mem (k a : ℕ) : die c k a ∈ Set.Icc (0 : ℝ) 1 := by
  have := survive_mem hc k a
  exact ⟨by unfold die; linarith [this.2], by unfold die; linarith [this.1]⟩

omit hc in
lemma die_zero (a : ℕ) : die c 0 a = 0 := by simp [die, survive]

omit hc in
lemma die_none (k : ℕ) : die c (k + 1) 0 = 1 := by simp [die, survive]

lemma die_succ (k a : ℕ) : die c (k + 1) (a + 1) = ∑' j, q c j * die c k (a + j) := by
  have s := summable_q hc fun j => survive_mem hc k (a + j)
  simp only [die, survive, mul_sub, mul_one]
  rw [(normQ c).summable.tsum_sub s, (normQ c).tsum_eq]

lemma die_mono_step (k : ℕ) : ∀ a, die c k a ≤ die c (k + 1) a := by
  induction k with
  | zero => intro a; rw [die_zero]; exact (die_mem hc 1 a).1
  | succ k ih =>
    intro a
    cases a with
    | zero => rw [die_none, die_none]
    | succ a =>
      rw [die_succ hc, die_succ hc]
      exact tsum_mono hc (fun j => die_mem hc _ _) (fun j => die_mem hc _ _) fun j => ih _

lemma die_mono (a : ℕ) : Monotone fun k => die c k a :=
  monotone_nat_of_le_succ fun k => die_mono_step hc k a

/-- The families of different members are independent. -/
lemma die_mul (k l b : ℕ) : ∀ a, die c k a * die c l b ≤ die c (k + l) (a + b) := by
  induction k with
  | zero => intro a; rw [die_zero, zero_mul]; exact (die_mem hc _ _).1
  | succ k ih =>
    intro a
    cases a with
    | zero =>
      rw [die_none, one_mul, zero_add]
      exact die_mono hc b (by omega)
    | succ a =>
      rw [die_succ hc, show k + 1 + l = k + l + 1 by ring, show a + 1 + b = a + b + 1 by ring,
        die_succ hc, ← tsum_mul_right]
      simp_rw [mul_assoc]
      refine tsum_mono hc (fun j => ⟨mul_nonneg (die_mem hc _ _).1 (die_mem hc _ _).1,
        (mul_le_of_le_one_left (die_mem hc _ _).1 (die_mem hc _ _).2).trans (die_mem hc _ _).2⟩)
        (fun j => die_mem hc _ _) fun j => ?_
      rw [show a + b + j = a + j + b by ring]
      exact ih _

lemma die_pow (k j : ℕ) : die c (k + 1) 1 ^ j ≤ die c ((k + 1) * j + 1) j := by
  induction j with
  | zero => rw [pow_zero, mul_zero, die_none]
  | succ j ih =>
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_left ih (die_mem hc _ _).1).trans ?_
    rw [show (k + 1) * (j + 1) + 1 = k + 1 + ((k + 1) * j + 1) by ring, show j + 1 = 1 + j by ring]
    exact die_mul hc _ _ _ _

omit hc in
/-- The generating function `f(s) = ∑ P(j children) s ^ j = exp (c (s - 1))`. -/
lemma generating (s : ℝ) : HasSum (fun j => q c j * s ^ j) (Real.exp (c * (s - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (c * s)).mul_left (Real.exp (-c))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · funext j; unfold q; rw [mul_pow]; ring
  · congr 1; ring

/-- The probability that the family of one member is finite. -/
lemma exists_limit : ∃ x, Tendsto (fun k => die c k 1) atTop (𝓝 x) ∧ (∀ k, die c k 1 ≤ x) ∧
    x ∈ Set.Icc (0 : ℝ) 1 := by
  have bd : BddAbove (Set.range fun k => die c k 1) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (die_mem hc k 1).2⟩
  have l := tendsto_atTop_ciSup (die_mono hc 1) bd
  exact ⟨_, l, fun k => le_ciSup bd k, ge_of_tendsto' l fun k => (die_mem hc k 1).1,
    le_of_tendsto' l fun k => (die_mem hc k 1).2⟩

/-- It is finite if the families of all children are finite: `f(x) ≤ x`. -/
lemma fixed_le {x : ℝ} (l : Tendsto (fun k => die c k 1) atTop (𝓝 x)) (hx : ∀ k, die c k 1 ≤ x) :
    Real.exp (c * (x - 1)) ≤ x := by
  have one : ∀ k, Real.exp (c * (die c (k + 1) 1 - 1)) ≤ x := by
    intro k
    refine le_of_tendsto' (generating _).tendsto_sum_nat fun J => ?_
    refine le_trans ?_ (hx ((k + 1) * J + 1 + 1))
    have d := die_succ hc ((k + 1) * J + 1) 0
    simp only [zero_add] at d
    rw [d]
    refine le_trans (sum_le_sum fun j hj => ?_)
      ((summable_q hc fun j => die_mem hc ((k + 1) * J + 1) j).sum_le_tsum (range J)
        fun j _ => mul_nonneg (nn hc j) (die_mem hc _ _).1)
    refine mul_le_mul_of_nonneg_left ((die_pow hc k j).trans (die_mono hc j ?_)) (nn hc j)
    have := Nat.mul_le_mul_left (k + 1) (mem_range.mp hj).le
    omega
  have cont : Continuous fun s : ℝ => Real.exp (c * (s - 1)) := by fun_prop
  exact le_of_tendsto' ((cont.tendsto x).comp (l.comp (tendsto_add_atTop_nat 1))) one

/-- `q_t`, the probability that nobody is in generation `t`: `q_0 = 0` and `q_{t+1} = f(q_t)`. -/
def extinct (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => Real.exp (c * (extinct c t - 1))

/-- Part (a) of the Galton-Watson theorem for the Poisson distribution: the `q_t` increase to the least
`s ≥ 0` with `s = exp (c (s - 1))`. -/
lemma extinct_limit : Monotone (extinct c) ∧ ∃ r, Tendsto (extinct c) atTop (𝓝 r) ∧
    IsLeast {s : ℝ | 0 ≤ s ∧ s = Real.exp (c * (s - 1))} r := by
  have f_mono : ∀ {s t : ℝ}, s ≤ t → Real.exp (c * (s - 1)) ≤ Real.exp (c * (t - 1)) := fun h =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hc)
  have pos : ∀ t, 0 ≤ extinct c t := fun t => by
    cases t with
    | zero => exact le_rfl
    | succ t => exact (Real.exp_pos _).le
  have mono : Monotone (extinct c) := monotone_nat_of_le_succ fun t => by
    induction t with
    | zero => exact pos 1
    | succ t ih => exact f_mono ih
  have below : ∀ s, 0 ≤ s → s = Real.exp (c * (s - 1)) → ∀ t, extinct c t ≤ s := by
    intro s h0 e t
    induction t with
    | zero => exact h0
    | succ t ih => rw [e]; exact f_mono ih
  have l := tendsto_atTop_ciSup mono ⟨1, by
    rintro _ ⟨t, rfl⟩; exact below 1 zero_le_one (by simp) t⟩
  refine ⟨mono, _, l, ⟨ge_of_tendsto' l pos, ?_⟩, fun s hs => le_of_tendsto' l (below s hs.1 hs.2)⟩
  have cont : Continuous fun s : ℝ => Real.exp (c * (s - 1)) := by fun_prop
  exact tendsto_nhds_unique (l.comp (tendsto_add_atTop_nat 1)) ((cont.tendsto _).comp l)

omit hc in
/-- The least fixed point is `1 - β`. -/
lemma least_eq {β r : ℝ} (hc : 1 < c) (hβ : 0 < β ∧ β < 1 ∧ 1 - β = Real.exp (-(c * β)))
    (h : IsLeast {s : ℝ | 0 ≤ s ∧ s = Real.exp (c * (s - 1))} r) : r = 1 - β := by
  have e : g c β = 0 := by unfold g; linarith [hβ.2.2]
  refine le_antisymm (h.2 ⟨by linarith [hβ.2.1], ?_⟩) ?_
  · rw [hβ.2.2]; congr 1; rw [← hβ.2.2]; ring
  · have : g c (1 - r) = 0 := by
      have := h.1.2
      unfold g
      rw [show -(c * (1 - r)) = c * (r - 1) by ring]; linarith
    linarith [le_zero (by linarith) hβ.1 e this.ge]

omit hc in
/-- For `k → ∞` the numbers `ρ_k` fall to a number that is at most `β`: a family that dies out has
finitely many members. -/
lemma survive_le {β : ℝ} (hc : 1 < c) (hβ : 0 < β ∧ β < 1 ∧ 1 - β = Real.exp (-(c * β)))
    {η : ℝ} (hη : 0 < η) : ∃ k, 1 ≤ k ∧ survive c k 1 < β + η := by
  have c0 : 0 ≤ c := by linarith
  obtain ⟨x, l, hx, x0, _⟩ := exists_limit c0
  have fx := fixed_le c0 l hx
  obtain ⟨-, r, lr, hr⟩ := extinct_limit c0
  have le : ∀ t, extinct c t ≤ x := by
    intro t
    induction t with
    | zero => exact x0
    | succ t ih =>
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) c0)).trans fx
  have rx : 1 - β ≤ x := least_eq hc hβ hr ▸ le_of_tendsto' lr le
  obtain ⟨k, hk, h1⟩ := ((l.eventually_const_lt (show x - η < x by linarith)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨k, h1, ?_⟩
  unfold die at hk
  linarith

end Arche.Lessons.RandomGraphs.GiantFamilies
