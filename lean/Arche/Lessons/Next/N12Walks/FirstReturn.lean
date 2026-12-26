import Arche.Lessons.Next.N12Walks.AtHome
import Arche.Lessons.Next.N12Walks.Avoid

/-!
# The first return

The first return at the time `2n` is the difference of two chances of staying away. The mean time
is the sum of the chances of waiting longer.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.FirstReturn
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal
open Arche.Lessons.Next.N12Averages.Lead (FairTosses)
open Shared AtHome Avoid

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Bool}

/-! ## Step 1 -/

/-- Not back within `2n - 2` steps means: back for the first time at `2n`, or not back within
`2n` steps. At odd times the walk is not at `0`. -/
lemma away_split (n : ℕ) (x : ℕ → Bool) :
    x ∈ away n ↔ x ∈ first (2 * (n + 1)) ∨ x ∈ away (n + 1) := by
  constructor
  · intro u
    have odd : pos x (2 * n + 1) ≠ 0 := fun k => by
      have := even_of_home k; rw [Nat.even_iff] at this; omega
    have all (t) (h1 : 1 ≤ t) (h2 : t < 2 * (n + 1)) : pos x t ≠ 0 := by
      rcases (show t ≤ 2 * n ∨ t = 2 * n + 1 by omega) with h | rfl
      exacts [u t h1 h, odd]
    by_cases k : pos x (2 * (n + 1)) = 0
    · exact Or.inl ⟨k, all⟩
    · refine Or.inr fun t h1 h2 => ?_
      rcases h2.lt_or_eq with h | rfl
      exacts [all t h1 h, k]
  · rintro (u | u) t h1 h2
    exacts [u.2 t h1 (by omega), u t h1 (by omega)]

/-- Part (a): `f_{2n+2} = a_n - a_{n+1}`. -/
lemma first_diff (h : FairTosses μ X) (n : ℕ) :
    μ.real (ev X (first (2 * (n + 1)))) = a n - a (n + 1) := by
  have k := two_cases h (first_upto _) (away_upto (n + 1)) (away_split n)
    fun x u v => v _ (by omega) le_rfl u.1
  rw [away_chance h, away_chance h] at k
  linarith

/-- `a_{n-1} = 2n / (2n-1) a_n` gives the second formula. -/
lemma diff_eq (n : ℕ) : a n - a (n + 1) = a (n + 1) / (2 * (n + 1 : ℕ) - 1) := by
  have p : (2 * ((n : ℝ) + 1) - 1) ≠ 0 := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  rw [a_succ]
  push_cast
  field_simp
  ring

/-! ## Step 2 -/

/-- The walk is at `0` at one of the times `1, …, 2n`. -/
def back (n : ℕ) : Set (ℕ → Bool) := {x | ∃ t, 1 ≤ t ∧ t ≤ 2 * n ∧ pos x t = 0}

/-- Part (b): the chance of a return within `2n` steps. -/
lemma back_chance (h : FairTosses μ X) (n : ℕ) : μ.real (ev X (back n)) = 1 - a n := by
  have e : ev X (back n) = (ev X (away n))ᶜ := by
    ext ω; simp [ev, back, away]
  rw [e, probReal_compl_eq_one_sub (ev_meas h (away_upto n)), away_chance h]

lemma back_lim (h : FairTosses μ X) :
    Tendsto (fun n => μ.real (ev X (back n))) atTop (𝓝 1) := by
  simp_rw [back_chance h]
  simpa using a_lim.const_sub 1

/-- `f_2 + f_4 + ⋯ = 1`. -/
lemma first_sum (h : FairTosses μ X) :
    HasSum (fun n => μ.real (ev X (first (2 * (n + 1))))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => measureReal_nonneg]
  simp_rw [first_diff h, sum_range_sub', a_zero]
  simpa using a_lim.const_sub 1

/-- The walk comes back almost surely. -/
lemma certain (h : FairTosses μ X) : ∀ᵐ ω ∂μ, ∃ t, 1 ≤ t ∧ pos (fun i => X i ω) t = 0 := by
  have z : μ.real {ω | ¬ ∃ t, 1 ≤ t ∧ pos (fun i => X i ω) t = 0} ≤ 0 := by
    refine ge_of_tendsto' a_lim fun n => ?_
    rw [← away_chance h n]
    exact measureReal_mono fun ω u t h1 _ k => u ⟨t, h1, k⟩
  exact (measureReal_eq_zero_iff).1 (le_antisymm z measureReal_nonneg)

/-! ## Step 3 -/

/-- The walk is stopped at its first return, but after `2N` steps at the latest. -/
def stop (N : ℕ) (x : ℕ → Bool) : ℕ := sInf {t | (1 ≤ t ∧ pos x t = 0) ∨ t = 2 * N}

/-- The time of the first return, and `∞` if there is none. -/
def back_time (x : ℕ → Bool) : ℝ≥0∞ := ⨅ t : {t : ℕ // 1 ≤ t ∧ pos x t = 0}, ((t : ℕ) : ℝ≥0∞)

lemma stop_le (N : ℕ) (x : ℕ → Bool) : stop N x ≤ 2 * N := Nat.sInf_le (Or.inr rfl)

lemma stop_le_back (N : ℕ) (x : ℕ → Bool) : (stop N x : ℝ≥0∞) ≤ back_time x :=
  le_iInf fun t => by exact_mod_cast Nat.sInf_le (Or.inl t.2)

/-- For `t < 2N` the walk is stopped after the time `t` if it has not come back until then. -/
lemma lt_stop {N t : ℕ} (ht : t < 2 * N) (x : ℕ → Bool) :
    t < stop N x ↔ ∀ s, 1 ≤ s → s ≤ t → pos x s ≠ 0 := by
  constructor
  · intro u s h1 h2 k
    have : stop N x ≤ s := Nat.sInf_le (Or.inl ⟨h1, k⟩)
    omega
  · intro u
    have ne : {t | (1 ≤ t ∧ pos x t = 0) ∨ t = 2 * N}.Nonempty := ⟨2 * N, Or.inr rfl⟩
    rcases Nat.sInf_mem ne with k | k
    · by_contra c
      exact u _ k.1 (not_lt.1 c) k.2
    · rw [stop, k]; exact ht

/-- `T > 2k` and `T > 2k + 1` are the same event: not back within `2k` steps. -/
lemma lt_stop_iff {N t : ℕ} (ht : t < 2 * N) (x : ℕ → Bool) :
    t < stop N x ↔ x ∈ away (t / 2) := by
  rw [lt_stop ht]
  constructor
  · exact fun u s h1 h2 => u s h1 (by omega)
  · intro u s h1 h2 k
    have := even_of_home k
    rw [Nat.even_iff] at this
    exact u s h1 (by omega) k

lemma pairs (N : ℕ) : ∑ t ∈ range (2 * N), a (t / 2) = 2 * ∑ k ∈ range N, a k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, show (2 * N + 1) / 2 = N by omega, show 2 * N / 2 = N by omega]
    ring

omit [MeasurableSpace Ω] in
/-- `T` is the sum over `t < 2N` of the numbers `1` for `T > t` and `0` otherwise. -/
lemma stop_sum (N : ℕ) (X : ℕ → Ω → Bool) (ω : Ω) : (stop N (fun i => X i ω) : ℝ) =
    ∑ t ∈ range (2 * N), (ev X (away (t / 2))).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  have e : ∀ t ∈ range (2 * N), (ev X (away (t / 2))).indicator (fun _ => (1 : ℝ)) ω =
      if t < stop N (fun i => X i ω) then 1 else 0 := fun t ht => by
    rw [Set.indicator_apply]
    exact ite_congr (propext (lt_stop_iff (mem_range.1 ht) _).symm) (fun _ => rfl) fun _ => rfl
  rw [sum_congr rfl e, sum_boole]
  congr 1
  have := stop_le N fun i => X i ω
  rw [show {t ∈ range (2 * N) | t < stop N fun i => X i ω} = range (stop N fun i => X i ω) by
    ext t; simp only [mem_filter, mem_range]; omega, card_range]

lemma stop_int (h : FairTosses μ X) (N : ℕ) :
    Integrable (fun ω => (stop N (fun i => X i ω) : ℝ)) μ := by
  simp_rw [stop_sum]
  exact integrable_finsetSum _ fun t _ =>
    (integrable_const 1).indicator (ev_meas h (away_upto _))

/-- The mean of the stopped time is the sum of the chances `P(T > t)`. -/
lemma stop_mean (h : FairTosses μ X) (N : ℕ) :
    ∫ ω, (stop N (fun i => X i ω) : ℝ) ∂μ = 2 * ∑ k ∈ range N, a k := by
  simp_rw [stop_sum]
  rw [integral_finsetSum _ fun t _ => (integrable_const 1).indicator (ev_meas h (away_upto _)),
    ← pairs]
  refine sum_congr rfl fun t _ => ?_
  rw [integral_indicator_const _ (ev_meas h (away_upto _)), away_chance h, smul_eq_mul, mul_one]

/-- `N a_N² ≥ a_1² = 1/4`, so `4 N a_N ≥ 2 √N`. -/
lemma large (N : ℕ) (hN : 1 ≤ N) : 2 * √(N : ℝ) ≤ 4 * N * a N := by
  have k := up.monotone hN
  have one : a 1 = 1 / 2 := by have := a_succ 0; norm_num at this; linarith
  simp only [one, Nat.cast_one] at k
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have := a_pos N
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt n0]
  nlinarith

/-- The mean time until the first return is infinite. -/
lemma mean_infinite (h : FairTosses μ X) : ∫⁻ ω, back_time (fun i => X i ω) ∂μ = ∞ := by
  have low (N : ℕ) (hN : 1 ≤ N) :
      ENNReal.ofReal (2 * √(N : ℝ)) ≤ ∫⁻ ω, back_time (fun i => X i ω) ∂μ := by
    calc ENNReal.ofReal (2 * √(N : ℝ))
        ≤ ENNReal.ofReal (∫ ω, (stop N (fun i => X i ω) : ℝ) ∂μ) := by
          rw [stop_mean h, a_sum]
          exact ENNReal.ofReal_le_ofReal ((large N hN).trans_eq (by ring))
      _ = ∫⁻ ω, (stop N (fun i => X i ω) : ℝ≥0∞) ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal (stop_int h N)
            (ae_of_all _ fun _ => Nat.cast_nonneg _)]
          simp
      _ ≤ _ := lintegral_mono fun ω => stop_le_back N _
  have lim : Tendsto (fun N : ℕ => ENNReal.ofReal (2 * √(N : ℝ))) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
  exact top_le_iff.1 (le_of_tendsto lim (eventually_atTop.2 ⟨1, low⟩))

/-- `prob.walks.first-return.proof`. Here `ev X (first (2n))` is the event that the walk is at `0`
after `2n` steps for the first time since the start. -/
theorem first_return (h : FairTosses μ X) :
    (∀ n : ℕ, 1 ≤ n → μ.real (ev X (first (2 * n))) = a (n - 1) - a n ∧
      a (n - 1) - a n = a n / (2 * n - 1)) ∧
    ((∀ n : ℕ, μ.real {ω | ∃ t, 1 ≤ t ∧ t ≤ 2 * n ∧ pos (fun i => X i ω) t = 0} = 1 - a n) ∧
      Tendsto (fun n : ℕ => μ.real {ω | ∃ t, 1 ≤ t ∧ t ≤ 2 * n ∧ pos (fun i => X i ω) t = 0})
        atTop (𝓝 1) ∧
      HasSum (fun n => μ.real (ev X (first (2 * (n + 1))))) 1 ∧
      ∀ᵐ ω ∂μ, ∃ t, 1 ≤ t ∧ pos (fun i => X i ω) t = 0) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∫ ω, (stop N (fun i => X i ω) : ℝ) ∂μ = 2 * ∑ k ∈ range N, a k ∧
      2 * ∑ k ∈ range N, a k = 4 * N * a N ∧ 2 * √(N : ℝ) ≤ 4 * N * a N) ∧
    ∫⁻ ω, back_time (fun i => X i ω) ∂μ = ∞ := by
  refine ⟨fun n hn => ?_, ⟨back_chance h, back_lim h, first_sum h, certain h⟩,
    fun N hN => ⟨stop_mean h N, by rw [a_sum]; ring, large N hN⟩, mean_infinite h⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact ⟨first_diff h n, diff_eq n⟩

end Arche.Lessons.Next.N12Walks.FirstReturn
