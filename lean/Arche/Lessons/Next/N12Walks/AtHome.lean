import Arche.Lessons.Next.N12Walks.Shared
import Mathlib.Analysis.Real.Pi.Wallis

/-!
# The chance to be level

The numbers `n a_n²` increase and the numbers `(n + 1/2) a_n²` decrease, by the quotient of
neighbouring values. The product of Wallis gives their common limit.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.AtHome
open MeasureTheory Finset Filter Topology Real
open Arche.Lessons.Next.N12Averages.Lead (FairTosses heads tails)
open Shared

/-! ## Step 1 -/

@[simp] lemma a_zero : a 0 = 1 := by simp [a]

/-- Part (a): the quotient of neighbouring values. -/
lemma a_succ (n : ℕ) : a (n + 1) = (2 * n + 1) / (2 * n + 2) * a n := by
  have k : ((n : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℕ) =
      2 * (2 * n + 1) * ((2 * n).choose n : ℕ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have e : (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) =
      2 * (2 * n + 1) * ((2 * n).choose n : ℕ) / (n + 1) := by
    rw [← k]; field_simp
  rw [a, a, e, pow_succ]
  field_simp
  ring

lemma a_pos (n : ℕ) : 0 < a n := by
  have : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  unfold a; positivity

/-! ## Step 2 -/

/-- `n a_n²` grows. For `n ≥ 1` the quotient is `(2n+1)² / (4n(n+1)) > 1`. -/
lemma grows (n : ℕ) : n * a n ^ 2 < (n + 1 : ℕ) * a (n + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := a_pos 1
    simp only [CharP.cast_eq_zero, zero_mul]
    positivity
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := a_pos n
  have q : ((n + 1 : ℕ) * a (n + 1) ^ 2) / (n * a n ^ 2) = (2 * n + 1) ^ 2 / (4 * n * (n + 1)) := by
    rw [a_succ]; push_cast; field_simp; ring
  rw [← one_lt_div (by positivity), q, one_lt_div (by positivity)]
  nlinarith

/-- `(n + 1/2) a_n²` shrinks. The quotient is `(2n+3)(2n+1) / (2n+2)² < 1`. -/
lemma shrinks (n : ℕ) :
    (((n + 1 : ℕ) : ℝ) + 1 / 2) * a (n + 1) ^ 2 < ((n : ℝ) + 1 / 2) * a n ^ 2 := by
  have := a_pos n
  have q : ((((n + 1 : ℕ) : ℝ) + 1 / 2) * a (n + 1) ^ 2) / (((n : ℝ) + 1 / 2) * a n ^ 2) =
      (2 * n + 3) * (2 * n + 1) / (2 * n + 2) ^ 2 := by
    rw [a_succ]; push_cast; field_simp; ring
  rw [← div_lt_one (by positivity), q, div_lt_one (by positivity)]
  nlinarith

lemma up : StrictMono fun n : ℕ => n * a n ^ 2 := strictMono_nat_of_lt_succ grows

lemma down : StrictAnti fun n : ℕ => ((n : ℝ) + 1 / 2) * a n ^ 2 :=
  strictAnti_nat_of_succ_lt shrinks

/-! ## Step 3 -/

/-- `a_n` is the product of the odd numbers divided by the product of the even ones. -/
lemma a_prod (n : ℕ) : a n = ∏ k ∈ range n, (2 * (k : ℝ) + 1) / (2 * k + 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ← ih, a_succ, mul_comm]

/-- The partial products of Wallis. -/
def wallis (n : ℕ) : ℝ :=
  ∏ k ∈ range n, (2 * (k : ℝ) + 2) ^ 2 / ((2 * k + 1) * (2 * k + 3))

/-- The partial product of Wallis is `1 / ((2n+1) a_n²)`. -/
lemma wallis_eq (n : ℕ) : wallis n = 1 / ((2 * n + 1) * a n ^ 2) := by
  induction n with
  | zero => simp [wallis]
  | succ n ih =>
    have := a_pos n
    rw [wallis, prod_range_succ, ← wallis, ih, a_succ]
    push_cast
    field_simp
    ring

lemma wallis_lim : Tendsto wallis atTop (𝓝 (π / 2)) := by
  refine Real.tendsto_prod_pi_div_two.congr fun n => prod_congr rfl fun k _ => ?_
  field_simp

/-- `(n + 1/2) a_n² → 1/π`. -/
lemma lim_down : Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) * a n ^ 2) atTop (𝓝 (1 / π)) := by
  have k := (wallis_lim.inv₀ (by positivity)).const_mul (1 / 2)
  rw [show 1 / 2 * (π / 2)⁻¹ = 1 / π by field_simp] at k
  refine k.congr fun n => ?_
  have := a_pos n
  rw [wallis_eq]; field_simp

lemma sq_lim : Tendsto (fun n => a n ^ 2) atTop (𝓝 0) := by
  have k := lim_down.div_atTop
    (tendsto_atTop_add_const_right atTop (1 / 2 : ℝ) tendsto_natCast_atTop_atTop)
  refine k.congr fun n => ?_
  field_simp

/-- The two sequences differ by `a_n² / 2`, so they have the same limit. -/
lemma lim_up : Tendsto (fun n : ℕ => n * a n ^ 2) atTop (𝓝 (1 / π)) := by
  have k := lim_down.sub (sq_lim.const_mul (1 / 2))
  rw [mul_zero, sub_zero] at k
  exact k.congr fun n => by ring

lemma a_lim : Tendsto a atTop (𝓝 0) := by
  have k := sq_lim.sqrt
  rw [Real.sqrt_zero] at k
  exact k.congr fun n => Real.sqrt_sq (a_pos n).le

lemma below (n : ℕ) : n * a n ^ 2 < 1 / π :=
  (grows n).trans_le (up.monotone.ge_of_tendsto lim_up (n + 1))

lemma above (n : ℕ) : 1 / π < ((n : ℝ) + 1 / 2) * a n ^ 2 :=
  (down.antitone.le_of_tendsto lim_down (n + 1)).trans_lt (shrinks n)

lemma lower (n : ℕ) : 1 / √(π * (n + 1 / 2)) < a n := by
  rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_lt' (a_pos n),
    div_lt_iff₀ (by positivity)]
  have := above n
  rw [div_lt_iff₀ pi_pos] at this
  linarith

lemma upper (n : ℕ) (hn : 1 ≤ n) : a n < 1 / √(π * n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, Real.lt_sqrt (a_pos n).le,
    lt_div_iff₀ (by positivity)]
  have := below n
  rw [lt_div_iff₀ pi_pos] at this
  linarith

/-! ## Step 4 -/

/-- Part (c). -/
lemma a_sum (n : ℕ) : ∑ k ∈ range n, a k = 2 * n * a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, a_succ]
    push_cast
    field_simp

/-- `prob.walks.at-home.proof`. First that `a_n` is the chance of as many heads as tails in `2n`
tosses, then the parts (a), (b) and (c). -/
theorem at_home :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → Bool), FairTosses μ X → ∀ n : ℕ,
        μ.real {ω | heads X (range (2 * n)) ω = tails X (range (2 * n)) ω} = a n) ∧
    (a 0 = 1 ∧ ∀ n : ℕ, a (n + 1) = (2 * n + 1) / (2 * n + 2) * a n) ∧
    ((StrictMono fun n : ℕ => n * a n ^ 2) ∧
      (StrictAnti fun n : ℕ => ((n : ℝ) + 1 / 2) * a n ^ 2) ∧
      Tendsto (fun n : ℕ => n * a n ^ 2) atTop (𝓝 (1 / π)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) * a n ^ 2) atTop (𝓝 (1 / π)) ∧
      ∀ n : ℕ, 1 ≤ n → 1 / √(π * (n + 1 / 2)) < a n ∧ a n < 1 / √(π * n)) ∧
    ∀ n : ℕ, ∑ k ∈ range n, a k = 2 * n * a n := by
  refine ⟨fun Ω _ μ _ X h n => ?_, ⟨a_zero, a_succ⟩,
    ⟨up, down, lim_up, lim_down, fun n hn => ⟨lower n, upper n hn⟩⟩, a_sum⟩
  rw [← home h n]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, pos_lead, N12Averages.Lead.lead]
  omega

end Arche.Lessons.Next.N12Walks.AtHome
