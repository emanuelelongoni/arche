import Arche.Lessons.Entropy.Typical
import Arche.Lessons.Next.N12Entropy.NineTenths

/-!
# A thousand heads

The coin is the one of `NineTenths`; `true` is heads. The chances of the rows of `n` independent tosses,
the entropy `h` and the set `T` of the typical rows are those of the certificate of
`prob.entropy.typical`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.FalseMostLikely
open Finset Real Filter
open Arche.Lessons.FiniteChance.Space Arche.Lessons.FiniteChance.Entropy
open Arche.Lessons.Entropy.Product (prod)
open Arche.Lessons.Entropy.Typical (h T power certify)
open Arche.Lessons.Next.N12Entropy.NineTenths (toss toss_pos)
open scoped Classical Topology

/-- The refuted claim, for independent letters with the distribution `p`: for all large `n` a row whose
chance is the greatest has a chance between `2 ^ (-n (H + ε))` and `2 ^ (-n (H - ε))`. -/
def Claim : Prop := ∀ (S : Type) [Fintype S] (p : Law S) (ε : ℝ), 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → S, (∀ y, (prod p n).w y ≤ (prod p n).w x) →
    (2 : ℝ) ^ (-(n * (h p + ε))) ≤ (prod p n).w x ∧
      (prod p n).w x ≤ (2 : ℝ) ^ (-(n * (h p - ε)))

/-- The number of tails. -/
def tails {n : ℕ} (x : Fin n → Bool) : ℕ := #(univ.filter fun i => x i = false)

/-- The row of heads. -/
def heads (n : ℕ) : Fin n → Bool := fun _ => true

/-- Each change to tails divides the chance by `9`. -/
lemma chance {n : ℕ} (x : Fin n → Bool) :
    (prod toss n).w x = (9 / 10) ^ n / 9 ^ tails x := by
  have e (b : Bool) : toss.w b = 9 / 10 * if b = false then (9 : ℝ)⁻¹ else 1 := by
    cases b <;> norm_num [toss]
  simp only [prod, e, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite,
    one_pow, mul_one, tails, inv_pow, div_eq_mul_inv ((9 / 10 : ℝ) ^ n)]

lemma chance_heads (n : ℕ) : (prod toss n).w (heads n) = (9 / 10) ^ n := by
  simp [chance, tails, heads]

/-- The row of heads is more likely than every other one. -/
lemma most_likely {n : ℕ} (x : Fin n → Bool) (ne : x ≠ heads n) :
    (prod toss n).w x < (prod toss n).w (heads n) := by
  rw [chance_heads, chance]
  refine div_lt_self (by positivity) (one_lt_pow₀ (by norm_num) ?_)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  exact (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by simpa [heads] using hi⟩⟩).ne'

/-- `c = log₂ (10/9)`. -/
def c : ℝ := log (10 / 9) / log 2

lemma power_heads (n : ℕ) : ((9 : ℝ) / 10) ^ n = (2 : ℝ) ^ (-(c * n)) := by
  rw [power (by positivity : (0 : ℝ) < (9 / 10) ^ n)]
  congr 2
  rw [info, log_pow, c, show (10 / 9 : ℝ) = (9 / 10)⁻¹ by norm_num, log_inv]
  ring

/-- `H = c + 1/10 log₂ 9`. -/
lemma entropy : h toss = c + 1 / 10 * (log 9 / log 2) := by
  have : log (10 : ℝ) = log (10 / 9) + log 9 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [h, NineTenths.entropy, this, c]
  ring

lemma log_nine : 3 < log 9 / log 2 := by
  rw [lt_div_iff₀ two, show (3 : ℝ) * log 2 = log (2 ^ 3) by rw [log_pow]; norm_num]
  exact log_lt_log (by norm_num) (by norm_num)

/-- The chance is larger than `2 ^ (-n (H - 1/10))`. -/
lemma too_likely {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (-(n * (h toss - 1 / 10))) < (prod toss n).w (heads n) := by
  rw [chance_heads, power_heads]
  refine rpow_lt_rpow_of_exponent_lt one_lt_two ?_
  have r : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [entropy]
  nlinarith [log_nine]

lemma refuted : ¬ Claim := by
  intro claim
  obtain ⟨n, hn, k⟩ :=
    ((eventually_ge_atTop 1).and (claim Bool toss (1 / 10) (by norm_num))).exists
  refine (k (heads n) fun y => ?_).2.not_gt (too_likely hn)
  by_cases e : y = heads n
  · rw [e]
  · exact (most_likely y e).le

/-- The chance of a row as a power of `2`. -/
lemma info_row {n : ℕ} (x : Fin n → Bool) :
    (prod toss n).w x = (2 : ℝ) ^ (-(c * n + tails x * (log 9 / log 2))) := by
  have nine : (9 : ℝ) ^ tails x = (2 : ℝ) ^ (tails x * (log 9 / log 2)) := by
    rw [rpow_def_of_pos two_pos, mul_left_comm, mul_div_cancel₀ _ two.ne',
      ← log_pow, exp_log (by positivity)]
  rw [chance, power_heads, nine, ← rpow_sub two_pos]
  congr 1; ring

/-- A typical row has about `n / 10` tails. -/
lemma typical_tails {n : ℕ} {ε : ℝ} {x : Fin n → Bool} (hx : x ∈ T toss ε n) :
    |tails x - (n : ℝ) / 10| ≤ ε / 3 * n := by
  obtain ⟨a, b⟩ := (mem_filter.mp hx).2
  rw [info_row, rpow_le_rpow_left_iff one_lt_two, entropy] at a b
  have l := log_nine
  have k : |tails x - (n : ℝ) / 10| * (log 9 / log 2) ≤ ε * n := by
    have s : |tails x - (n : ℝ) / 10| * (log 9 / log 2) =
        |(tails x - (n : ℝ) / 10) * (log 9 / log 2)| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < log 9 / log 2)]
    rw [s, abs_le]
    constructor <;> linarith
  nlinarith [abs_nonneg (tails x - (n : ℝ) / 10)]

/-- A typical row is less likely than the row of heads by the factor `2 ^ (-n (3/10 - ε))`. -/
lemma typical_less {n : ℕ} {ε : ℝ} {x : Fin n → Bool} (hx : x ∈ T toss ε n) :
    (prod toss n).w x ≤ (2 : ℝ) ^ (-(n * (3 / 10 - ε))) * (prod toss n).w (heads n) := by
  refine (mem_filter.mp hx).2.2.trans ?_
  rw [chance_heads, power_heads, ← rpow_add two_pos]
  refine rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [entropy]
  nlinarith [log_nine, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- prob.entropy.false-most-likely.witness. For the coin with the chance `9/10` of heads the row of
heads is the only most likely one, its chance is `(9/10) ^ n = 2 ^ (-c n)`, the entropy is
`c + 1/10 log₂ 9 > c + 3/10`, and for `ε = 1/10` and every `n ≥ 1` the chance is too large. So the
claim is false. What is true: a typical row has about `n / 10` tails, it is much less likely than the
row of heads, and the chance of all typical rows together tends to `1`. -/
theorem witness :
    ((∀ (n : ℕ) (x : Fin n → Bool), x ≠ heads n → (prod toss n).w x < (prod toss n).w (heads n)) ∧
      (∀ n : ℕ, (prod toss n).w (heads n) = (9 / 10) ^ n ∧
        ((9 : ℝ) / 10) ^ n = (2 : ℝ) ^ (-(c * n))) ∧
      h toss = c + 1 / 10 * (log 9 / log 2) ∧ c + 3 / 10 < h toss ∧
      ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (-(n * (h toss - 1 / 10))) < (prod toss n).w (heads n)) ∧
    ¬ Claim ∧
    ((∀ (ε : ℝ) (n : ℕ), ∀ x ∈ T toss ε n, |tails x - (n : ℝ) / 10| ≤ ε / 3 * n ∧
        (prod toss n).w x ≤ (2 : ℝ) ^ (-(n * (3 / 10 - ε))) * (prod toss n).w (heads n)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P (prod toss n) (· ∈ T toss ε n)) atTop (𝓝 1)) :=
  ⟨⟨fun _ => most_likely, fun n => ⟨chance_heads n, power_heads n⟩, entropy,
    by rw [entropy]; linarith [log_nine], fun _ => too_likely⟩, refuted,
    fun _ _ _ hx => ⟨typical_tails hx, typical_less hx⟩, fun _ he => (certify toss toss_pos he).1.1⟩

end Arche.Lessons.Next.N12Entropy.FalseMostLikely
