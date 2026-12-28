import Arche.Lessons.Next.N12Independence.FirstGirl

/-!
# The throws before the first six

A fair die is thrown until the first six, but at most `n` times. The space consists of all sequences
of `n` throws, equally likely; the sides are numbered `0, …, 5` and show the numbers `1, …, 6`.
-/

set_option autoImplicit false

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N12Independence.BeforeTheSix
open Arche.Lessons.FiniteChance.Space StoppedSum FirstGirl

variable {n : ℕ}

/-- All sequences of `n` throws are equally likely. -/
abbrev throws (n : ℕ) : Law (Fin n → Fin 6) := rounds (Fin 6) n

/-- The number on a side. -/
def number (a : Fin 6) : ℝ := (a : ℝ) + 1

/-- The side with the six. -/
def six (a : Fin 6) : Prop := a = 5

lemma six_number (a : Fin 6) : six a ↔ number a = 6 := by
  fin_cases a <;> norm_num [six, number, Fin.ext_iff]

/-- The number of throws, up to the first six. -/
def τ (ω : Fin n → Fin 6) : ℕ := until_ six ω

/-- The number of throws before the first six, and `n` if there is no six. -/
def σ (ω : Fin n → Fin 6) : ℕ := before six ω

/-- The sum of the first `k` numbers. -/
def sumTo (k : ℕ) (ω : Fin n → Fin 6) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < k), number (ω i)

lemma avg_number : avg number = 7 / 2 := by
  norm_num [avg, number, Fin.sum_univ_succ]

lemma miss_six : miss six = 5 / 6 := by
  norm_num [miss, avg, six, Fin.sum_univ_succ, Fin.ext_iff]

lemma geometric (n : ℕ) : ∑ i ∈ range n, (5 / 6 : ℝ) ^ i = 6 * (1 - (5 / 6) ^ n) := by
  rw [geom_sum_eq (by norm_num)]; ring

/-! ## Step 1. Until the six -/

lemma mean_τ : E (throws n) (fun ω => (τ ω : ℝ)) = 6 * (1 - (5 / 6) ^ n) := by
  rw [← geometric, ← miss_six]
  exact mean_until six

lemma stopping_τ : Stopping (fun (i : Fin n) (ω : Fin n → Fin 6) => number (ω i)) τ :=
  until_stopping six number fun a b h => by rw [six_number, six_number, h]

/-- The theorem on stopped sums applies with the mean `7/2`. -/
lemma sum_τ : E (throws n) (fun ω => sumTo (τ ω) ω) =
    7 / 2 * E (throws n) (fun ω => (τ ω : ℝ)) :=
  stopped_sum (throws n) (7 / 2) (fun i => (mean_round i number).trans avg_number)
    (fun i _ => rounds_indep number i) stopping_τ

/-! ## Step 2. Before the six -/

lemma P_σ (i : Fin n) : P (throws n) (fun ω => (i : ℕ) < σ ω) = (5 / 6) ^ ((i : ℕ) + 1) := by
  rw [← miss_six]; exact P_before six i

lemma mean_σ : E (throws n) (fun ω => (σ ω : ℝ)) = 5 * (1 - (5 / 6) ^ n) := by
  rw [tail (n := n) _ σ fun ω => before_le six ω]
  simp_rw [P_σ]
  rw [Fin.sum_univ_eq_sum_range (fun i => (5 / 6 : ℝ) ^ (i + 1)) n]
  simp_rw [pow_succ]
  rw [← sum_mul, geometric]; ring

/-- What throw `i + 1` contributes: its number counts if it is not a six and there was no six
before. -/
lemma contribution (i : Fin n) :
    E (throws n) (fun ω => if (i : ℕ) < σ ω then number (ω i) else 0) =
      (1 + 2 + 3 + 4 + 5) / 6 * (5 / 6) ^ (i : ℕ) := by
  have : (fun ω : Fin n → Fin 6 => if (i : ℕ) < σ ω then number (ω i) else 0) =
      fun ω => (if six (ω i) then 0 else number (ω i)) * none six i ω := by
    funext ω
    have e : (if (i : ℕ) < σ ω then (1 : ℝ) else 0) = none six (i + 1) ω :=
      if_congr (lt_before six ω i.2) rfl rfl
    rw [show (if (i : ℕ) < σ ω then number (ω i) else 0) =
      number (ω i) * if (i : ℕ) < σ ω then 1 else 0 by simp, e, none_succ]
    by_cases a : six (ω i) <;> simp [a]
  rw [this, none_apart six i fun a => if six a then 0 else number a, none_chance six i i.2.le,
    miss_six]
  congr 1
  norm_num [avg, six, number, Fin.sum_univ_succ, Fin.ext_iff]

lemma sum_σ : E (throws n) (fun ω => sumTo (σ ω) ω) =
    3 * E (throws n) (fun ω => (σ ω : ℝ)) := by
  simp only [sumTo, sum_filter]
  rw [sums, tail (n := n) _ σ fun ω => before_le six ω, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [contribution, P_σ, pow_succ]; ring

/-! ## Step 3. No stopping time -/

/-- The event `σ ≤ 0` says that the first throw is a six. -/
lemma σ_zero (hn : 0 < n) (ω : Fin n → Fin 6) : σ ω ≤ 0 ↔ six (ω ⟨0, hn⟩) := by
  rw [← not_iff_not, not_le, σ, lt_before six ω hn]
  constructor
  · exact fun h => h ⟨0, hn⟩ (by simp)
  · intro h j hj
    have : j = ⟨0, hn⟩ := Fin.ext (by simpa using hj)
    rwa [this]

/-- It is not determined before the first throw. -/
lemma not_stopping (hn : 0 < n) :
    ¬ Stopping (fun (i : Fin n) (ω : Fin n → Fin 6) => number (ω i)) σ := by
  intro h
  have := h.2 0 (Nat.zero_le _) (fun _ => 5) (fun _ => 0) fun j hj => absurd hj (Nat.not_lt_zero _)
  rw [σ_zero hn, σ_zero hn] at this
  exact absurd (this.mp rfl) (by simp [six])

/-- `x.prob.independence.before-the-six.solution`, for `n ≥ 1`. (a) The mean number of throws and the
mean sum, which is `7/2` times the mean number. (b) The mean sum before the six. (c) `σ` is not a
stopping time, since `σ ≤ 0` is not determined before the first throw; a throw that counts is not a
six and has the mean `3`; and the mean sum in (b) is indeed not `7/2` times the mean of `σ`. -/
theorem before_the_six (hn : 1 ≤ n) :
    (E (throws n) (fun ω => (τ ω : ℝ)) = 6 * (1 - (5 / 6) ^ n) ∧
      Stopping (fun (i : Fin n) (ω : Fin n → Fin 6) => number (ω i)) τ ∧
      E (throws n) (fun ω => sumTo (τ ω) ω) = 7 / 2 * E (throws n) (fun ω => (τ ω : ℝ)) ∧
      E (throws n) (fun ω => sumTo (τ ω) ω) = 21 * (1 - (5 / 6) ^ n)) ∧
    (E (throws n) (fun ω => (σ ω : ℝ)) = 5 * (1 - (5 / 6) ^ n) ∧
      E (throws n) (fun ω => sumTo (σ ω) ω) = 3 * E (throws n) (fun ω => (σ ω : ℝ)) ∧
      E (throws n) (fun ω => sumTo (σ ω) ω) = 15 * (1 - (5 / 6) ^ n)) ∧
    ((∀ ω : Fin n → Fin 6, σ ω ≤ 0 ↔ number (ω ⟨0, hn⟩) = 6) ∧
      ¬ Stopping (fun (i : Fin n) (ω : Fin n → Fin 6) => number (ω i)) σ ∧
      (∀ i : Fin n, (∀ ω : Fin n → Fin 6, (i : ℕ) < σ ω → number (ω i) ≠ 6) ∧
        E (throws n) (fun ω => if (i : ℕ) < σ ω then number (ω i) else 0) /
          P (throws n) (fun ω => (i : ℕ) < σ ω) = 3) ∧
      E (throws n) (fun ω => sumTo (σ ω) ω) ≠ 7 / 2 * E (throws n) (fun ω => (σ ω : ℝ))) := by
  have small : (5 / 6 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  refine ⟨⟨mean_τ, stopping_τ, sum_τ, ?_⟩, ⟨mean_σ, sum_σ, ?_⟩,
    fun ω => (σ_zero hn ω).trans (six_number _), not_stopping hn, fun i => ⟨fun ω h => ?_, ?_⟩, ?_⟩
  · rw [sum_τ, mean_τ]; ring
  · rw [sum_σ, mean_σ]; ring
  · exact fun e => (lt_before six ω i.2).mp h i (by omega) ((six_number _).mpr e)
  · rw [contribution, P_σ, pow_succ]
    have : (5 / 6 : ℝ) ^ (i : ℕ) ≠ 0 := by positivity
    field_simp; norm_num
  · rw [sum_σ, mean_σ]
    intro h
    linarith

end Arche.Lessons.Next.N12Independence.BeforeTheSix
