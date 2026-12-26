import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Sums over divisors with alternating signs, and counting by the values of a function -/

namespace Arche.Lessons.Next.N5SquareSums.SharedA
open Finset Filter Topology

/-- The values of `χ` that are not `0` are `1` and `-1` in turn: `σ d` is the sign of the next value
that is not `0`, from the place `d` on. -/
def Alternates (χ σ : ℕ → ℤ) : Prop :=
  (∀ d, σ d = 1 ∨ σ d = -1) ∧
    ∀ d, (χ d = σ d ∧ σ (d + 1) = -σ d) ∨ (χ d = 0 ∧ σ (d + 1) = σ d)

theorem Alternates.abs_le {χ σ : ℕ → ℤ} (h : Alternates χ σ) (d : ℕ) : |(χ d : ℝ)| ≤ 1 := by
  rcases h.2 d with ⟨a, -⟩ | ⟨a, -⟩
  · rcases h.1 d with b | b <;> simp [a, b]
  · simp [a]

/-- The sum of terms with alternating signs, whose sizes do not increase, has the sign of the first
term, and is not larger than the first term. -/
theorem alternating {χ σ : ℕ → ℤ} (h : Alternates χ σ) {w : ℕ → ℝ} (w0 : ∀ d, 0 ≤ w d) :
    ∀ (l a : ℕ), (∀ d ≥ a, w (d + 1) ≤ w d) →
      0 ≤ σ a * ∑ d ∈ Ico a (a + l), χ d * w d ∧ σ a * ∑ d ∈ Ico a (a + l), χ d * w d ≤ w a := by
  intro l
  induction l with
  | zero => intro a _; simp [w0]
  | succ l ih =>
    intro a anti
    obtain ⟨lo, hi⟩ := ih (a + 1) fun d hd => anti d (by omega)
    have step := anti a le_rfl
    rw [sum_eq_sum_Ico_succ_bot (by omega), show a + (l + 1) = a + 1 + l by omega]
    set S := ∑ d ∈ Ico (a + 1) (a + 1 + l), χ d * w d
    have sq : (σ a : ℝ) * σ a = 1 := by rcases h.1 a with b | b <;> simp [b]
    rcases h.2 a with ⟨c, e⟩ | ⟨c, e⟩
    · rw [e] at lo hi
      push_cast at lo hi
      rw [c, show (σ a : ℝ) * (σ a * w a + S) = w a - -σ a * S by linear_combination w a * sq]
      constructor <;> linarith
    · rw [e] at lo hi
      rw [c]
      simp only [Int.cast_zero, zero_mul, zero_add]
      exact ⟨lo, hi.trans step⟩

theorem alternating_abs {χ σ : ℕ → ℤ} (h : Alternates χ σ) {w : ℕ → ℝ} (w0 : ∀ d, 0 ≤ w d)
    {a b : ℕ} (ab : a ≤ b) (anti : ∀ d ≥ a, w (d + 1) ≤ w d) :
    |∑ d ∈ Ico a b, χ d * w d| ≤ w a := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le ab
  obtain ⟨lo, hi⟩ := alternating h w0 l a anti
  rcases h.1 a with b | b <;> rw [b] at lo hi <;> push_cast at lo hi <;> rw [abs_le] <;>
    constructor <;> linarith [w0 a]

/-- Multiples instead of divisors. -/
theorem multiples (χ : ℕ → ℤ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, χ d = ∑ d ∈ Icc 1 N, χ d * (N / d : ℕ) := by
  rw [sum_comm' (t' := Icc 1 N) (s' := fun d => (Icc 1 N).filter (d ∣ ·))]
  · refine sum_congr rfl fun d _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm, show Icc 1 N = Ioc 0 N from rfl,
      Nat.Ioc_filter_dvd_card_eq_div]
  · intro n d
    simp only [mem_Icc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨a, b⟩, c, -⟩
      exact ⟨⟨⟨a, b⟩, c⟩, Nat.pos_of_dvd_of_pos c a, (Nat.le_of_dvd a c).trans b⟩
    · rintro ⟨⟨⟨a, b⟩, c⟩, -⟩
      exact ⟨⟨a, b⟩, c, by omega⟩

/-- Small divisors: without rounding the sum over `d ≤ √N` changes by at most `√N`. -/
theorem small {χ σ : ℕ → ℤ} (h : Alternates χ σ) (N : ℕ) :
    |∑ d ∈ Ico 1 (N.sqrt + 1), χ d * ((N / d : ℕ) : ℝ) -
      ∑ d ∈ Ico 1 (N.sqrt + 1), χ d * ((N : ℝ) / d)| ≤ √N := by
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ d ∈ Ico 1 (N.sqrt + 1), |χ d * ((N / d : ℕ) : ℝ) - χ d * ((N : ℝ) / d)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Ico 1 (N.sqrt + 1), (1 : ℝ) := sum_le_sum fun d hd => by
        have d0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ico.mp hd).1
        have up : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
        have lo : (N : ℝ) / d < (N / d : ℕ) + 1 := by
          rw [div_lt_iff₀ d0]
          exact_mod_cast (Nat.div_lt_iff_lt_mul (mem_Ico.mp hd).1).mp (Nat.lt_succ_self (N / d))
        rw [← mul_sub, abs_mul]
        exact (mul_le_mul (h.abs_le d) (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
          zero_le_one).trans_eq (mul_one 1)
    _ = N.sqrt := by simp
    _ ≤ √N := Real.nat_sqrt_le_real_sqrt

theorem first_term (N : ℕ) : (N : ℝ) / (N.sqrt + 1 : ℕ) ≤ √N := by
  rw [div_le_iff₀ (by positivity)]
  have a : √N ≤ (N.sqrt + 1 : ℕ) := by push_cast; exact Real.real_sqrt_le_nat_sqrt_succ
  nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N), Real.sqrt_nonneg (N : ℝ)]

/-- Large divisors: both sums over `d > √N` are at most `√N`. -/
theorem large {χ σ : ℕ → ℤ} (h : Alternates χ σ) (N : ℕ) {M : ℕ} (hM : N.sqrt < M) :
    |∑ d ∈ Ico (N.sqrt + 1) M, χ d * ((N / d : ℕ) : ℝ)| ≤ √N ∧
      |∑ d ∈ Ico (N.sqrt + 1) M, χ d * ((N : ℝ) / d)| ≤ √N := by
  constructor
  · refine (alternating_abs h (w := fun d => ((N / d : ℕ) : ℝ)) (fun d => by positivity) hM
      fun d hd => ?_).trans ((Nat.cast_div_le).trans (first_term N))
    exact_mod_cast Nat.div_le_div_left (Nat.le_succ d) (by omega)
  · refine (alternating_abs h (w := fun d => (N : ℝ) / d) (fun d => by positivity) hM
      fun d hd => ?_).trans (first_term N)
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    push_cast
    gcongr
    linarith

/-- The three bounds together: the mean of the sums over divisors and the partial sums of
`∑ χ(d)/d`. -/
theorem bound {χ σ : ℕ → ℤ} (h : Alternates χ σ) (N : ℕ) {M : ℕ} (hM : N < M) :
    |((∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, χ d : ℤ) : ℝ) - N * ∑ d ∈ Ico 1 M, (χ d : ℝ) / d| ≤
      3 * √N := by
  have sM : N.sqrt < M := (Nat.sqrt_le_self N).trans_lt hM
  have long : ((∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, χ d : ℤ) : ℝ) =
      ∑ d ∈ Ico 1 M, χ d * ((N / d : ℕ) : ℝ) := by
    rw [multiples, Int.cast_sum]
    simp only [Int.cast_mul, Int.cast_natCast]
    refine sum_subset (fun d hd => ?_) fun d hd hd' => ?_
    · rw [mem_Icc] at hd; rw [mem_Ico]; omega
    · rw [mem_Ico] at hd; rw [mem_Icc] at hd'
      rw [Nat.div_eq_of_lt (by omega)]; simp
  have pull : N * ∑ d ∈ Ico 1 M, (χ d : ℝ) / d = ∑ d ∈ Ico 1 M, χ d * ((N : ℝ) / d) := by
    rw [mul_sum]; exact sum_congr rfl fun d _ => by ring
  rw [long, pull, ← sum_Ico_consecutive _ (by omega : 1 ≤ N.sqrt + 1) sM,
    ← sum_Ico_consecutive (fun d => (χ d : ℝ) * ((N : ℝ) / d)) (by omega : 1 ≤ N.sqrt + 1) sM]
  have a := abs_le.mp (small h N)
  have b := abs_le.mp (large h N sM).1
  have c := abs_le.mp (large h N sM).2
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- The bound for the value of the series, reached along partial sums. -/
theorem bound_limit {χ σ : ℕ → ℤ} (h : Alternates χ σ) {L : ℝ} {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop)
    (lim : Tendsto (fun K => ∑ d ∈ Ico 1 (g K), (χ d : ℝ) / d) atTop (𝓝 L)) (N : ℕ) :
    |((∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, χ d : ℤ) : ℝ) - N * L| ≤ 3 * √N := by
  refine le_of_tendsto ((tendsto_const_nhds.sub (lim.const_mul (N : ℝ))).abs) ?_
  filter_upwards [hg.eventually_gt_atTop N] with K hK
  exact bound h N hK

/-- A sum over the divisors with the signs `1` and `-1` is a difference of two numbers. -/
theorem sum_signs {A B : ℕ → Prop} [DecidablePred A] [DecidablePred B] (h : ∀ d, A d → ¬ B d)
    (s : Finset ℕ) :
    ∑ d ∈ s, (if A d then 1 else if B d then -1 else 0 : ℤ) = #{d ∈ s | A d} - #{d ∈ s | B d} := by
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  have := h d
  split_ifs <;> simp_all

/-- Counting by values: the elements with `f ≤ M` are those with `f = n` for the `n ≤ M`. -/
theorem count {α : Type*} (f : α → ℕ) (fin : ∀ n, {a | f a = n}.Finite) (M : ℕ) :
    {a | f a ≤ M}.Finite ∧
      {a | f a ≤ M}.ncard = {a | f a = 0}.ncard + ∑ n ∈ Icc 1 M, {a | f a = n}.ncard := by
  induction M with
  | zero => simpa using fin 0
  | succ M ih =>
    have e : {a | f a ≤ M + 1} = {a | f a ≤ M} ∪ {a | f a = M + 1} := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
    have dis : Disjoint {a | f a ≤ M} {a | f a = M + 1} := by
      rw [Set.disjoint_left]; intro a; simp only [Set.mem_ofPred_eq]; omega
    rw [e]
    refine ⟨ih.1.union (fin _), ?_⟩
    rw [Set.ncard_union_eq dis ih.1 (fin _), ih.2, sum_Icc_succ_top (by omega), add_assoc]

/-- If the counts are `c` times the sums over divisors, the mean count tends to `c L`: divide the
bound by `R²`. -/
theorem mean {S : ℕ → ℝ} {L : ℝ} (h : ∀ N : ℕ, |S N - N * L| ≤ 3 * √N) (c : ℝ) :
    Tendsto (fun R : ℕ => (1 + c * S (R ^ 2)) / (R : ℝ) ^ 2) atTop (𝓝 (c * L)) := by
  have inv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have z : Tendsto (fun R : ℕ => ((R : ℝ)⁻¹) ^ 2 + |c| * (3 * (R : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (inv.pow 2).add ((inv.const_mul 3).const_mul |c|)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [eventually_gt_atTop 0] with R hR
  have r0 : (0 : ℝ) < R := by exact_mod_cast hR
  have b := h (R ^ 2)
  push_cast at b
  rw [Real.sqrt_sq r0.le] at b
  rw [Real.norm_eq_abs, show (1 + c * S (R ^ 2)) / (R : ℝ) ^ 2 - c * L =
    ((R : ℝ)⁻¹) ^ 2 + c * ((S (R ^ 2) - (R : ℝ) ^ 2 * L) / (R : ℝ) ^ 2) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ((R : ℝ)⁻¹) ^ 2), abs_mul, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (R : ℝ) ^ 2)]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  refine b.trans (le_of_eq ?_)
  field_simp

end Arche.Lessons.Next.N5SquareSums.SharedA
