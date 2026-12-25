import Arche.Developments.DoublingForEver.Claim1
import Arche.Developments.DoublingForEver.Claim4
import Arche.Developments.DoublingForEver.Claim5
import Arche.Lessons.Tauberian.FalseConverse

set_option autoImplicit false

open Filter Finset Topology
open Arche.Developments.DoublingForEver
open Claim5 (mean)
open Claim6 (partialSum)

namespace Arche.Drills.Items.DoublingForEver

/-!
Certificates for the drills of `library/drills/dev.ana.tauberian.methods.doubling-for-ever.yaml`.

From the reading's own certificates: `shift a` is the series `a` without its first term, `Method K` is a
method that follows the rules of the reading, and `M.Gives a s` says that it gives the number `s` to the
series with the terms `a 0, a 1, a 2, …`. `partialSum a n` is `a 0 + ⋯ + a n`, and `mean a n` is the
average of the first `n` partial sums. A field `K` of characteristic `0` stands for the numbers; the real
and the complex numbers are examples, and `RCLike K` says that `K` is one of these two.
-/

/-! ### Only the rules -/

/-- Drill `dev.ana.tauberian.methods.doubling-for-ever/forced-value`. The numbers are `-1` and `3`. The
method is given by the series `V` that get a number and by the numbers `m`. Only the rules of the
question are used: sums, multiples, and that a first term may be taken away. The rest of the theorem says
what the explanation says of the two series, and that a method with these rules exists for each. -/
theorem forced_value :
    (∀ {K : Type*} [Field K] [CharZero K],
      (∀ (V : Submodule K (ℕ → K)) (m : V →ₗ[K] K),
        (∀ a (h : a ∈ V), ∃ h' : shift a ∈ V, m ⟨shift a, h'⟩ = m ⟨a, h⟩ - a 0) →
        (∀ h : (fun n : ℕ => 2 * 3 ^ n) ∈ V, m ⟨_, h⟩ = -1) ∧
        (∀ h : (fun n : ℕ => 9 / 2 * (-1 / 2) ^ n) ∈ V, m ⟨_, h⟩ = 3)) ∧
      -- without the first term they are `3` times and `-1/2` times the whole
      (shift (fun n : ℕ => (2 * 3 ^ n : K)) = (3 : K) • fun n : ℕ => (2 * 3 ^ n : K)) ∧
      (shift (fun n : ℕ => (9 / 2 * (-1 / 2) ^ n : K)) =
        (-1 / 2 : K) • fun n : ℕ => (9 / 2 * (-1 / 2) ^ n : K)) ∧
      -- there are such methods
      (∃ M : Method K, M.Gives (fun n : ℕ => 2 * 3 ^ n) (-1)) ∧
      ∃ M : Method K, M.Gives (fun n : ℕ => 9 / 2 * (-1 / 2) ^ n) 3) ∧
    -- the terms as they are written, and the usual value of the second series
    ((fun n : ℕ => (2 * 3 ^ n : ℝ)) 0 = 2 ∧ (fun n : ℕ => (2 * 3 ^ n : ℝ)) 1 = 6 ∧
      (fun n : ℕ => (2 * 3 ^ n : ℝ)) 2 = 18 ∧ (fun n : ℕ => (2 * 3 ^ n : ℝ)) 3 = 54) ∧
    ((fun n : ℕ => (9 / 2 * (-1 / 2) ^ n : ℝ)) 0 = 9 / 2 ∧
      (fun n : ℕ => (9 / 2 * (-1 / 2) ^ n : ℝ)) 1 = -(9 / 4) ∧
      (fun n : ℕ => (9 / 2 * (-1 / 2) ^ n : ℝ)) 2 = 9 / 8 ∧
      (fun n : ℕ => (9 / 2 * (-1 / 2) ^ n : ℝ)) 3 = -(9 / 16)) ∧
    HasSum (fun n : ℕ => (9 / 2 * (-1 / 2) ^ n : ℝ)) 3 := by
  refine ⟨fun {K} _ _ => ?_, by norm_num, by norm_num, ?_⟩
  · -- if the rest is `z` times the whole, then `s - a 0 = z * s`
    have key : ∀ (V : Submodule K (ℕ → K)) (m : V →ₗ[K] K),
        (∀ a (h : a ∈ V), ∃ h' : shift a ∈ V, m ⟨shift a, h'⟩ = m ⟨a, h⟩ - a 0) →
        ∀ (a : ℕ → K) (z : K), shift a = z • a → ∀ h : a ∈ V, m ⟨a, h⟩ - a 0 = z * m ⟨a, h⟩ := by
      intro V m rule a z e h
      obtain ⟨h', e'⟩ := rule a h
      have : (⟨shift a, h'⟩ : V) = z • ⟨a, h⟩ := Subtype.ext e
      rw [← e', this, map_smul, smul_eq_mul]
    have e1 : shift (fun n : ℕ => (2 * 3 ^ n : K)) = (3 : K) • fun n : ℕ => (2 * 3 ^ n : K) := by
      funext n; simp only [shift, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : shift (fun n : ℕ => (9 / 2 * (-1 / 2) ^ n : K)) =
        (-1 / 2 : K) • fun n : ℕ => (9 / 2 * (-1 / 2) ^ n : K) := by
      funext n; simp only [shift, Pi.smul_apply, smul_eq_mul]; ring
    have val : ∀ (V : Submodule K (ℕ → K)) (m : V →ₗ[K] K),
        (∀ a (h : a ∈ V), ∃ h' : shift a ∈ V, m ⟨shift a, h'⟩ = m ⟨a, h⟩ - a 0) →
        (∀ h : (fun n : ℕ => 2 * 3 ^ n) ∈ V, m ⟨_, h⟩ = -1) ∧
        (∀ h : (fun n : ℕ => 9 / 2 * (-1 / 2) ^ n) ∈ V, m ⟨_, h⟩ = 3) := by
      refine fun V m rule => ⟨fun h => ?_, fun h => ?_⟩
      · have := key V m rule _ _ e1 h
        rw [pow_zero] at this
        linear_combination (-1 / 2 : K) * this
      · have := key V m rule _ _ e2 h
        rw [pow_zero] at this
        linear_combination (2 / 3 : K) * this
    have rule : ∀ M : Method K, ∀ a (h : a ∈ M.V),
        ∃ h' : shift a ∈ M.V, M.m ⟨shift a, h'⟩ = M.m ⟨a, h⟩ - a 0 := fun M a h =>
      ⟨(M.shift_mem a).1 h, by rw [M.map_eq a h]; ring⟩
    refine ⟨val, e1, e2, ⟨.recurrence 3 0 (by norm_num), ?_⟩,
      ⟨.recurrence (-1 / 2) 0 (by norm_num), ?_⟩⟩
    · exact ⟨.of_forall fun n => by ring, (val _ _ (rule _)).1 _⟩
    · exact ⟨.of_forall fun n => by ring, (val _ _ (rule _)).2 _⟩
  · have h := (hasSum_geometric_of_abs_lt_one (r := (-1 / 2 : ℝ))
      (by rw [abs_lt]; constructor <;> norm_num)).mul_left (9 / 2)
    norm_num at h ⊢
    exact h

/-- The partial sums of `1 - 1 + 1 - ⋯` are `1, 0, 1, 0, …`. -/
theorem lamp_sums {K : Type*} [RCLike K] (n : ℕ) :
    partialSum (fun n : ℕ => (-1 : K) ^ n) n = (1 + (-1) ^ n) / 2 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [partialSum, sum_range_succ, ← partialSum, ih]; ring

/-- The averages of `1, 0, 1, 0, …` go to `1/2`. -/
theorem lamp_mean {K : Type*} [RCLike K] :
    Tendsto (mean fun n : ℕ => (-1 : K) ^ n) atTop (𝓝 (1 / 2)) := by
  have total : ∀ n : ℕ, ∑ i ∈ range n, partialSum (fun n : ℕ => (-1 : K) ^ n) i =
      n / 2 + (1 - (-1) ^ n) / 4 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, lamp_sums]; push_cast; ring
  have small : Tendsto (fun n : ℕ => (1 - (-1 : K) ^ n) / 4 / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [norm_div, RCLike.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
    rcases neg_one_pow_eq_or K n with h | h <;> rw [h] <;> norm_num
  have := small.const_add (1 / 2 : K)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [mean, total]
  field_simp

/-- Drill `dev.ana.tauberian.methods.doubling-for-ever/no-number-at-all`. No method gives a number to
`1 + 1 + 1 + ⋯` or to `1 + 2 + 3 + ⋯`. The other two get one: `1 - 1 + 1 - ⋯` gets `1/2` from the method
of averages, and `1 + 2 + 4 + ⋯` gets `-1` from a method that knows only the multiples of this series,
with finitely many terms changed. -/
theorem no_number_at_all :
    (∀ {K : Type*} [Field K] [CharZero K] (M : Method K),
      (¬ ∃ s, M.Gives (fun _ => 1) s) ∧ ¬ ∃ s, M.Gives (fun n => (n : K) + 1) s) ∧
    (∀ (K : Type) [RCLike K], ∃ A : Method K,
      (∀ a s, A.Gives a s ↔ Tendsto (mean a) atTop (𝓝 s)) ∧
      A.Gives (fun n : ℕ => (-1) ^ n) (1 / 2)) ∧
    ∀ {K : Type*} [Field K] [CharZero K], ∃ B : Method K,
      (∀ a, a ∈ B.V ↔ ∃ c : K, ∀ᶠ n : ℕ in atTop, a n = c * 2 ^ n) ∧
      B.Gives (fun n : ℕ => 2 ^ n) (-1) := by
  refine ⟨fun M => ⟨fun ⟨_, h, _⟩ => M.ones_notMem h, fun ⟨_, h, _⟩ => M.naturals_notMem h⟩,
    fun K _ => ?_, fun {K} _ _ => ?_⟩
  · obtain ⟨A, -, hA, -, -⟩ := Claim5.certificate K
    exact ⟨A, hA, (hA _ _).2 lamp_mean⟩
  · have mem : (fun n : ℕ => (2 : K) ^ n) ∈ (Method.recurrence (2 : K) 0 (by norm_num)).V :=
      .of_forall fun n => by ring
    refine ⟨.recurrence 2 0 (by norm_num), fun a => ?_, mem, ?_⟩
    · rw [Method.mem_recurrence]
      constructor
      · intro h
        obtain ⟨N, hN⟩ := eventually_atTop.1 h
        refine ⟨a (N + 1) / 2 ^ (N + 1), eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩⟩
        induction n, hn using Nat.le_induction with
        | base => field_simp
        | succ n hn ih =>
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          rw [hN k (by omega), ih]; ring
      · rintro ⟨c, h⟩
        obtain ⟨N, hN⟩ := eventually_atTop.1 h
        refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
        rw [hN (n + 2) (by omega), hN (n + 1) (by omega)]; ring
    · rw [Method.geometric _ (by norm_num) mem]; norm_num

/-! ### Tables that keep limits -/

/-- Whenever `x n` goes to a number, `y n = T x n` goes to the same number. The sequences begin with
`x 1`; `x 0` is not used for `n ≥ 1`. -/
def Keeps {K : Type*} [RCLike K] (T : (ℕ → K) → ℕ → K) : Prop :=
  ∀ (x : ℕ → K) (l : K), Tendsto x atTop (𝓝 l) → Tendsto (T x) atTop (𝓝 l)

/-- Drill `dev.ana.tauberian.methods.doubling-for-ever/tables-that-keep`. The first and the third table
keep every limit, the second and the fourth do not; for real and for complex numbers. The later parts say
what the explanation says about the weights and about the two sequences that are spoilt.
`Claim4.pair a b n` is the row with `a n` at the place `n` and `b n` at the place `n + 1`. -/
theorem tables_that_keep (K : Type*) [RCLike K] :
    (Keeps (fun (x : ℕ → K) n => 2 * x n - x (n + 1)) ∧
      ¬ Keeps (fun (x : ℕ → K) n => n ^ 2 * x n - (n ^ 2 - 1) * x (n + 1)) ∧
      Keeps (fun (x : ℕ → K) n => (∑ k ∈ Icc 1 n, x k) / (n + 1)) ∧
      ¬ Keeps (fun (x : ℕ → K) n => x n - x (n + 1))) ∧
    -- first table: the weights add up to `1`, their sizes to `3`, and they move away
    (∃ w : ℕ → ℕ → K, (∀ (x : ℕ → K) n, HasSum (fun k => w n k * x k) (2 * x n - x (n + 1))) ∧
      (∀ n, HasSum (w n) 1 ∧ HasSum (fun k => ‖w n k‖) 3) ∧
      ∀ k, Tendsto (fun n => w n k) atTop (𝓝 0)) ∧
    -- third table: the weights add up to `n / (n + 1)`, and this goes to `1`
    ((∀ n : ℕ, (∑ _k ∈ Icc 1 n, 1 / ((n : K) + 1)) = n / (n + 1)) ∧
      Tendsto (fun n : ℕ => (n : K) / (n + 1)) atTop (𝓝 1)) ∧
    -- second table: the sizes of the weights have no common bound, and `(-1) ^ n / n` is spoilt
    ((∃ w : ℕ → ℕ → K,
        (∀ (x : ℕ → K) n, HasSum (fun k => w n k * x k) (n ^ 2 * x n - (n ^ 2 - 1) * x (n + 1))) ∧
        (∀ n ≥ 1, HasSum (fun k => ‖w n k‖) ((n : ℝ) ^ 2 + (n ^ 2 - 1)))) ∧
      (¬ ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 + (n ^ 2 - 1) ≤ M) ∧
      Tendsto (fun n : ℕ => (-1 : K) ^ n / n) atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤
        ‖(n : K) ^ 2 * ((-1) ^ n / n) - (n ^ 2 - 1) * ((-1) ^ (n + 1) / (n + 1 : ℕ))‖) ∧
    -- fourth table: the weights add up to `0`, and `y n` goes to `0` for every convergent sequence
    ((∃ w : ℕ → ℕ → K, (∀ (x : ℕ → K) n, HasSum (fun k => w n k * x k) (x n - x (n + 1))) ∧
        ∀ n, HasSum (w n) 0) ∧
      ∀ (x : ℕ → K) (l : K), Tendsto x atTop (𝓝 l) →
        Tendsto (fun n => x n - x (n + 1)) atTop (𝓝 0)) := by
  have next : ∀ {x : ℕ → K} {l : K}, Tendsto x atTop (𝓝 l) →
      Tendsto (fun n => x (n + 1)) atTop (𝓝 l) := fun h => (tendsto_add_atTop_iff_nat 1).2 h
  have fourth : ∀ (x : ℕ → K) (l : K), Tendsto x atTop (𝓝 l) →
      Tendsto (fun n => x n - x (n + 1)) atTop (𝓝 0) := fun x l h => by
    simpa using h.sub (next h)
  have ratio : Tendsto (fun n : ℕ => (n : K) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have small : Tendsto (fun n : ℕ => (-1 : K) ^ n / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp
  -- `y n` is `(-1) ^ n * (2 n - 1)`
  have big : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤
      ‖(n : K) ^ 2 * ((-1) ^ n / n) - (n ^ 2 - 1) * ((-1) ^ (n + 1) / (n + 1 : ℕ))‖ := fun n hn => by
    have h0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h1 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have e : (n : K) ^ 2 * ((-1) ^ n / n) - (n ^ 2 - 1) * ((-1) ^ (n + 1) / (n + 1 : ℕ)) =
        (-1) ^ n * ((2 * n - 1 : ℝ) : K) := by
      push_cast
      field_simp
      ring
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_ofReal]
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨⟨fun x l h => ?_, fun h => ?_, fun x l h => ?_, fun h => ?_⟩,
    ⟨Claim4.pair (fun _ => 2) (fun _ => -1), fun x n => ?_, fun n => ⟨?_, ?_⟩,
      Claim4.pair_fades _ _⟩, ⟨fun n => ?_, ratio⟩,
    ⟨⟨Claim4.pair (fun n => n ^ 2) (fun n => -(n ^ 2 - 1)), fun x n => ?_, fun n hn => ?_⟩, ?_,
      small, big⟩,
    ⟨⟨Claim4.pair (fun _ => 1) (fun _ => -1), fun x n => ?_, fun n => ?_⟩, fourth⟩⟩
  · convert (h.const_mul 2).sub (next h) using 2; ring
  · refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _
      ((eventually_ge_atTop 1).mono big) tendsto_natCast_atTop_atTop) _ (h _ _ small).norm
  · have c := ratio.mul (next h).cesaro_smul
    rw [one_mul] at c
    refine c.congr fun n => ?_
    have e : ∑ k ∈ Icc 1 n, x k = ∑ i ∈ range n, x (i + 1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
    change _ = (∑ k ∈ Icc 1 n, x k) / ((n : K) + 1)
    rw [e, RCLike.real_smul_eq_coe_mul]
    push_cast
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
      field_simp
  · have := h (fun _ => 1) 1 tendsto_const_nhds
    simp only [sub_self] at this
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds this)
  · convert Claim4.pair_hasSum _ _ x n using 1; ring
  · convert Claim4.pair_sum _ _ n using 1; norm_num
  · convert Claim4.pair_sizes _ _ n using 1; norm_num
  · rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_one_div]
  · convert Claim4.pair_hasSum _ _ x n using 1; ring
  · convert Claim4.pair_sizes _ _ n using 1
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : (n : K) ^ 2 - 1 = (((n : ℝ) ^ 2 - 1 : ℝ) : K) := by push_cast; rfl
    rw [norm_neg, e, RCLike.norm_ofReal, abs_of_nonneg (by nlinarith), norm_pow,
      RCLike.norm_natCast]
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max M 1)
    have h1 : (1 : ℝ) < n := (le_max_right _ _).trans_lt hn
    have := hM n (by exact_mod_cast h1.le)
    nlinarith [le_max_left M 1]
  · convert Claim4.pair_hasSum _ _ x n using 1; ring
  · convert Claim4.pair_sum _ _ n using 1; ring

/-! ### Who reaches what -/

/-- Drill `dev.ana.tauberian.methods.doubling-for-ever/averages-find`. The averages of the partial sums
have a limit for the first and the last series, `1/2` and `2/3`, and none for the two in the middle. For
`1 - 2 + 3 - ⋯` the partial sums are `1, -1, 2, -2, …`; the average of an even number of them is `0`, and
of an odd number more than `1/2`. For `1 + 1 + 1 + ⋯` the averages pass every bound. -/
theorem averages_find :
    ((∃ l, Tendsto (mean fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 l)) ∧
      (¬ ∃ l, Tendsto (mean fun n : ℕ => (-1 : ℝ) ^ n * (n + 1)) atTop (𝓝 l)) ∧
      (¬ ∃ l, Tendsto (mean fun _ : ℕ => (1 : ℝ)) atTop (𝓝 l)) ∧
      ∃ l, Tendsto (mean fun n : ℕ => (-1 / 2 : ℝ) ^ n) atTop (𝓝 l)) ∧
    ((∀ m, partialSum (fun n : ℕ => (-1 : ℝ) ^ n) (2 * m) = 1 ∧
        partialSum (fun n : ℕ => (-1 : ℝ) ^ n) (2 * m + 1) = 0) ∧
      Tendsto (mean fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 (1 / 2))) ∧
    ((∀ m, partialSum (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1)) (2 * m) = m + 1 ∧
        partialSum (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1)) (2 * m + 1) = -(m + 1)) ∧
      ∀ m, mean (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1)) (2 * m) = 0 ∧
        1 / 2 < mean (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1)) (2 * m + 1)) ∧
    ((∀ n, partialSum (fun _ : ℕ => (1 : ℝ)) n = n + 1) ∧
      Tendsto (mean fun _ : ℕ => (1 : ℝ)) atTop atTop) ∧
    (HasSum (fun n : ℕ => (-1 / 2 : ℝ) ^ n) (2 / 3) ∧
      Tendsto (mean fun n : ℕ => (-1 / 2 : ℝ) ^ n) atTop (𝓝 (2 / 3))) := by
  have ones : ∀ n, partialSum (fun _ : ℕ => (1 : ℝ)) n = n + 1 := fun n => by simp [partialSum]
  have onesMean : Tendsto (mean fun _ : ℕ => (1 : ℝ)) atTop atTop := by
    have total : ∀ n : ℕ, ∑ i ∈ range n, partialSum (fun _ : ℕ => (1 : ℝ)) i = n * (n + 1) / 2 :=
      fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [sum_range_succ, ih, ones]; push_cast; ring
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const two_pos)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mean, total, le_div_iff₀ h0]
    nlinarith
  have value : HasSum (fun n : ℕ => (-1 / 2 : ℝ) ^ n) (2 / 3) := by
    have h := hasSum_geometric_of_abs_lt_one (r := (-1 / 2 : ℝ))
      (by rw [abs_lt]; constructor <;> norm_num)
    norm_num at h ⊢
    exact h
  have kept : Tendsto (mean fun n : ℕ => (-1 / 2 : ℝ) ^ n) atTop (𝓝 (2 / 3)) := by
    obtain ⟨A, _, hA, -, keep⟩ := Claim5.certificate ℝ
    exact (hA _ _).1 (keep _ _ ((tendsto_add_atTop_iff_nat 1).2 value.tendsto_sum_nat)).1
  refine ⟨⟨⟨_, lamp_mean⟩, Arche.Lessons.Tauberian.FalseConverse.witness.2.2, fun ⟨l, h⟩ =>
      not_tendsto_nhds_of_tendsto_atTop onesMean l h, ⟨_, kept⟩⟩,
    ⟨fun m => ⟨?_, ?_⟩, lamp_mean⟩, ⟨Arche.Lessons.Tauberian.FalseConverse.pair, fun m =>
      ⟨Arche.Lessons.Tauberian.FalseConverse.evenAvg m, ?_⟩⟩, ⟨ones, onesMean⟩, value, kept⟩
  · rw [lamp_sums, pow_mul]; norm_num
  · rw [lamp_sums, pow_succ, pow_mul]; norm_num
  · refine lt_of_lt_of_eq ?_ (Arche.Lessons.Tauberian.FalseConverse.oddAvg m).symm
    rw [div_lt_div_iff₀ two_pos (by positivity)]
    linarith

/-- Drill `dev.ana.tauberian.methods.doubling-for-ever/negative-from-positive`: no. The averages are
numbered in any way (`i` in `ι`, with the limit along any filter `L`), and each may use endlessly many
partial sums, if the weighted sum has a value. Every such average is at least `1`, every limit of them is
at least `1`, and so the limit is not `-1`. -/
theorem negative_from_positive {a : ℕ → ℝ} (hs : ∀ k, 1 ≤ partialSum a k) :
    (∀ w : ℕ → ℝ, (∀ k, 0 ≤ w k) → HasSum w 1 → ∀ y, HasSum (fun k => w k * partialSum a k) y →
      1 ≤ y) ∧
    ∀ {ι : Type*} (L : Filter ι) [L.NeBot] (w : ι → ℕ → ℝ) (y : ι → ℝ), (∀ i k, 0 ≤ w i k) →
      (∀ i, HasSum (w i) 1) → (∀ i, HasSum (fun k => w i k * partialSum a k) (y i)) →
      (∀ l, Tendsto y L (𝓝 l) → 1 ≤ l) ∧ ¬ Tendsto y L (𝓝 (-1)) := by
  have one : ∀ w : ℕ → ℝ, (∀ k, 0 ≤ w k) → HasSum w 1 →
      ∀ y, HasSum (fun k => w k * partialSum a k) y → 1 ≤ y := fun w h0 h1 y hy =>
    hasSum_le (fun k => le_mul_of_one_le_right (h0 k) (hs k)) h1 hy
  refine ⟨one, fun L _ w y h0 h1 hy => ?_⟩
  have lim : ∀ l, Tendsto y L (𝓝 l) → 1 ≤ l := fun l h =>
    ge_of_tendsto' h fun i => one (w i) (h0 i) (h1 i) (y i) (hy i)
  exact ⟨lim, fun h => by linarith [lim _ h]⟩

end Arche.Drills.Items.DoublingForEver
