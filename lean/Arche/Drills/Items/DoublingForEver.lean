import Arche.Developments.DoublingForEver.Claim1
import Arche.Developments.DoublingForEver.Claim4
import Arche.Developments.DoublingForEver.Claim5
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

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

/-- If the sum of the first `n` partial sums stays within a fixed distance of `n * c`, the averages go
to `c`. -/
theorem mean_of_bounded {K : Type*} [RCLike K] {a : ℕ → K} {c : K} {C : ℝ}
    (h : ∀ n : ℕ, ‖∑ i ∈ range n, partialSum a i - n * c‖ ≤ C) : Tendsto (mean a) atTop (𝓝 c) := by
  have small : Tendsto (fun n : ℕ => (∑ i ∈ range n, partialSum a i - n * c) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat C)
    rw [norm_div, RCLike.norm_natCast]
    exact div_le_div_of_nonneg_right (h n) n.cast_nonneg
  have := small.add_const c
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [mean]
  field_simp
  ring

/-- `1 + 0 + 1 + 0 + ⋯`. -/
def everySecond (K : Type*) [Field K] (n : ℕ) : K := if n % 2 = 0 then 1 else 0

/-- `1 - 1 - 1 + 1 + 1 - 1 - 1 + 1 + ⋯`. -/
def twoAndTwo (K : Type*) [Field K] (n : ℕ) : K := if n % 4 = 0 ∨ n % 4 = 3 then 1 else -1

/-- The partial sums of `1 - 1 - 1 + 1 + ⋯` are `1, 0, -1, 0, …`. -/
theorem twoAndTwo_sums {K : Type*} [RCLike K] (n : ℕ) :
    partialSum (twoAndTwo K) n = if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0 := by
  induction n with
  | zero => simp [partialSum, twoAndTwo]
  | succ n ih =>
    rw [partialSum, sum_range_succ, ← partialSum, ih, twoAndTwo]
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h, Nat.add_mod]

/-- The averages of `1, 0, -1, 0, …` go to `0`. -/
theorem twoAndTwo_mean {K : Type*} [RCLike K] : Tendsto (mean (twoAndTwo K)) atTop (𝓝 0) := by
  have total : ∀ n : ℕ, ∑ i ∈ range n, partialSum (twoAndTwo K) i =
      if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, twoAndTwo_sums]
      have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h, Nat.add_mod]
  refine mean_of_bounded (C := 1) fun n => ?_
  rw [total, mul_zero, sub_zero]
  split_ifs <;> simp

/-- Drill `dev.ana.tauberian.methods.doubling-for-ever/no-number-at-all`. No method gives a number to
`1 + 0 + 1 + 0 + ⋯` or to `1 + 3 + 5 + 7 + ⋯`. The other two get one: `1 + 3 + 9 + ⋯` gets `-1/2` from a
method that knows only the multiples of this series, with finitely many terms changed, and
`1 - 1 - 1 + 1 + ⋯` gets `0` from the method of averages. -/
theorem no_number_at_all :
    (∀ {K : Type*} [Field K] [CharZero K] (M : Method K),
      (¬ ∃ s, M.Gives (everySecond K) s) ∧ ¬ ∃ s, M.Gives (fun n => 2 * (n : K) + 1) s) ∧
    (∀ {K : Type*} [Field K] [CharZero K], ∃ B : Method K,
      (∀ a, a ∈ B.V ↔ ∃ c : K, ∀ᶠ n : ℕ in atTop, a n = c * 3 ^ n) ∧
      B.Gives (fun n : ℕ => 3 ^ n) (-1 / 2)) ∧
    ∀ (K : Type) [RCLike K], ∃ A : Method K,
      (∀ a s, A.Gives a s ↔ Tendsto (mean a) atTop (𝓝 s)) ∧
      A.Gives (twoAndTwo K) 0 ∧
      ∀ m, partialSum (twoAndTwo K) (4 * m) = 1 ∧ partialSum (twoAndTwo K) (4 * m + 1) = 0 ∧
        partialSum (twoAndTwo K) (4 * m + 2) = -1 ∧ partialSum (twoAndTwo K) (4 * m + 3) = 0 := by
  refine ⟨fun {K} _ _ M => ⟨fun ⟨_, h, _⟩ => ?_, fun ⟨_, h, _⟩ => ?_⟩, fun {K} _ _ => ?_,
    fun K _ => ?_⟩
  · -- `0 + 1 + 0 + 1 + ⋯` is the series without its first term, and also the series with a `0` in front
    have h' := (M.shift_mem _).1 h
    have e1 := M.map_eq _ h
    have e2 := M.first_term h' h <| by
      funext n
      simp only [shift, everySecond, Nat.add_assoc, Nat.add_mod_right, Nat.reduceAdd]
    rw [e2] at e1
    simp [shift, everySecond] at e1
  · -- with a `0` in front, subtracted: `1 + 2 + 2 + 2 + ⋯`; then without the first term, and halved
    have h0 : (fun n : ℕ => if n = 0 then 0 else 2 * (n : K) - 1) ∈ M.V := by
      refine (M.shift_mem _).2 ?_
      convert h using 1
      funext n
      simp only [shift, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      push_cast; ring
    have h2 := M.V.smul_mem (1 / 2) ((M.shift_mem _).1 (M.V.sub_mem h h0))
    refine M.ones_notMem ?_
    convert h2 using 1
    funext n
    simp only [shift, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ite_false]
    push_cast; ring
  · have mem : (fun n : ℕ => (3 : K) ^ n) ∈ (Method.recurrence (3 : K) 0 (by norm_num)).V :=
      .of_forall fun n => by ring
    refine ⟨.recurrence 3 0 (by norm_num), fun a => ?_, mem, ?_⟩
    · rw [Method.mem_recurrence]
      constructor
      · intro h
        obtain ⟨N, hN⟩ := eventually_atTop.1 h
        refine ⟨a (N + 1) / 3 ^ (N + 1), eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩⟩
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
  · obtain ⟨A, -, hA, -, -⟩ := Claim5.certificate K
    refine ⟨A, hA, (hA _ _).2 twoAndTwo_mean, fun m => ?_⟩
    simp [twoAndTwo_sums, Nat.add_mod]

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

/-- `1 + 0 - 1 + 1 + 0 - 1 + ⋯`. -/
def threeSteps (n : ℕ) : ℝ := if n % 3 = 0 then 1 else if n % 3 = 1 then 0 else -1

/-- `1 - 1 + 2 - 2 + 3 - 3 + ⋯`. -/
def upAndBack (n : ℕ) : ℝ := (-1) ^ n * ((n / 2 : ℕ) + 1)

/-- `1 - 3 + 5 - 7 + ⋯`. -/
def oddNumbers (n : ℕ) : ℝ := (-1) ^ n * (2 * n + 1)

/-- `1 - 2 + 2 - 2 + 2 - ⋯`. -/
def oneThenTwos (n : ℕ) : ℝ := if n = 0 then 1 else (-1) ^ n * 2

/-- Every number is `2 m` or `2 m + 1`. -/
theorem even_odd {P : ℕ → Prop} (h : ∀ m, P (2 * m) ∧ P (2 * m + 1)) (n : ℕ) : P n := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  exacts [(h m).1, (h m).2]

/-- Drill `dev.ana.tauberian.methods.doubling-for-ever/averages-find`. The averages of the partial sums
have a limit for the first and the last series, `2/3` and `0`, and none for the two in the middle. For
`1 - 1 + 2 - 2 + ⋯` they pass every bound. For `1 - 3 + 5 - 7 + ⋯` the average of an even number of
partial sums is `-1/2`, and of an odd number more than `1/2`. -/
theorem averages_find :
    ((∃ l, Tendsto (mean threeSteps) atTop (𝓝 l)) ∧ (¬ ∃ l, Tendsto (mean upAndBack) atTop (𝓝 l)) ∧
      (¬ ∃ l, Tendsto (mean oddNumbers) atTop (𝓝 l)) ∧
      ∃ l, Tendsto (mean oneThenTwos) atTop (𝓝 l)) ∧
    -- `1, 1, 0, 1, 1, 0, …`
    ((∀ n, partialSum threeSteps n = if n % 3 = 2 then 0 else 1) ∧
      Tendsto (mean threeSteps) atTop (𝓝 (2 / 3))) ∧
    -- `1, 0, 2, 0, 3, 0, …`
    ((∀ m, partialSum upAndBack (2 * m) = m + 1 ∧ partialSum upAndBack (2 * m + 1) = 0) ∧
      Tendsto (mean upAndBack) atTop atTop) ∧
    -- `1, -2, 3, -4, …`
    ((∀ n, partialSum oddNumbers n = (-1) ^ n * (n + 1)) ∧
      ∀ m, (1 ≤ m → mean oddNumbers (2 * m) = -1 / 2) ∧ 1 / 2 < mean oddNumbers (2 * m + 1)) ∧
    -- `1, -1, 1, -1, …`
    ((∀ n, partialSum oneThenTwos n = (-1) ^ n) ∧ Tendsto (mean oneThenTwos) atTop (𝓝 0)) := by
  have next : ∀ (a : ℕ → ℝ) n, partialSum a (n + 1) = partialSum a n + a (n + 1) := fun a n =>
    sum_range_succ _ _
  -- the first series
  have s1 : ∀ n, partialSum threeSteps n = if n % 3 = 2 then 0 else 1 := fun n => by
    induction n with
    | zero => simp [partialSum, threeSteps]
    | succ n ih =>
      rw [next, ih, threeSteps]
      have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases this with h | h | h <;> simp [h, Nat.add_mod]
  have t1 : ∀ n : ℕ, ∑ i ∈ range n, partialSum threeSteps i - n * (2 / 3) =
      if n % 3 = 0 then 0 else if n % 3 = 1 then 1 / 3 else 2 / 3 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, s1]
      have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases this with h | h | h <;> simp [h, Nat.add_mod] at ih ⊢ <;> linarith
  have m1 : Tendsto (mean threeSteps) atTop (𝓝 (2 / 3)) := mean_of_bounded (C := 1) fun n => by
    rw [t1]; split_ifs <;> norm_num
  -- the second
  have s2 : ∀ m, partialSum upAndBack (2 * m) = m + 1 ∧ partialSum upAndBack (2 * m + 1) = 0 := by
    have odd : ∀ m, upAndBack (2 * m + 1) = -(m + 1) := fun m => by
      rw [upAndBack, show (2 * m + 1) / 2 = m by omega, pow_succ, pow_mul]; norm_num
    have even : ∀ m, upAndBack (2 * m) = m + 1 := fun m => by
      rw [upAndBack, show 2 * m / 2 = m by omega, pow_mul]; norm_num
    intro m
    induction m with
    | zero => rw [next, odd]; simp [partialSum, upAndBack]
    | succ m ih =>
      have e : partialSum upAndBack (2 * (m + 1)) = (m + 1 : ℕ) + 1 := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, next, ih.2,
          show 2 * m + 1 + 1 = 2 * (m + 1) by ring, even, zero_add]
      exact ⟨e, by rw [next, e, odd]; ring⟩
  have t2 : ∀ m : ℕ, ∑ i ∈ range (2 * m), partialSum upAndBack i = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, (s2 m).1,
        (s2 m).2]
      push_cast; ring
  have m2 : Tendsto (mean upAndBack) atTop atTop := by
    have total : ∀ n : ℕ, (n : ℝ) * n / 8 ≤ ∑ i ∈ range n, partialSum upAndBack i :=
      even_odd fun m => by
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        rw [sum_range_succ, t2, (s2 m).1]
        push_cast
        constructor <;> nlinarith
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 8))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mean, le_div_iff₀ h0]
    linarith [total n]
  -- the third
  have s3 : ∀ n, partialSum oddNumbers n = (-1) ^ n * (n + 1) := fun n => by
    induction n with
    | zero => simp [partialSum, oddNumbers]
    | succ n ih => rw [next, ih, oddNumbers]; push_cast; ring
  have t3 : ∀ m : ℕ, ∑ i ∈ range (2 * m), partialSum oddNumbers i = -m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, s3, s3,
        pow_succ, pow_mul]
      push_cast; norm_num; ring
  have m3 : ∀ m, (1 ≤ m → mean oddNumbers (2 * m) = -1 / 2) ∧
      1 / 2 < mean oddNumbers (2 * m + 1) := fun m => by
    constructor
    · intro hm
      have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [mean, t3]; push_cast; field_simp
    · rw [mean, sum_range_succ, t3, s3, pow_mul]
      push_cast
      rw [div_lt_div_iff₀ two_pos (by positivity)]
      norm_num
      linarith
  -- the fourth
  have s4 : ∀ n, partialSum oneThenTwos n = (-1) ^ n := fun n => by
    induction n with
    | zero => simp [partialSum, oneThenTwos]
    | succ n ih => rw [next, ih, oneThenTwos, ite_eq_right n.succ_ne_zero]; ring
  have m4 : Tendsto (mean oneThenTwos) atTop (𝓝 0) := mean_of_bounded (C := 1) fun n => by
    have : ∑ i ∈ range n, partialSum oneThenTwos i = (1 - (-1) ^ n) / 2 := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, s4]; ring
    rw [this]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num
  refine ⟨⟨⟨_, m1⟩, fun ⟨l, h⟩ => not_tendsto_nhds_of_tendsto_atTop m2 l h, fun ⟨l, h⟩ => ?_,
    ⟨_, m4⟩⟩, ⟨s1, m1⟩, ⟨s2, m2⟩, ⟨s3, m3⟩, s4, m4⟩
  have twice : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * m)) tendsto_id
  have low : l ≤ -1 / 2 := le_of_tendsto (h.comp twice)
    ((eventually_ge_atTop 1).mono fun m hm => ((m3 m).1 hm).le)
  have high : 1 / 2 ≤ l := ge_of_tendsto' (h.comp (tendsto_add_atTop_nat 1 |>.comp twice))
    fun m => (m3 m).2.le
  linarith

/-- The table with the weights `w n k` turns every convergent sequence into one with the same limit. -/
def TableKeeps (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ (x : ℕ → ℝ) (l : ℝ), Tendsto x atTop (𝓝 l) →
    (∀ n, Summable fun k => w n k * x k) ∧ Tendsto (fun n => ∑' k, w n k * x k) atTop (𝓝 l)

/-- The table of `y n = 2 * x (2 n) - x (2 n + 1)`. -/
def leap (n k : ℕ) : ℝ := if k = 2 * n then 2 else if k = 2 * n + 1 then -1 else 0

/-- Drill `dev.ana.tauberian.methods.doubling-for-ever/out-of-the-interval`: no, the limit need not lie
between `0` and `1`. The table `leap` and the sequence `1, 0, 1, 0, …` show it, as in the explanation. If
no weight is negative, the limit does lie between `0` and `1`. -/
theorem out_of_the_interval :
    (¬ ∀ (w : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) (l : ℝ), TableKeeps w → (∀ k, 0 ≤ x k ∧ x k ≤ 1) →
      (¬ ∃ c, Tendsto x atTop (𝓝 c)) → (∀ n, HasSum (fun k => w n k * x k) (y n)) →
      Tendsto y atTop (𝓝 l) → 0 ≤ l ∧ l ≤ 1) ∧
    -- the example: what the table makes, its weights, and that it keeps every limit
    ((∀ (x : ℕ → ℝ) n, HasSum (fun k => leap n k * x k) (2 * x (2 * n) - x (2 * n + 1))) ∧
      (∀ n, HasSum (leap n) 1 ∧ HasSum (fun k => |leap n k|) 3) ∧
      (∀ k, Tendsto (fun n => leap n k) atTop (𝓝 0)) ∧ TableKeeps leap ∧
      (¬ ∃ c, Tendsto (everySecond ℝ) atTop (𝓝 c)) ∧
      ∀ n, 2 * everySecond ℝ (2 * n) - everySecond ℝ (2 * n + 1) = 2) ∧
    -- without negative weights the answer is yes
    ∀ (w : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) (l : ℝ), TableKeeps w → (∀ n k, 0 ≤ w n k) →
      (∀ k, 0 ≤ x k ∧ x k ≤ 1) → (∀ n, HasSum (fun k => w n k * x k) (y n)) →
      Tendsto y atTop (𝓝 l) → 0 ≤ l ∧ l ≤ 1 := by
  have makes : ∀ (x : ℕ → ℝ) n,
      HasSum (fun k => leap n k * x k) (2 * x (2 * n) - x (2 * n + 1)) := fun x n => by
    have h : HasSum (fun k => leap n k * x k) (∑ k ∈ {2 * n, 2 * n + 1}, leap n k * x k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by
        simp only [mem_insert, mem_singleton, not_or] at hk
        simp [leap, hk.1, hk.2]
    rw [sum_pair (by omega)] at h
    convert h using 1
    simp [leap]
    ring
  have one : ∀ n, HasSum (leap n) 1 := fun n => by
    have := makes (fun _ => 1) n
    norm_num at this
    exact this
  have sizes : ∀ n, HasSum (fun k => |leap n k|) 3 := fun n => by
    -- the size of a weight is the weight times `1` or `-1`
    have := makes (fun k => if k % 2 = 0 then 1 else -1) n
    convert this using 1
    · funext k
      unfold leap
      split_ifs <;> first | omega | norm_num
    · norm_num [Nat.add_mod]
  have fades : ∀ k, Tendsto (fun n => leap n k) atTop (𝓝 0) := fun k => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [leap, ite_eq_right (by omega), ite_eq_right (by omega)]
  have keep : TableKeeps leap := fun x l hx => ⟨fun n => (makes x n).summable,
    Claim4.keeps (M := 3) fades (by simp only [(one _).tsum_eq]; exact tendsto_const_nhds)
      (fun n => ⟨(sizes n).summable, (sizes n).tsum_eq.le⟩) hx⟩
  have two : ∀ n, 2 * everySecond ℝ (2 * n) - everySecond ℝ (2 * n + 1) = 2 := fun n => by
    simp [everySecond, Nat.add_mod]
  have swings : ¬ ∃ c, Tendsto (everySecond ℝ) atTop (𝓝 c) := fun ⟨c, h⟩ => by
    have h' := (tendsto_add_atTop_iff_nat 1).2 h
    -- two neighbours add up to `1`, and their product is `0`
    have a : c + c = 1 := tendsto_nhds_unique (h.add h') <| tendsto_const_nhds.congr fun n => by
      rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [everySecond, e, Nat.add_mod]
    have b : c * c = 0 := tendsto_nhds_unique (h.mul h') <| tendsto_const_nhds.congr fun n => by
      rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [everySecond, e, Nat.add_mod]
    nlinarith
  refine ⟨fun H => ?_, ⟨makes, fun n => ⟨one n, sizes n⟩, fades, keep, swings, two⟩,
    fun w x y l hw w0 hx hy hl => ?_⟩
  · have := (H leap (everySecond ℝ) (fun _ => 2) 2 keep
      (fun k => by unfold everySecond; split_ifs <;> norm_num) swings
      (fun n => by have := makes (everySecond ℝ) n; rwa [two] at this) tendsto_const_nhds).2
    norm_num at this
  · -- the sums of the rows go to `1`, because the table keeps the limit of `1, 1, 1, …`
    obtain ⟨s, t⟩ := hw (fun _ => 1) 1 tendsto_const_nhds
    exact ⟨ge_of_tendsto' hl fun n => (hy n).nonneg fun k => mul_nonneg (w0 n k) (hx k).1,
      le_of_tendsto_of_tendsto' hl t fun n =>
        hasSum_le (fun k => mul_le_mul_of_nonneg_left (hx k).2 (w0 n k)) (hy n) (s n).hasSum⟩

end Arche.Drills.Items.DoublingForEver
