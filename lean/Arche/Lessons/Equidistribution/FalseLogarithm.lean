import Mathlib
import Arche.Lessons.FourierSeries.FirstDigit
import Arche.Lessons.Equidistribution.Shared
import Arche.Lessons.Equidistribution.Root
open Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Equidistribution.FalseLogarithm
open Arche.Lessons.FourierSeries.Weyl (A share hit)
open Arche.Lessons.FourierSeries.FirstDigit

open scoped Classical in
/-- The share of the integers `1, …, N` whose decimal form begins with `1`. -/
def ones (N : ℕ) : ℝ := (((range N).filter fun k => begins 1 (k+1)).card : ℝ) / N

lemma beginsOne (k : ℕ) : begins 1 (k+1) ↔ 0 ≤ Int.fract (logs k) ∧ Int.fract (logs k) < lg 2 := by
  rw [digit le_rfl (by decide) (by omega)]
  unfold logs lg
  norm_num

/-- An integer begins with `1` exactly if `{log n} < log 2`. -/
lemma onesShare (N : ℕ) : ones N = share logs 0 (lg 2) N := by
  classical
  unfold ones share hit
  rw [sum_boole]
  simp only [beginsOne]

/-- Up to `10^k-1` the share is `1/9`. -/
lemma ninthShare {k : ℕ} (hk : 0 < k) : ones (10^k-1) = 1/9 := by
  have h1 : 1 < 10^k := Nat.one_lt_pow hk.ne' (by decide)
  rw [onesShare]
  change count _ / _ = _
  rw [div_eq_div_iff (by exact_mod_cast (show (10:ℕ)^k-1 ≠ 0 by omega)) (by norm_num),
    Nat.cast_sub (by omega)]
  push_cast
  linarith [ninth k]

/-- Up to `2·10^k-1` the share is more than `1/2`. -/
lemma halfShare (k : ℕ) : 1/2 < ones (2*10^k-1) := by
  have h1 : 0 < 10^k := by positivity
  rw [onesShare]
  change _ < count _ / _
  rw [lt_div_iff₀ (by exact_mod_cast (show (0:ℕ) < 2*10^k-1 by omega)), (blockCount k).1,
    Nat.cast_sub (by omega)]
  push_cast
  have hp : (1 : ℝ) ≤ 10^k := by exact_mod_cast h1
  linarith [ninth k]

/-- The shares do not converge. -/
lemma noLimit : ¬ ∃ l, Tendsto ones atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  have grow : Tendsto (fun k : ℕ => 10^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have t1 : Tendsto (fun k : ℕ => 10^k-1) atTop atTop := (tendsto_sub_atTop_nat 1).comp grow
  have t2 : Tendsto (fun k : ℕ => 2*10^k-1) atTop atTop :=
    tendsto_atTop_mono (fun k => by omega) t1
  have e : l = 1/9 := by
    apply tendsto_nhds_unique (hl.comp t1)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk using (ninthShare hk).symm
  have g : 1/2 ≤ l := ge_of_tendsto (hl.comp t2) (Eventually.of_forall fun k => (halfShare k).le)
  rw [e] at g
  norm_num at g

lemma lgTwo : 0 < lg 2 ∧ lg 2 ≤ 1 := by
  have := bounds (d := 1) le_rfl (by decide)
  norm_num at this
  exact ⟨by simpa [lg] using this.1, by simpa [lg] using this.2⟩

/-- A positive real number begins with the digit `1`. -/
def beginsReal (x : ℝ) : Prop := ∃ m : ℤ, (10:ℝ)^m ≤ x ∧ x < 2*(10:ℝ)^m

lemma realDigit {x : ℝ} (hx : 0 < x) : beginsReal x ↔ Int.fract (lg x) < lg 2 := by
  have eq (m : ℤ) : ((10:ℝ)^m ≤ x ∧ x < 2*(10:ℝ)^m) ↔ m ≤ lg x ∧ lg x < lg 2 + m := by
    have lm : lg ((10:ℝ)^m) = m := by
      rw [lg, ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]
    have p : (0:ℝ) < 10^m := by positivity
    rw [← Real.logb_le_logb ten p hx, ← Real.logb_lt_logb_iff ten hx (by positivity),
      Real.logb_mul (by norm_num) p.ne']
    change lg _ ≤ _ ∧ _ < _ + lg _ ↔ _
    rw [lm]
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨l,r⟩ := (eq m).mp hm
    have f : ⌊lg x⌋ = m := Int.floor_eq_iff.mpr ⟨l, by linarith [lgTwo.2]⟩
    rw [Int.fract, f]
    linarith
  · intro h
    refine ⟨⌊lg x⌋,(eq _).mpr ⟨Int.floor_le _, ?_⟩⟩
    rw [Int.fract] at h
    linarith

open scoped Classical in
/-- Among the powers of `a` the share of those that begin with `1` is `log 2`. -/
theorem powers {a : ℝ} (ha : 0 < a) (hi : Irrational (lg a)) :
    A (fun k : ℕ => lg (a^(k+1))) ∧
    Tendsto (fun N : ℕ => (((range N).filter fun k => beginsReal (a^(k+1))).card : ℝ)/N)
      atTop (𝓝 (lg 2)) := by
  have h : A (fun k : ℕ => lg (a^(k+1))) := by
    convert Shared.rotation hi using 2 with k
    rw [lg, Real.logb_pow]
    push_cast
    rfl
  refine ⟨h,?_⟩
  have t := h 0 (lg 2) le_rfl lgTwo.1 lgTwo.2
  rw [sub_zero] at t
  apply t.congr
  intro N
  unfold share hit
  rw [sum_boole]
  simp only [realDigit (pow_pos ha _), Int.fract_nonneg, true_and]

/-- The logarithmic length of the integers that begin with `1`. -/
def V (N : ℕ) : ℝ := ∑ k ∈ range N, hit 0 (lg 2) (Int.fract (logs k)) *
  (Real.log ((k:ℝ)+2) - Real.log ((k:ℝ)+1))

/-- Inside the block of the integers with `m+1` digits it grows by at most `ln 2`. -/
lemma blockV (m i : ℕ) (hi : i ≤ 9*10^m) : V (10^m-1+i) = V (10^m-1) +
    (Real.log (min ((10:ℝ)^m+i) (2*10^m)) - Real.log (10^m)) := by
  have hp : 0 < 10^m := by positivity
  have hp' : (0:ℝ) < 10^m := by positivity
  induction i with
  | zero => simp [min_eq_left (show (10:ℝ)^m ≤ 2*10^m by linarith)]
  | succ i ih =>
    have e : ((10^m-1+i:ℕ):ℝ) = 10^m-1+i := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [← Nat.add_assoc, V, sum_range_succ, ← V, ih (by omega),
      decade (m := m) (by omega) (by rw [pow_succ]; omega), e]
    push_cast
    split_ifs with h
    · have h' : (10:ℝ)^m+(i+1) ≤ 2*10^m := by
        exact_mod_cast (show 10^m+(i+1) ≤ 2*10^m by omega)
      rw [min_eq_left h', min_eq_left (by linarith)]
      ring_nf
    · have h' : (2:ℝ)*10^m ≤ 10^m+i := by
        exact_mod_cast (show 2*10^m ≤ 10^m+i by omega)
      rw [min_eq_right h', min_eq_right (by linarith)]
      ring

/-- Each full block contributes `ln 2`. -/
lemma fullV (m : ℕ) : V (10^m-1) = m*Real.log 2 := by
  induction m with
  | zero => simp [V]
  | succ m ih =>
    have hp : 0 < 10^m := by positivity
    have hp' : (0:ℝ) < 10^m := by positivity
    rw [show 10^(m+1)-1 = 10^m-1+9*10^m by rw [pow_succ]; omega, blockV m _ le_rfl, ih]
    push_cast
    rw [min_eq_right (by linarith), Real.log_mul (by norm_num) hp'.ne']
    ring

open scoped Classical in
/-- The sum of `1/n` over the `n ≤ N` that begin with `1`. -/
def W (N : ℕ) : ℝ := ∑ k ∈ (range N).filter fun k => begins 1 (k+1), 1/((k:ℝ)+1)

lemma cmpW (N : ℕ) : V N ≤ W N ∧ W N ≤ V N + 1 := by
  classical
  have eW : W N = ∑ k ∈ range N, hit 0 (lg 2) (Int.fract (logs k)) * (1/((k:ℝ)+1)) := by
    rw [W, sum_filter]
    apply sum_congr rfl
    intro k _
    simp only [beginsOne, hit]
    split_ifs <;> simp
  have h01 (t : ℝ) : 0 ≤ hit 0 (lg 2) t ∧ hit 0 (lg 2) t ≤ 1 := by
    unfold hit; split_ifs <;> norm_num
  have lo (k : ℕ) : Real.log ((k:ℝ)+2) - Real.log ((k:ℝ)+1) ≤ 1/((k:ℝ)+1) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have hi (k : ℕ) : 1/((k:ℝ)+1) - (Real.log ((k:ℝ)+2) - Real.log ((k:ℝ)+1)) ≤
      1/((k:ℝ)+1) - 1/((k+1:ℕ)+1:ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/(k+2) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    have e : ((k:ℝ)+1)/(k+2) - 1 = -(1/((k+1:ℕ)+1:ℝ)) := by push_cast; field_simp; ring
    linarith
  rw [eW, V]
  constructor
  · exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (lo k) (h01 _).1
  · rw [← sub_le_iff_le_add', ← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ range N, (1/((k:ℝ)+1) - 1/((k+1:ℕ)+1:ℝ)) := by
          apply sum_le_sum
          intro k _
          rw [← mul_sub]
          exact (mul_le_of_le_one_left (sub_nonneg.mpr (lo k)) (h01 _).2).trans (hi k)
      _ = 1 - 1/((N:ℝ)+1) := by
          rw [sum_range_sub' (fun k : ℕ => 1/((k:ℝ)+1))]; simp
      _ ≤ 1 := by linarith [show 0 ≤ 1/((N:ℝ)+1) by positivity]

/-- With the weights `1/n` the integers behave as expected. -/
theorem weighted : Tendsto (fun N : ℕ => 1/Real.log N * W N) atTop (𝓝 (lg 2)) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have bound (N : ℕ) (hN : 0 < N) : |W N - Real.log N * lg 2| ≤ 1 + 2*Real.log 2 := by
    let m := Nat.log 10 N
    have h1 : 10^m ≤ N := Nat.pow_log_le_self 10 hN.ne'
    have h2 : N < 10^(m+1) := Nat.lt_pow_succ_log_self (by decide) N
    have hp : 0 < 10^m := by positivity
    have hp' : (0:ℝ) < 10^m := by positivity
    have v := blockV m (N-(10^m-1)) (by rw [pow_succ] at h2; omega)
    rw [show 10^m-1+(N-(10^m-1)) = N by omega, fullV] at v
    have c : ((N-(10^m-1):ℕ):ℝ) = N-(10^m-1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have v1 : 0 ≤ Real.log (min ((10:ℝ)^m+((N-(10^m-1):ℕ):ℝ)) (2*10^m)) - Real.log (10^m) := by
      apply sub_nonneg.mpr
      exact Real.log_le_log hp' (le_min (by linarith [show (0:ℝ) ≤ ((N-(10^m-1):ℕ):ℝ) by positivity])
        (by linarith))
    have v2 : Real.log (min ((10:ℝ)^m+((N-(10^m-1):ℕ):ℝ)) (2*10^m)) - Real.log (10^m) ≤
        Real.log 2 := by
      rw [sub_le_iff_le_add, ← Real.log_mul (by norm_num) hp'.ne']
      exact Real.log_le_log (lt_min (by positivity) (by positivity)) (min_le_right _ _)
    have n1 : m*Real.log 10 ≤ Real.log N := by
      rw [← Real.log_pow]
      exact Real.log_le_log hp' (by exact_mod_cast h1)
    have n2 : Real.log N ≤ (m+1)*Real.log 10 := by
      have := Real.log_le_log (by exact_mod_cast hN) (show (N:ℝ) ≤ 10^(m+1) by exact_mod_cast h2.le)
      rw [Real.log_pow] at this
      exact_mod_cast this
    have g : lg 2 * Real.log 10 = Real.log 2 := by
      unfold lg Real.logb; field_simp
    have n1' := mul_le_mul_of_nonneg_right n1 lgTwo.1.le
    have n2' := mul_le_mul_of_nonneg_right n2 lgTwo.1.le
    rw [mul_assoc, mul_comm (Real.log 10), g] at n1' n2'
    have w := cmpW N
    rw [abs_le]
    constructor <;> linarith [w.1,w.2]
  have lt : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun N : ℕ => (1+2*Real.log 2)/Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lt
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
  filter_upwards [lt.eventually_gt_atTop 0, eventually_gt_atTop 0] with N hl hN
  rw [show 1/Real.log N * W N - lg 2 = (W N - Real.log N * lg 2)/Real.log N by field_simp,
    norm_div, Real.norm_of_nonneg hl.le]
  exact div_le_div_of_nonneg_right (bound N hN) hl.le

open scoped Classical in
/-- nt.equidistribution.false-logarithm.witness. The shares `1/9` and more than `1/2` refute the
claim; then the three true statements. Index `k` stands for the integer `k+1`. -/
theorem falseLogarithm :
    (∀ k : ℕ, 0 < k → ones (10^k-1) = 1/9) ∧ (∀ k : ℕ, 1/2 < ones (2*10^k-1)) ∧
    (¬ ∃ l, Tendsto ones atTop (𝓝 l)) ∧ ¬ A (fun k : ℕ => Real.logb 10 ((k:ℝ)+1)) ∧
    (∀ a : ℝ, 0 < a → Irrational (Real.logb 10 a) →
      A (fun k : ℕ => Real.logb 10 (a^(k+1))) ∧
      Tendsto (fun N : ℕ =>
        (((range N).filter fun k => beginsReal (a^(k+1))).card : ℝ)/N)
        atTop (𝓝 (Real.logb 10 2))) ∧
    Tendsto (fun N : ℕ => 1/Real.log N * W N) atTop (𝓝 (Real.logb 10 2)) ∧
    A (fun k : ℕ => √((k:ℝ)+1)) := by
  refine ⟨fun _ => ninthShare,halfShare,noLimit,fun h => noLimit ⟨lg 2, ?_⟩,
    fun _ ha hi => powers ha hi,weighted,Root.root⟩
  have t := h 0 (lg 2) le_rfl lgTwo.1 lgTwo.2
  rw [sub_zero] at t
  exact t.congr fun N => (onesShare N).symm

end Arche.Lessons.Equidistribution.FalseLogarithm
