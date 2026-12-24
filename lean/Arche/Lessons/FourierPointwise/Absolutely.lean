import Mathlib
import Arche.Lessons.FourierSeries.Parseval
import Arche.Lessons.FourierSeries.Smooth
import Arche.Lessons.FourierPointwise.Shared

open MeasureTheory Filter Topology ComplexConjugate
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierPointwise.Absolutely
open Arche.Lessons.FourierSeries.Bessel Arche.Lessons.FourierSeries.Fejer
open Shared (wave coeff S)

/-- A continuous periodic function as a function on the circle. -/
def lift {f : ℝ → ℂ} (per : Function.Periodic f 1) (hf : Continuous f) : F where
  toFun := per.lift
  continuous_toFun := by
    exact continuous_quot_lift _ hf

lemma lift_coe {f : ℝ → ℂ} (per : Function.Periodic f 1) (hf : Continuous f) (x : ℝ) :
    lift per hf (x : T) = f x := rfl

lemma e_coe (n : ℤ) (x : ℝ) : e n (x : T) = wave n x := Shared.wave_fourier n x

lemma coeff_lift {f : ℝ → ℂ} (per : Function.Periodic f 1) (hf : Continuous f) (n : ℤ) :
    a (lift per hf) n = coeff f n := (Shared.bridge _ n).symm

/-- Absolute convergence gives uniform convergence of the partial sums. -/
lemma uniform {f : ℝ → ℂ} (per : Function.Periodic f 1) (hf : Continuous f)
    (h : Summable fun n => ‖coeff f n‖) : TendstoUniformly (S f) f atTop := by
  have := FourierSeries.Smooth.symmetric (lift per hf)
    (by simpa only [← coeff_lift per hf] using h)
  rw [ContinuousMap.tendsto_iff_tendstoUniformly] at this
  intro V hV
  filter_upwards [this V hV] with N h x
  convert h (x : T) using 2
  · exact (lift_coe per hf x).symm
  simp only [S, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← coeff_lift per hf, ← e_coe]

/-- The difference of two translates. -/
def G (f : F) (h : ℝ) : F where
  toFun x := f (x + (h : T)) - f (x - (h : T))
  continuous_toFun := by fun_prop

lemma translate (f : F) (h : T) (n : ℤ) :
    (∫ x, e (-n) x * f (x + h) ∂μ) = e n h * a f n := by
  rw [← integral_sub_right_eq_self _ h]
  simp only [sub_add_cancel, a, AddCircle.fourierCoeff, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [charSub, neg_neg]
  unfold e; ring

/-- Step 1: `ĝ(n) = 2i sin(2πnh) f̂(n)`. -/
lemma coeffG (f : F) (h : ℝ) (n : ℤ) :
    a (G f h) n = 2 * Complex.I * Real.sin (2 * π * n * h) * a f n := by
  have h1 := translate f h n
  have h2 := translate f (-(h : T)) n
  have : a (G f h) n = (e n (h : T) - e n (-(h : T))) * a f n := by
    rw [sub_mul, ← h1, ← h2, ← integral_sub (integ (by fun_prop)) (integ (by fun_prop))]
    simp only [a, AddCircle.fourierCoeff, smul_eq_mul, G, ContinuousMap.coe_mk, mul_sub,
      ← sub_eq_add_neg]
  rw [this, ← AddCircle.coe_neg, e_coe, e_coe]
  congr 1
  rw [wave, wave, show (2 * π * Complex.I * n * (h : ℝ) : ℂ) = ((2 * π * n * h : ℝ) : ℂ) * Complex.I
    by push_cast; ring, show (2 * π * Complex.I * n * ((-h : ℝ) : ℂ) : ℂ)
      = ((-(2 * π * n * h) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- The frequencies with `2^k ≤ |n| < 2^(k+1)`; this is `B_m` for `m = k+1`. -/
def B (k : ℕ) : Finset ℤ := Finset.Ico (2 ^ k) (2 ^ (k+1)) ∪ Finset.Ioc (-2 ^ (k+1)) (-2 ^ k)

lemma mem_B {k : ℕ} {n : ℤ} : n ∈ B k ↔ 2 ^ k ≤ |n| ∧ |n| < 2 ^ (k+1) := by
  have : (0 : ℤ) < 2 ^ k := by positivity
  simp only [B, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
  rcases abs_cases n with h | h <;> omega

lemma disjoint_B {s : Set ℕ} : s.PairwiseDisjoint B := by
  have key (i j : ℕ) (h : i < j) : Disjoint (B i) (B j) := by
    rw [Finset.disjoint_left]
    intro n hi hj
    have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show i + 1 ≤ j from h)
    exact absurd ((mem_B.mp hj).1.trans_lt (mem_B.mp hi).2) (not_lt.mpr this)
  intro i _ j _ h
  exact h.lt_or_gt.elim (key i j) fun h => (key j i h).symm

lemma card_B (k : ℕ) : (B k).card ≤ 2 ^ (k+1) := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [Int.card_Ico, Int.card_Ioc]
  have : (0 : ℤ) < 2 ^ k := by positivity
  zify
  rw [Int.toNat_of_nonneg (by rw [pow_succ]; omega), Int.toNat_of_nonneg (by rw [pow_succ]; omega)]
  rw [pow_succ]; omega

lemma sine {k : ℕ} {n : ℤ} (hn : n ∈ B k) :
    2 ≤ 4 * Real.sin (2 * π * n * (2 ^ (k+3))⁻¹) ^ 2 := by
  obtain ⟨h1, h2⟩ := mem_B.mp hn
  have h1' : (2 : ℝ) ^ k ≤ |(n : ℝ)| := by exact_mod_cast h1
  have h2' : |(n : ℝ)| < (2 : ℝ) ^ (k+1) := by exact_mod_cast h2
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hπ := Real.pi_pos
  set θ := 2 * π * |(n : ℝ)| * (2 ^ (k+3))⁻¹ with hθ
  have e1 : Real.sin (2 * π * n * (2 ^ (k+3))⁻¹) ^ 2 = Real.sin θ ^ 2 := by
    rcases abs_cases (n : ℝ) with h | h
    · rw [hθ, h.1]
    · rw [hθ, h.1, show 2 * π * -(n : ℝ) * (2 ^ (k+3))⁻¹ = -(2 * π * n * (2 ^ (k+3))⁻¹) by ring,
        Real.sin_neg, neg_sq]
  have l : π / 4 ≤ θ := by
    rw [hθ, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_add]
    nlinarith
  have u : θ ≤ π / 2 := by
    rw [hθ, ← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_add]
    rw [pow_succ] at h2'
    nlinarith
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) u l
  rw [Real.sin_pi_div_four] at this
  rw [e1]
  have h3 := pow_le_pow_left₀ (by positivity) this 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at h3
  linarith

/-- Step 1. The mean square of the difference of translates bounds one block. -/
lemma block (f : F) {L α : ℝ}
    (hL : ∀ x y : ℝ, ‖f (x : T) - f (y : T)‖ ≤ L * |x - y| ^ α) (k : ℕ) :
    2 * ∑ n ∈ B k, ‖a f n‖ ^ 2 ≤ (L * ((2 : ℝ) ^ (k+2))⁻¹ ^ α) ^ 2 := by
  set h : ℝ := (2 ^ (k+3))⁻¹ with hh
  have hh2 : |2 * h| = ((2 : ℝ) ^ (k+2))⁻¹ := by
    rw [abs_of_pos (by positivity), hh, pow_succ _ (k+2)]; field_simp
  have small (t : T) : ‖G f h t‖ ^ 2 ≤ (L * ((2 : ℝ) ^ (k+2))⁻¹ ^ α) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    have := hL (x + h) (x - h)
    rw [show x + h - (x - h) = 2 * h by ring, hh2] at this
    exact this
  have par := (FourierSeries.Parseval.byBest (G f h) (G f h)).1
  have int : (∫ x, ‖G f h x‖ ^ 2 ∂μ) ≤ (L * ((2 : ℝ) ^ (k+2))⁻¹ ^ α) ^ 2 := by
    refine (integral_mono (integ (by fun_prop)) (integrable_const _) small).trans ?_
    simp
  refine le_trans ?_ ((sum_le_hasSum (B k) (fun _ _ => sq_nonneg _) par).trans int)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [coeffG, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have := sine hn
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, mul_one, mul_pow,
    Real.norm_eq_abs, sq_abs]
  linarith

/-- Step 2. Cauchy–Schwarz in one block. -/
lemma blockSum (f : F) {L α : ℝ} (hα : 1 / 2 < α) (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, ‖f (x : T) - f (y : T)‖ ≤ L * |x - y| ^ α) (k : ℕ) :
    ∑ n ∈ B k, ‖a f n‖ ≤ L * ((2 : ℝ) ^ (1/2 - α)) ^ (k+1) := by
  have b := block f hL k
  have cs := sq_sum_le_card_mul_sum_sq (s := B k) (f := fun n => ‖a f n‖)
  have card : ((B k).card : ℝ) ≤ 2 ^ (k+1) := by exact_mod_cast card_B k
  have mono : ((2 : ℝ) ^ (k+2))⁻¹ ^ α ≤ ((2 : ℝ) ^ (k+1))⁻¹ ^ α := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have key : ((2 : ℝ) ^ (1/2 - α)) ^ (k+1) ^ 1 = ((2:ℝ) ^ (k+1)) ^ (1/2 : ℝ) * ((2 : ℝ) ^ (k+1))⁻¹ ^ α := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  rw [pow_one] at key
  have hs : (((2:ℝ) ^ (k+1)) ^ (1/2 : ℝ)) ^ 2 = 2 ^ (k+1) := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  have m2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left mono hL0) 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [key]
  set X := L * ((2 : ℝ) ^ (k+1))⁻¹ ^ α
  calc _ ≤ _ := cs
    _ ≤ 2 ^ (k+1) * ∑ n ∈ B k, ‖a f n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right card (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ 2 ^ (k+1) * X ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 0 ≤ ∑ n ∈ B k, ‖a f n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    _ = (((2:ℝ) ^ (k+1)) ^ (1/2 : ℝ)) ^ 2 * X ^ 2 := by rw [hs]
    _ = _ := by simp only [X]; ring

/-- Step 2. All blocks together. -/
lemma summable (f : F) {L α : ℝ} (hα : 1 / 2 < α) (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, ‖f (x : T) - f (y : T)‖ ≤ L * |x - y| ^ α) :
    Summable fun n => ‖a f n‖ := by
  set r := (2 : ℝ) ^ (1/2 - α) with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have geo : Summable fun k : ℕ => L * r ^ (k+1) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one r0 r1)).mul_left L
  refine summable_of_sum_le (c := ‖a f 0‖ + ∑' k : ℕ, L * r ^ (k+1)) (fun _ => norm_nonneg _) fun s => ?_
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ n ∈ s, n.natAbs < K :=
    ⟨s.sup Int.natAbs + 1, fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hn)⟩
  have sub : s ⊆ {0} ∪ (Finset.range K).biUnion B := by
    intro n hn
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
    by_cases h0 : n = 0
    · exact Or.inl h0
    right
    have hp : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
    refine ⟨Nat.log 2 n.natAbs, Finset.mem_range.mpr ((Nat.log_le_self _ _).trans_lt (hK n hn)), mem_B.mpr ?_⟩
    rw [Int.abs_eq_natAbs]
    exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 hp,
      by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) _⟩
  calc _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => norm_nonneg _
    _ ≤ ‖a f 0‖ + ∑ n ∈ (Finset.range K).biUnion B, ‖a f n‖ := by
      rw [← Finset.sum_singleton (fun n => ‖a f n‖) 0]
      have := Finset.sum_union_inter (s₁ := {0}) (s₂ := (Finset.range K).biUnion B) (f := fun n => ‖a f n‖)
      have h2 : 0 ≤ ∑ n ∈ {0} ∩ (Finset.range K).biUnion B, ‖a f n‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    _ ≤ ‖a f 0‖ + ∑ k ∈ Finset.range K, ∑ n ∈ B k, ‖a f n‖ := by
      gcongr
      exact (Finset.sum_biUnion disjoint_B).le
    _ ≤ ‖a f 0‖ + ∑ k ∈ Finset.range K, L * r ^ (k+1) := by
      gcongr with k _
      exact blockSum f hα hL0 hL k
    _ ≤ _ := by
      gcongr
      exact geo.sum_le_tsum _ fun _ _ => by positivity

/-- ana.fourier-pointwise.absolutely.proof. Bernstein's theorem: a Hölder condition with an
exponent greater than one half makes the coefficients absolutely summable, and the partial sums
converge uniformly. -/
theorem absolutely {f : ℝ → ℂ} (per : Function.Periodic f 1) {L α : ℝ} (hα : 1 / 2 < α)
    (hL : ∀ x y : ℝ, ‖f x - f y‖ ≤ L * |x - y| ^ α) :
    (Summable fun n : ℤ => ‖coeff f n‖) ∧ TendstoUniformly (S f) f atTop := by
  have hL0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (hL 1 0)
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => hL y x) ?_
    have : Continuous fun y : ℝ => L * |y - x| ^ α :=
      continuous_const.mul ((by fun_prop : Continuous fun y : ℝ => |y - x|).rpow_const
        fun _ => Or.inr (by linarith))
    simpa [Real.zero_rpow (show α ≠ 0 by linarith)] using this.tendsto x
  have s := summable (lift per hf) hα hL0 hL
  simp only [coeff_lift] at s
  exact ⟨s, uniform per hf s⟩

end Arche.Lessons.FourierPointwise.Absolutely
