import Arche.Lessons.Next.N12Independence.Zeta
import Arche.Lessons.Next.N12Chance.NoEqualWeights

/-!
# The greatest common divisor of two random numbers

Two positive integers are drawn independently, each with the weights `n ^ (-s) / ζ(s)` of `Zeta`.
-/

set_option autoImplicit false

noncomputable section
open Finset Filter Topology
open scoped ENNReal
namespace Arche.Lessons.Next.N12Independence.Coprime
open Shared Zeta

variable {s : ℝ} (hs : 1 < s)

/-- Two independent draws: the weight of a pair is the product of the weights. -/
def pair (s : ℝ) (hs : 1 < s) : Space (ℕ+ × ℕ+) where
  w x := (law s hs).w x.1 * (law s hs).w x.2
  total := by
    rw [_root_.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, (law s hs).total, mul_one]
    exact (law s hs).total

/-- Events that look at one number each have the product of the chances. -/
lemma pair_product (A B : Set ℕ+) :
    P (pair s hs) {x | x.1 ∈ A ∧ x.2 ∈ B} = P (law s hs) A * P (law s hs) B := by
  classical
  simp only [P]
  rw [_root_.tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun m => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases a : m ∈ A <;> by_cases b : n ∈ B <;> simp [pair, a, b]

/-- `g ^ (-2 s)` is the square of `g ^ (-s)`. -/
lemma square (g : ℕ) : pw s g * pw s g = pw (2 * s) g := by
  rw [pw, pw, ← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1; push_cast; ring

/-- Step 1. A common divisor. -/
lemma common (g : ℕ+) : P (pair s hs) {x | g ∣ x.1 ∧ g ∣ x.2} = pw (2 * s) g := by
  have := pair_product hs {n | g ∣ n} {n | g ∣ n}
  rwa [multiples, square] at this

/-- The chance that the two numbers have no common divisor except `1`. -/
def coprime (s : ℝ) (hs : 1 < s) : ℝ≥0∞ :=
  P (pair s hs) {x | ∀ d : ℕ+, d ∣ x.1 → d ∣ x.2 → d = 1}

lemma gcd_one (x : ℕ+ × ℕ+) :
    (∀ d : ℕ+, d ∣ x.1 → d ∣ x.2 → d = 1) ↔ PNat.gcd x.1 x.2 = 1 := by
  constructor
  · exact fun h => h _ (PNat.gcd_dvd_left _ _) (PNat.gcd_dvd_right _ _)
  · intro h d a b
    exact PNat.dvd_one_iff d |>.mp (h ▸ PNat.dvd_gcd a b)

lemma gcd_mul (g a b : ℕ+) : PNat.gcd (g * a) (g * b) = g * PNat.gcd a b :=
  PNat.eq (by simp [PNat.gcd_coe, Nat.gcd_mul_left])

/-- The greatest common divisor is `g` exactly if the pair is `(g m', g n')`, where `m'` and `n'`
have no common divisor except `1`. -/
lemma gcd_iff (g : ℕ+) (x : ℕ+ × ℕ+) : PNat.gcd x.1 x.2 = g ↔
    ∃ y : ℕ+ × ℕ+, (∀ d : ℕ+, d ∣ y.1 → d ∣ y.2 → d = 1) ∧ x = (g * y.1, g * y.2) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ : g ∣ x.1 := h ▸ PNat.gcd_dvd_left _ _
    obtain ⟨b, hb⟩ : g ∣ x.2 := h ▸ PNat.gcd_dvd_right _ _
    refine ⟨(a, b), (gcd_one _).mpr ?_, Prod.ext ha hb⟩
    rw [ha, hb, gcd_mul] at h
    exact mul_left_cancel (h.trans (mul_one g).symm)
  · rintro ⟨y, h, rfl⟩
    rw [gcd_mul, (gcd_one y).mp h, mul_one]

/-- Step 2. The greatest one. The weights of the pairs are added over all `(m', n')`. -/
lemma greatest (g : ℕ+) :
    P (pair s hs) {x | PNat.gcd x.1 x.2 = g} = pw (2 * s) g * coprime s hs := by
  classical
  have inj : Function.Injective fun y : ℕ+ × ℕ+ => (g * y.1, g * y.2) := fun a b h =>
    Prod.ext (mul_left_cancel (congrArg Prod.fst h)) (mul_left_cancel (congrArg Prod.snd h))
  simp only [gcd_iff]
  rw [P, coprime, P, ← ENNReal.tsum_mul_left, ← inj.tsum_eq]
  · refine tsum_congr fun y => ?_
    have w : (pair s hs).w (g * y.1, g * y.2) = pw (2 * s) g * (pair s hs).w y := by
      simp only [pair, weight_mul]
      rw [mul_mul_mul_comm, square]
    have same : (∃ z : ℕ+ × ℕ+, (∀ d : ℕ+, d ∣ z.1 → d ∣ z.2 → d = 1) ∧
        (g * y.1, g * y.2) = (g * z.1, g * z.2)) ↔ ∀ d : ℕ+, d ∣ y.1 → d ∣ y.2 → d = 1 :=
      ⟨fun ⟨z, hz, e⟩ => inj e ▸ hz, fun h => ⟨y, h, rfl⟩⟩
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, same, w, mul_ite, mul_zero]
  · intro x hx
    obtain ⟨y, -, e⟩ := Set.mem_of_indicator_ne_zero hx
    exact ⟨y, e.symm⟩

/-- Step 3. The chances add up to one. -/
lemma value : coprime s hs = 1 / Z (2 * s) := by
  have total := P_values (pair s hs) fun x => PNat.gcd x.1 x.2
  simp_rw [greatest hs] at total
  rw [ENNReal.tsum_mul_right, mul_comm] at total
  rw [one_div]
  exact ENNReal.eq_inv_of_mul_eq_one_left total

lemma value_real : (coprime s hs).toReal = 1 / zeta (2 * s) := by
  rw [value, ENNReal.toReal_div, Z_toReal (by linarith), ENNReal.toReal_one]

/-- The function `ζ` is continuous at `2`: for `t ≥ 3/2` its terms are at most `n ^ (-3/2)`. -/
lemma zeta_continuous : ContinuousAt zeta 2 := by
  refine tendsto_tsum_of_dominated_convergence (summable (s := 3 / 2) (by norm_num)) (fun n => ?_) ?_
  · have : ((n : ℕ) : ℝ) ≠ 0 := by simp
    exact (Real.continuous_const_rpow this).continuousAt.comp continuousAt_neg
  · filter_upwards [lt_mem_nhds (show (3 / 2 : ℝ) < 2 by norm_num)] with t ht n
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n.pos) (by linarith)

/-- The value `ζ(2) = π² / 6`, which the problem gives. -/
lemma zeta_two : zeta 2 = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.tsum_eq
  rw [← h, zeta, ← PNat.coe_injective.tsum_eq]
  · refine tsum_congr fun n => ?_
    rw [Real.rpow_neg (by positivity), one_div]
    norm_cast
  · intro n hn
    have : n ≠ 0 := by rintro rfl; simp at hn
    exact ⟨⟨n, Nat.pos_of_ne_zero this⟩, rfl⟩

/-- Step 4. The limit. -/
lemma limit : Tendsto (fun t : {t : ℝ // 1 < t} => (coprime t t.2).toReal)
    (comap Subtype.val (𝓝 1)) (𝓝 (6 / Real.pi ^ 2)) := by
  simp_rw [value_real]
  have two : Tendsto (fun t : {t : ℝ // 1 < t} => 2 * (t : ℝ)) (comap Subtype.val (𝓝 1)) (𝓝 2) := by
    simpa using (tendsto_comap (f := (Subtype.val : {t : ℝ // 1 < t} → ℝ)) (x := 𝓝 1)).const_mul 2
  have := (tendsto_const_nhds (x := (1 : ℝ))).div (zeta_continuous.tendsto.comp two)
    (by rw [zeta_two]; positivity)
  rw [zeta_two, one_div_div] at this
  exact this

/-- The limit is not an empty statement: there are `t > 1` as near to `1` as one likes. -/
instance near_one : (comap (Subtype.val : {t : ℝ // 1 < t} → ℝ) (𝓝 1)).NeBot := by
  refine (mem_closure_iff_comap_neBot (s := Set.Ioi (1 : ℝ))).mp ?_
  rw [closure_Ioi]; exact Set.self_mem_Ici

/-- `x.prob.independence.coprime.solution`. Two numbers are drawn independently, with `s > 1`.
(a) The chance that `g` divides both. (b) The chance that `g` is the greatest common divisor.
(c) The chance `c`, and the law of the greatest common divisor. (d) The limit for `s → 1` is
`6 / π²`, about `0.61`, and there is no choice of a positive integer with equal chances for all. -/
theorem coprime_numbers :
    (∀ (s : ℝ) (hs : 1 < s),
      (∀ A B : Set ℕ+, P (pair s hs) {x | x.1 ∈ A ∧ x.2 ∈ B} =
        P (law s hs) A * P (law s hs) B) ∧
      (∀ g : ℕ+, P (pair s hs) {x | g ∣ x.1 ∧ g ∣ x.2} = ((g : ℕ) : ℝ≥0∞) ^ (-(2 * s))) ∧
      (∀ g : ℕ+, P (pair s hs) {x | PNat.gcd x.1 x.2 = g} =
        ((g : ℕ) : ℝ≥0∞) ^ (-(2 * s)) * coprime s hs) ∧
      coprime s hs = 1 / ENNReal.ofReal (zeta (2 * s)) ∧
      ∀ g : ℕ+, P (pair s hs) {x | PNat.gcd x.1 x.2 = g} =
        ((g : ℕ) : ℝ≥0∞) ^ (-(2 * s)) / ENNReal.ofReal (zeta (2 * s))) ∧
    Tendsto (fun t : {t : ℝ // 1 < t} => (coprime t t.2).toReal) (comap Subtype.val (𝓝 1))
      (𝓝 (6 / Real.pi ^ 2)) ∧
    |6 / Real.pi ^ 2 - 0.61| < 0.005 ∧
    ∀ Q : Set ℕ+ → ℝ, N12Chance.NoEqualWeights.Additive Q → ¬∃ c, ∀ n, Q {n} = c := by
  refine ⟨fun s hs => ⟨pair_product hs, common hs, greatest hs, ?_, fun g => ?_⟩, limit, ?_,
    (N12Chance.NoEqualWeights.no_equal_weights.{0, 0} ℕ+).2.2.1 inferInstance⟩
  · rw [value, Z_eq (by linarith)]
  · rw [greatest, value, Z_eq (by linarith), mul_one_div]; rfl
  · have a := Real.pi_gt_d2
    have b := Real.pi_lt_d4
    have pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ pos, div_lt_iff₀ pos]
    constructor <;> nlinarith

end Arche.Lessons.Next.N12Independence.Coprime
