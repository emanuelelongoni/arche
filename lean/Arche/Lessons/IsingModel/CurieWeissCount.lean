import Arche.Lessons.IsingModel.Fkg
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Curie-Weiss model: counting configurations with a given mean

Steps 1 to 3 of `prob.ising.curie-weiss.proof`: the binomial coefficients and the entropy, the
limit of `log (Z n) / n`, and the unlikely values of the mean spin.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.CurieWeissCount

open Finset Filter Topology

/-- The entropy; `0 * log 0 = 0` holds in Mathlib. -/
def s (m : ℝ) : ℝ :=
  -((1 + m) / 2) * Real.log ((1 + m) / 2) - (1 - m) / 2 * Real.log ((1 - m) / 2)

/-- The exponent `φ`. -/
def phi (β h m : ℝ) : ℝ := β * m ^ 2 / 2 + h * m + s m

/-- The sum of the spins. -/
def total {n : ℕ} (σ : Fin n → Bool) : ℝ := ∑ i, sp (σ i)

/-- The weight of a configuration of `n` spins. -/
def w (β h : ℝ) (n : ℕ) (σ : Fin n → Bool) : ℝ :=
  Real.exp (β / (2 * n) * total σ ^ 2 + h * total σ)

/-- The sum of the weights. -/
def Z (β h : ℝ) (n : ℕ) : ℝ := ∑ σ, w β h n σ

/-- The mean spin. -/
def mean {n : ℕ} (σ : Fin n → Bool) : ℝ := total σ / n

open Classical in
/-- The probability that the mean spin lies in `C`. -/
def prob (β h : ℝ) (n : ℕ) (C : Set ℝ) : ℝ := (∑ σ with mean σ ∈ C, w β h n σ) / Z β h n

lemma w_pos (β h : ℝ) (n : ℕ) (σ : Fin n → Bool) : 0 < w β h n σ := Real.exp_pos _

lemma Z_pos (β h : ℝ) (n : ℕ) : 0 < Z β h n := sum_pos (fun σ _ => w_pos β h n σ) univ_nonempty

/-- Up to the factor `exp (β / 2)` this is the Ising model with the coupling `β / n` between any
two spins. -/
lemma w_eq_ising (β h : ℝ) {n : ℕ} (hn : 0 < n) (σ : Fin n → Bool) :
    w β h n σ = Real.exp (β / 2) * weight (ising (fun _ _ => β / n) fun _ => h) σ := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have sq : total σ ^ 2 = n + ∑ x, ∑ y ∈ univ.erase x, sp (σ x) * sp (σ y) := by
    have : ∀ x, ∑ y, sp (σ x) * sp (σ y) = 1 + ∑ y ∈ univ.erase x, sp (σ x) * sp (σ y) :=
      fun x => by rw [← add_sum_erase _ _ (mem_univ x), sp_mul_self]
    rw [total, pow_two, sum_mul_sum, sum_congr rfl fun x _ => this x, sum_add_distrib]
    simp
  rw [w, weight_ising, ← Real.exp_add, sq]
  simp only [mul_assoc, ← mul_sum, total]
  congr 1
  field_simp
  ring

/-! ### Step 1: the number of configurations with a given mean -/

/-- The mean spin if `k` of the `n` spins are 1. -/
def pt (n k : ℕ) : ℝ := 2 * k / n - 1

lemma pt_mem {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : pt n k ∈ Set.Icc (-1 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by positivity
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have h1 : 0 ≤ 2 * (k : ℝ) / n := by positivity
  have h2 : 2 * (k : ℝ) / n ≤ 2 := by rw [div_le_iff₀ hn']; linarith
  constructor <;> unfold pt <;> linarith

lemma exp_mul_log (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (h0 : x = 0 → k = 0) :
    Real.exp (k * Real.log x) = x ^ k := by
  rcases hx.eq_or_lt with h | h
  · simp [h0 h.symm]
  · rw [Real.exp_natCast_mul, Real.exp_log h]

/-- The numbers `b j` of the prose. -/
def b (n k j : ℕ) : ℝ := n.choose j * (k / n : ℝ) ^ j * (1 - k / n : ℝ) ^ (n - j)

lemma b_self {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    b n k k = n.choose k * Real.exp (-(n * s (pt n k))) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have e1 : (1 + pt n k) / 2 = k / n := by unfold pt; ring
  have e2 : (1 - pt n k) / 2 = 1 - k / n := by unfold pt; ring
  have e3 : -(n * s (pt n k)) =
      k * Real.log (k / n) + (n - k : ℕ) * Real.log (1 - k / n) := by
    rw [s, e1, e2, Nat.cast_sub hk]
    field_simp
    ring
  rw [e3, Real.exp_add, exp_mul_log k (by positivity), exp_mul_log (n - k), b, mul_assoc]
  · rw [sub_nonneg, div_le_one hn']; exact hk'
  · intro h
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hn'.ne'] at h
    have : k = n := by exact_mod_cast h
    omega
  · intro h
    rw [div_eq_zero_iff] at h
    exact_mod_cast h.resolve_right hn'.ne'

lemma b_nonneg {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (j : ℕ) : 0 ≤ b n k j := by
  have : (0 : ℝ) ≤ 1 - k / n := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hk
  unfold b; positivity

lemma b_sum (n k : ℕ) : ∑ j ∈ range (n + 1), b n k j = 1 := by
  have := add_pow (k / n : ℝ) (1 - k / n) n
  rw [add_sub_cancel, one_pow] at this
  rw [this]
  exact sum_congr rfl fun j _ => by unfold b; ring

/-- The quotient of two neighbours, without denominators. -/
lemma b_ratio {n k j : ℕ} (hn : 0 < n) (hj : j < n) :
    b n k (j + 1) * ((j + 1) * (n - k)) = b n k j * ((n - j) * k) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hc : (n.choose (j + 1) : ℝ) * (j + 1) = n.choose j * (n - j) := by
    rw [← Nat.cast_sub hj.le]; exact_mod_cast Nat.choose_succ_right_eq n j
  obtain ⟨r, hr⟩ : ∃ r, n - j = r + 1 := ⟨n - j - 1, by omega⟩
  have hp : (k / n : ℝ) * (n - k) = (1 - k / n) * k := by field_simp
  unfold b
  rw [show n - (j + 1) = r by omega, hr, pow_succ, pow_succ]
  linear_combination (k / n : ℝ) ^ j * (1 - k / n : ℝ) ^ r * ((k / n : ℝ) * (n - k)) * hc +
    (k / n : ℝ) ^ j * (1 - k / n : ℝ) ^ r * (n.choose j * (n - j)) * hp

/-- `b k` is the largest of the numbers. -/
lemma b_le {n k : ℕ} (h0 : 0 < k) (hkn : k < n) {j : ℕ} (hj : j ≤ n) : b n k j ≤ b n k k := by
  have hn : 0 < n := h0.trans hkn
  have hk' : (0 : ℝ) < k := by exact_mod_cast h0
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have up : ∀ i, i + 1 ≤ k → b n k i ≤ b n k (i + 1) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    have hpos : (0 : ℝ) < (n - i) * k := mul_pos (by linarith) hk'
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← b_ratio hn (by omega)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (b_nonneg hn hkn.le _)
  have down : ∀ i, k ≤ i → i < n → b n k (i + 1) ≤ b n k i := by
    intro i hi hin
    have hi' : (k : ℝ) ≤ i := by exact_mod_cast hi
    have hpos : (0 : ℝ) < (i + 1) * (n - k) := mul_pos (by positivity) (by linarith)
    refine le_of_mul_le_mul_right ?_ hpos
    rw [b_ratio hn hin]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (b_nonneg hn hkn.le _)
  rcases le_total j k with h | h
  · have : ∀ d, d ≤ k → b n k (k - d) ≤ b n k k := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have := up (k - (d + 1)) (by omega)
        rw [show k - (d + 1) + 1 = k - d by omega] at this
        exact this.trans (ih (by omega))
    simpa [Nat.sub_sub_self h] using this (k - j) (by omega)
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (down i hi (by omega)).trans (ih (by omega))

/-- Step 1: the binomial coefficient and the entropy. -/
theorem count {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    1 / (n + 1) * Real.exp (n * s (pt n k)) ≤ n.choose k ∧
      (n.choose k : ℝ) ≤ Real.exp (n * s (pt n k)) := by
  have hself := b_self hn hk
  rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne'] at hself
  have hupper : b n k k ≤ 1 := by
    rw [← b_sum n k]
    exact single_le_sum (fun j _ => b_nonneg hn hk j) (mem_range.2 (by omega))
  have hlower : 1 / ((n : ℝ) + 1) ≤ b n k k := by
    have triv : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simpa [h0, b] using triv
    rcases hk.eq_or_lt with h1 | h1
    · have : (n : ℝ) ≠ 0 := by positivity
      simpa [h1, b, this] using triv
    rw [div_le_iff₀ (by positivity)]
    calc 1 = ∑ j ∈ range (n + 1), b n k j := (b_sum n k).symm
      _ ≤ ∑ _j ∈ range (n + 1), b n k k :=
        sum_le_sum fun j hj => b_le h0 h1 (Nat.lt_succ_iff.1 (mem_range.1 hj))
      _ = b n k k * (n + 1) := by simp [mul_comm]
  rw [← hself]
  exact ⟨mul_le_mul_of_nonneg_right hlower (Real.exp_pos _).le,
    mul_le_of_le_one_left (Real.exp_pos _).le hupper⟩

/-- The configurations are grouped by the number of the spins 1. -/
lemma group (n : ℕ) (F : ℝ → ℝ) :
    ∑ σ : Fin n → Bool, F (total σ) = ∑ k ∈ range (n + 1), n.choose k * F (2 * k - n) := by
  have tot : ∀ S : Finset (Fin n), total (Fkg.plusOn S) = 2 * S.card - n := by
    intro S
    have : ∀ x, sp (Fkg.plusOn S x) = 2 * (if x ∈ S then 1 else 0) - 1 := by
      intro x; by_cases h : x ∈ S <;> simp [Fkg.plusOn, h]; norm_num
    simp [total, this, sum_sub_distrib, mul_comm]
  rw [← Equiv.sum_comp Fkg.plusOn]
  simp only [tot]
  have := sum_powerset_apply_card (fun k => F (2 * k - n)) (x := (univ : Finset (Fin n)))
  simpa using this

/-- The number of the configurations with the mean `pt n k`. -/
lemma card_mean {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (({σ : Fin n → Bool | mean σ = pt n k} : Finset _).card : ℝ) = n.choose k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have key := group n fun t => if t = 2 * k - n then 1 else 0
  have e : ∀ σ : Fin n → Bool, mean σ = pt n k ↔ total σ = 2 * k - n := by
    intro σ
    rw [mean, pt, div_eq_iff hn', sub_mul, div_mul_cancel₀ _ hn', one_mul]
  have e' : ∀ j : ℕ, (2 * (j : ℝ) - n = 2 * k - n) ↔ j = k := by
    intro j
    constructor
    · intro h; have : (j : ℝ) = k := by linarith
      exact_mod_cast this
    · rintro rfl; rfl
  simp only [e, card_filter]
  push_cast
  rw [key]
  simp [e', hk]

/-! ### Step 2: the partition function -/

/-- The total weight of the mean `pt n k`. -/
def term (β h : ℝ) (n k : ℕ) : ℝ :=
  n.choose k * Real.exp (n * (β * pt n k ^ 2 / 2 + h * pt n k))

lemma term_bounds (β h : ℝ) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    1 / (n + 1) * Real.exp (n * phi β h (pt n k)) ≤ term β h n k ∧
      term β h n k ≤ Real.exp (n * phi β h (pt n k)) := by
  obtain ⟨h1, h2⟩ := count hn hk
  have e : Real.exp (n * phi β h (pt n k)) =
      Real.exp (n * s (pt n k)) * Real.exp (n * (β * pt n k ^ 2 / 2 + h * pt n k)) := by
    rw [← Real.exp_add, phi]; congr 1; ring
  rw [e, ← mul_assoc, term]
  exact ⟨mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le⟩

open Classical in
/-- The weight of an event is a sum of at most `n + 1` terms. -/
lemma event (β h : ℝ) {n : ℕ} (hn : 0 < n) (C : Set ℝ) :
    ∑ σ : Fin n → Bool with mean σ ∈ C, w β h n σ =
      ∑ k ∈ range (n + 1), if pt n k ∈ C then term β h n k else 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sum_filter]
  have := group n fun t => if t / n ∈ C then Real.exp (β / (2 * n) * t ^ 2 + h * t) else 0
  rw [show (∑ σ : Fin n → Bool, if mean σ ∈ C then w β h n σ else 0) = _ from this]
  refine sum_congr rfl fun k _ => ?_
  have e : (2 * (k : ℝ) - n) / n = pt n k := by unfold pt; field_simp
  have e' : 2 * (k : ℝ) - n = n * pt n k := by rw [← e]; field_simp
  rw [e, e', mul_ite, mul_zero, term]
  congr 3
  field_simp

lemma Z_eq (β h : ℝ) {n : ℕ} (hn : 0 < n) : Z β h n = ∑ k ∈ range (n + 1), term β h n k := by
  simpa [Z] using event β h hn Set.univ

/-- The largest value `Φ n` of `φ` at the possible means. -/
def Phin (β h : ℝ) (n : ℕ) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one fun k => phi β h (pt n k)

lemma Z_lower (β h : ℝ) {n : ℕ} (hn : 0 < n) :
    1 / (n + 1) * Real.exp (n * Phin β h n) ≤ Z β h n := by
  obtain ⟨k, hk, e⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := n))
    fun k => phi β h (pt n k)
  rw [Phin, e, Z_eq β h hn]
  refine (term_bounds β h hn (Nat.lt_succ_iff.1 (mem_range.1 hk))).1.trans ?_
  exact single_le_sum (f := term β h n)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hk

open Classical in
/-- An event on which `φ ≤ c` has at most the weight `(n + 1) exp (n c)`. -/
lemma event_upper (β h : ℝ) {n : ℕ} (hn : 0 < n) {C : Set ℝ} {c : ℝ}
    (hc : ∀ m ∈ C, m ∈ Set.Icc (-1 : ℝ) 1 → phi β h m ≤ c) :
    ∑ σ : Fin n → Bool with mean σ ∈ C, w β h n σ ≤ (n + 1) * Real.exp (n * c) := by
  rw [event β h hn C]
  calc _ ≤ ∑ _k ∈ range (n + 1), Real.exp (n * c) := by
        refine sum_le_sum fun k hk => ?_
        have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
        split_ifs with hC
        · exact (term_bounds β h hn hk').2.trans (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (hc _ hC (pt_mem hn hk')) (Nat.cast_nonneg n)))
        · exact (Real.exp_pos _).le
    _ = _ := by simp

lemma phi_continuous (β h : ℝ) : Continuous (phi β h) := by
  have hs : Continuous s := by
    have h1 : Continuous fun m : ℝ => (1 + m) / 2 * Real.log ((1 + m) / 2) :=
      Real.continuous_mul_log.comp (f := fun m : ℝ => (1 + m) / 2) (by fun_prop)
    have h2 : Continuous fun m : ℝ => (1 - m) / 2 * Real.log ((1 - m) / 2) :=
      Real.continuous_mul_log.comp (f := fun m : ℝ => (1 - m) / 2) (by fun_prop)
    have : s = fun m => -((1 + m) / 2 * Real.log ((1 + m) / 2)) -
        (1 - m) / 2 * Real.log ((1 - m) / 2) := by funext m; unfold s; ring
    rw [this]; exact h1.neg.sub h2
  unfold phi; fun_prop

/-- The possible means come close to each point, so `Φ n` tends to `Φ`. -/
lemma Phin_tendsto {β h m₀ : ℝ} (h0 : m₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : ∀ m ∈ Set.Icc (-1 : ℝ) 1, phi β h m ≤ phi β h m₀) :
    Tendsto (Phin β h) atTop (𝓝 (phi β h m₀)) := by
  let k : ℕ → ℕ := fun n => ⌊(n : ℝ) * ((1 + m₀) / 2)⌋₊
  have hq : 0 ≤ (1 + m₀) / 2 := by linarith [h0.1]
  have near : Tendsto (fun n => pt n (k n)) atTop (𝓝 m₀) := by
    have lim : Tendsto (fun n : ℕ => m₀ - 2 / (n : ℝ)) atTop (𝓝 m₀) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with n hn
    all_goals
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (k n : ℝ) ≤ n * ((1 + m₀) / 2) := Nat.floor_le (by positivity)
      have h2 : n * ((1 + m₀) / 2) < k n + 1 := Nat.lt_floor_add_one _
      unfold pt
    · have : m₀ + 1 ≤ (2 * (k n : ℝ) + 2) / n := by rw [le_div_iff₀ hn']; linarith
      rw [add_div] at this
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hn']
      linarith
  have low := ((phi_continuous β h).tendsto m₀).comp near
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn
  · refine le_sup' (fun k => phi β h (pt n k)) (mem_range.2 (Nat.lt_succ_iff.2 ?_))
    refine Nat.floor_le_of_le ?_
    exact mul_le_of_le_one_right (Nat.cast_nonneg n) (by linarith [h0.2])
  · exact sup'_le _ _ fun k hk => hmax _ (pt_mem hn (Nat.lt_succ_iff.1 (mem_range.1 hk)))

/-- Step 2: the limit of `log (Z n) / n`. -/
theorem free_energy {β h m₀ : ℝ} (h0 : m₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : ∀ m ∈ Set.Icc (-1 : ℝ) 1, phi β h m ≤ phi β h m₀) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) * Real.log (Z β h n)) atTop (𝓝 (phi β h m₀)) := by
  have small : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using this
  have low : Tendsto (fun n : ℕ => Phin β h n - Real.log ((n : ℝ) + 1) / n) atTop
      (𝓝 (phi β h m₀)) := by simpa using (Phin_tendsto h0 hmax).sub small
  have high : Tendsto (fun n : ℕ => phi β h m₀ + Real.log ((n : ℝ) + 1) / n) atTop
      (𝓝 (phi β h m₀)) := by simpa using tendsto_const_nhds.add small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with n hn
  all_goals
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < n + 1 := by positivity
  · have := Real.log_le_log (by positivity) (Z_lower β h hn)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, one_div,
      Real.log_inv] at this
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  · have up : Z β h n ≤ (n + 1) * Real.exp (n * phi β h m₀) := by
      simpa [Z] using event_upper β h hn (C := Set.univ) fun m _ hm => hmax m hm
    have := Real.log_le_log (Z_pos β h n) up
    rw [Real.log_mul hn1.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith

/-! ### Step 3: unlikely values -/

/-- Step 3: if `φ ≤ c < Φ` on `C`, the probability of a mean in `C` tends to 0. -/
theorem unlikely {β h m₀ : ℝ} (h0 : m₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : ∀ m ∈ Set.Icc (-1 : ℝ) 1, phi β h m ≤ phi β h m₀) {C : Set ℝ} {c : ℝ}
    (hlt : c < phi β h m₀) (hc : ∀ m ∈ C, m ∈ Set.Icc (-1 : ℝ) 1 → phi β h m ≤ c) :
    Tendsto (fun n => prob β h n C) atTop (𝓝 0) := by
  classical
  obtain ⟨d, hcd, hd⟩ := exists_between hlt
  let r := Real.exp (-(d - c))
  have hr : |r| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith)
  have lim : Tendsto (fun n : ℕ => r⁻¹ * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr).comp
      (tendsto_add_atTop_nat 1)).const_mul r⁻¹
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (sum_nonneg fun σ _ => (w_pos β h n σ).le) (Z_pos β h n).le) ?_ lim
  filter_upwards [eventually_gt_atTop 0, (Phin_tendsto h0 hmax).eventually_const_lt hd]
    with n hn hdn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : r ≠ 0 := (Real.exp_pos _).ne'
  have hZ : 1 / ((n : ℝ) + 1) * Real.exp (n * d) ≤ Z β h n :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hdn.le hn'.le)) (by positivity)) (Z_lower β h hn)
  have e : Real.exp (n * c) = r ^ n * Real.exp (n * d) := by
    simp only [r]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  rw [prob, div_le_iff₀ (Z_pos β h n)]
  calc _ ≤ (n + 1) * Real.exp (n * c) := event_upper β h hn hc
    _ = ((n : ℝ) + 1) ^ 2 * r ^ n * (1 / (n + 1) * Real.exp (n * d)) := by
        rw [e]; field_simp
    _ ≤ ((n : ℝ) + 1) ^ 2 * r ^ n * Z β h n :=
        mul_le_mul_of_nonneg_left hZ (by have := Real.exp_pos (-(d - c)); positivity)
    _ = _ := by rw [pow_succ r n]; push_cast; field_simp

end Arche.Lessons.IsingModel.CurieWeissCount
