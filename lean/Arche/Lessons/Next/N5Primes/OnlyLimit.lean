import Mathlib
import Arche.Lessons.ArithmeticFunctions.Mertens
import Arche.Lessons.ArithmeticFunctions.HarmonicSum

/-! The only possible limit in the count of primes. -/

noncomputable section
namespace Arche.Lessons.Next.N5Primes.OnlyLimit
open Finset Real Filter Topology
open ArithmeticFunctions.HarmonicSum (h H)

/-- The primes `p ≤ n`. -/
def primes (n : ℕ) : Finset ℕ := (Icc 1 n).filter Nat.Prime

/-- `π(x)`, the number of primes `p ≤ x`. -/
def count (x : ℝ) : ℕ := #(primes ⌊x⌋₊)

/-- `ϑ(x)`, the sum of `ln p` over the primes `p ≤ x`. -/
def theta (x : ℝ) : ℝ := ∑ p ∈ primes ⌊x⌋₊, log p

/-- `M(n)`, the sum of `ln p / p` over the primes `p ≤ n`. -/
def M (n : ℕ) : ℝ := ∑ p ∈ primes n, log p / p

lemma mem_primes {n p : ℕ} : p ∈ primes n ↔ p.Prime ∧ p ≤ n := by
  simp only [primes, mem_filter, mem_Icc]
  exact ⟨fun k => ⟨k.2, k.1.2⟩, fun k => ⟨⟨k.1.one_le, k.2⟩, k.1⟩⟩

lemma sum_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ primes (n + 1), f p = ∑ p ∈ primes n, f p + if (n + 1).Prime then f (n + 1) else 0 := by
  unfold primes
  rw [sum_filter, sum_filter, sum_Icc_succ_top (by omega)]

lemma theta_nonneg (x : ℝ) : 0 ≤ theta x :=
  sum_nonneg fun p hp => log_nonneg (by exact_mod_cast (mem_primes.mp hp).1.one_le)

lemma theta_nat (n : ℕ) : theta n = ∑ p ∈ primes n, log p := by simp [theta]

/-- Step 1: summation by parts, by induction from `n - 1` to `n`. -/
lemma parts (n : ℕ) (hn : 1 ≤ n) :
    M n = theta n / (n + 1) + ∑ m ∈ Icc 1 n, theta m / (m * (m + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e : primes 1 = ∅ := by decide
    simp [M, e, theta]
  | succ n hn ih =>
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    have step : theta (n + 1 : ℕ) = theta n + if (n + 1).Prime then log (n + 1 : ℕ) else 0 := by
      rw [theta_nat, theta_nat, sum_succ (fun p => log p)]
    have change : theta (n + 1 : ℕ) / ((n + 1 : ℕ) + 1) - theta n / (n + 1)
        + theta (n + 1 : ℕ) / ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1))
        = (theta (n + 1 : ℕ) - theta n) / (n + 1 : ℕ) := by
      push_cast
      field_simp
      ring
    have left : M (n + 1) = M n + (theta (n + 1 : ℕ) - theta n) / (n + 1 : ℕ) := by
      rw [step, add_sub_cancel_left]
      unfold M
      rw [sum_succ (fun p => log p / p)]
      split <;> simp
    rw [sum_Icc_succ_top (by omega), left, ih]
    linarith

/-- Mertens' first theorem for integers. -/
lemma mertens (n : ℕ) (hn : 1 ≤ n) : |M n - log n| ≤ 4 := by
  simpa [M, primes] using
    ArithmeticFunctions.Mertens.mertensFirst n (by exact_mod_cast hn)

lemma harmonic (n : ℕ) (hn : 1 ≤ n) : log n ≤ h n ∧ h n ≤ 1 + log n := by
  simpa [H] using ArithmeticFunctions.HarmonicSum.harmonicBounds.1 n (by exact_mod_cast hn)

/-- `ln n` exceeds every bound at some integer beyond a given one. -/
lemma large (N : ℕ) (K : ℝ) : ∃ n : ℕ, N ≤ n ∧ K < log n :=
  ((eventually_ge_atTop N).and
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop K)).exists

/-- The harmonic sum up to `n + 1` minus that up to `N`. -/
lemma tail (N n : ℕ) (hN : 1 ≤ N) (hn : N ≤ n) :
    ∑ m ∈ Icc N n, 1 / ((m:ℝ) + 1) = h (n + 1) - h N := by
  induction n, hn using Nat.le_induction with
  | base => simp [h, sum_Icc_succ_top (show 1 ≤ N + 1 by omega)]
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have : h (n + 1 + 1) = h (n + 1) + 1 / ((n + 1 + 1 : ℕ) : ℝ) := by
      unfold h
      rw [sum_Icc_succ_top (by omega)]
    rw [this]
    push_cast
    ring

/-- Step 2. -/
lemma above {a : ℝ} (ha : 1 < a) : ¬ ∃ x₀ : ℝ, ∀ x ≥ x₀, 2 ≤ x → a * x ≤ theta x := by
  rintro ⟨x₀, hx⟩
  let N := max 2 ⌈x₀⌉₊
  have hN : 2 ≤ N := le_max_left _ _
  have big (m : ℕ) (hm : N ≤ m) : a * m ≤ theta m :=
    hx m ((Nat.le_ceil x₀).trans (by exact_mod_cast (le_max_right _ _).trans hm))
      (by exact_mod_cast hN.trans hm)
  obtain ⟨n, hn, hK⟩ := large N ((4 + a * (1 + log N)) / (a - 1))
  have n1 : 1 ≤ n := by omega
  have lower : a * ∑ m ∈ Icc N n, 1 / ((m:ℝ) + 1) ≤ M n := by
    rw [parts n n1, mul_sum]
    refine (sum_le_sum fun m hm => ?_).trans ((sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_left (by omega : 1 ≤ N)) fun m _ _ => ?_).trans
        (le_add_of_nonneg_left ?_))
    · have hm := mem_Icc.mp hm
      have pos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (big m hm.1) (by positivity : (0:ℝ) ≤ m + 1)]
    · exact div_nonneg (theta_nonneg _) (by positivity)
    · exact div_nonneg (theta_nonneg _) (by positivity)
  have sum : log n - 1 - log N ≤ ∑ m ∈ Icc N n, 1 / ((m:ℝ) + 1) := by
    rw [tail N n (by omega) hn]
    have mono : log n ≤ log (n + 1 : ℕ) :=
      log_le_log (by exact_mod_cast n1) (by push_cast; linarith)
    linarith [(harmonic (n + 1) (by omega)).1, (harmonic N (by omega)).2]
  have upper := (abs_le.mp (mertens n n1)).2
  have := mul_le_mul_of_nonneg_left sum (by linarith : 0 ≤ a)
  have := (div_lt_iff₀ (by linarith)).mp hK
  nlinarith

/-- Step 3. -/
lemma below {b : ℝ} (hb : b < 1) : ¬ ∃ x₀ : ℝ, ∀ x ≥ x₀, 2 ≤ x → theta x ≤ b * x := by
  -- We may suppose `0 < b`.
  wlog pos : 0 < b generalizing b
  · rintro ⟨x₀, hx⟩
    exact this (b := 1 / 2) (by norm_num) (by norm_num) ⟨x₀, fun x h₀ h₂ => (hx x h₀ h₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩
  rintro ⟨x₀, hx⟩
  let N := max 2 ⌈x₀⌉₊
  have hN : 2 ≤ N := le_max_left _ _
  have small (m : ℕ) (hm : N ≤ m) : theta m ≤ b * m :=
    hx m ((Nat.le_ceil x₀).trans (by exact_mod_cast (le_max_right _ _).trans hm))
      (by exact_mod_cast hN.trans hm)
  let C := ∑ m ∈ Ico 1 N, theta m / (m * (m + 1))
  obtain ⟨n, hn, hK⟩ := large N ((4 + 2 * b + C) / (1 - b))
  have n1 : 1 ≤ n := by omega
  have first : theta n / (n + 1) ≤ b := by
    rw [div_le_iff₀ (by positivity)]
    linarith [small n hn]
  have rest : ∑ m ∈ Icc 1 n, theta m / (m * (m + 1)) ≤ C + b * ∑ m ∈ Icc 1 n, 1 / ((m:ℝ) + 1) := by
    have cut : Ico 1 N ⊆ Icc 1 n := fun m hm => by
      simp only [mem_Ico, mem_Icc] at hm ⊢; omega
    rw [← sum_sdiff cut, add_comm]
    refine add_le_add le_rfl ?_
    rw [mul_sum]
    refine (sum_le_sum fun m hm => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun m _ _ => by positivity)
    simp only [Finset.mem_sdiff, mem_Icc, mem_Ico] at hm
    have mpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (small m (by omega)) (by positivity : (0:ℝ) ≤ m + 1)]
  have sum : ∑ m ∈ Icc 1 n, 1 / ((m:ℝ) + 1) ≤ 1 + log n := by
    refine le_trans (sum_le_sum fun m hm => ?_) (harmonic n n1).2
    have mpos : (0:ℝ) < m := by exact_mod_cast (mem_Icc.mp hm).1
    exact one_div_le_one_div_of_le mpos (by linarith)
  have lower := (abs_le.mp (mertens n n1)).1
  rw [parts n n1] at lower
  have := mul_le_mul_of_nonneg_left sum pos.le
  have := (div_lt_iff₀ (by linarith)).mp hK
  nlinarith

/-- Step 4, the right inequality. -/
lemma theta_le {x : ℝ} (hx : 2 ≤ x) : theta x ≤ count x * log x := by
  unfold theta count
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp => ?_
  obtain ⟨pp, hp⟩ := mem_primes.mp hp
  exact log_le_log (by exact_mod_cast pp.pos) ((Nat.le_floor_iff (by linarith)).mp hp)

/-- Step 4, the left inequality: at most `x ^ (1 - ε)` primes are not larger than this number. -/
lemma le_theta {x ε : ℝ} (hx : 2 ≤ x) (hε : ε < 1) :
    (1 - ε) * log x * (count x - x ^ (1 - ε)) ≤ theta x := by
  have x0 : 0 < x := by linarith
  let y := x ^ (1 - ε)
  have y0 : 0 < y := rpow_pos_of_pos x0 _
  have ly : log y = (1 - ε) * log x := log_rpow x0 _
  have l0 : 0 ≤ log y := ly ▸ mul_nonneg (by linarith) (log_nonneg (by linarith))
  let S := primes ⌊x⌋₊
  have few : (#(S.filter fun p : ℕ => ¬ y < p) : ℝ) ≤ y := by
    have : S.filter (fun p : ℕ => ¬ y < p) ⊆ Icc 1 ⌊y⌋₊ := fun p hp => by
      obtain ⟨hp, hy⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_primes.mp hp).1.one_le, Nat.le_floor (not_lt.mp hy)⟩
    have := card_le_card this
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le y0.le)
  have split : (count x : ℝ) = #(S.filter fun p : ℕ => y < p) + #(S.filter fun p : ℕ => ¬ y < p) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) fun p : ℕ => y < p).symm
  calc (1 - ε) * log x * (count x - x ^ (1 - ε))
      ≤ log y * #(S.filter fun p : ℕ => y < p) := by
        rw [← ly]
        exact mul_le_mul_of_nonneg_left (by change (count x : ℝ) - y ≤ _; linarith) l0
    _ = #(S.filter fun p : ℕ => y < p) • log y := by rw [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ S.filter (fun p : ℕ => y < p), log p :=
        card_nsmul_le_sum _ _ _ fun p hp => log_le_log y0 (mem_filter.mp hp).2.le
    _ ≤ theta x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
        log_nonneg (by exact_mod_cast (mem_primes.mp hp).1.one_le)

/-- Step 4. -/
lemma limit {L : ℝ} (hL : Tendsto (fun x : ℝ => count x * log x / x) atTop (𝓝 L)) : L = 1 := by
  rcases lt_trichotomy L 1 with lt | eq | gt
  · exfalso
    refine below (b := (1 + L) / 2) (by linarith) ?_
    obtain ⟨x₀, hx⟩ := eventually_atTop.mp
      (hL.eventually_lt_const (show L < (1 + L) / 2 by linarith))
    refine ⟨x₀, fun x h₀ h₂ => (theta_le h₂).trans ?_⟩
    exact ((div_lt_iff₀ (by linarith)).mp (hx x h₀)).le
  · exact eq
  · exfalso
    obtain ⟨ε, ε0, ε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 1 < (1 - ε) * L := by
      refine ⟨(L - 1) / (2 * L), by apply div_pos <;> linarith, ?_, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · have : (1 - (L - 1) / (2 * L)) * L = (L + 1) / 2 := by field_simp; ring
        linarith
    obtain ⟨a, a1, ha⟩ := exists_between hε
    refine above a1 ?_
    have zero : Tendsto (fun x : ℝ => log x / x ^ ε) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop ε0).tendsto_div_nhds_zero
    have lim := (hL.sub zero).const_mul (1 - ε)
    rw [sub_zero] at lim
    obtain ⟨x₀, hx⟩ := eventually_atTop.mp (lim.eventually_const_lt ha)
    refine ⟨x₀, fun x h₀ h₂ => le_trans ?_ (le_theta h₂ ε1)⟩
    have x0 : 0 < x := by linarith
    have p0 : 0 < x ^ ε := rpow_pos_of_pos x0 _
    have e : (1 - ε) * log x * (count x - x ^ (1 - ε))
        = (1 - ε) * (count x * log x / x - log x / x ^ ε) * x := by
      rw [rpow_sub x0, rpow_one]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (hx x h₀).le x0.le

/-- nt.spread.only-limit.proof: parts (a) and (b). -/
theorem onlyLimit :
    ((∀ a : ℝ, 1 < a → ¬ ∃ x₀ : ℝ, ∀ x ≥ x₀, 2 ≤ x → a * x ≤ theta x) ∧
      ∀ b : ℝ, b < 1 → ¬ ∃ x₀ : ℝ, ∀ x ≥ x₀, 2 ≤ x → theta x ≤ b * x) ∧
    ∀ L : ℝ, Tendsto (fun x : ℝ => count x * log x / x) atTop (𝓝 L) → L = 1 :=
  ⟨⟨fun _ => above, fun _ => below⟩, fun _ => limit⟩

end Arche.Lessons.Next.N5Primes.OnlyLimit
