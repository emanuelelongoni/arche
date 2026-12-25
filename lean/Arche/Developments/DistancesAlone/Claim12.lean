import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim12

/-!
Certificate for the claim `m12` of `dev.ana.near.limits.distances-alone`, stated in
the problem "Numbers that end like their squares".
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- `10^{-v}`, where `10^v` is the largest power of ten that divides `n ≠ 0`, and 0 for `n = 0`. -/
noncomputable def size10 (n : ℤ) : ℝ := if n = 0 then 0 else (10 ^ multiplicity (10 : ℤ) n)⁻¹

/-- The distance `D` of the problem. -/
noncomputable def D (m n : ℤ) : ℝ := size10 (m - n)

/-- `x 0 = 5`, and each number is the square of the one before. -/
def x : ℕ → ℤ
  | 0 => 5
  | n + 1 => x n ^ 2

theorem dvd_iff_le10 {n : ℤ} (hn : n ≠ 0) (k : ℕ) :
    (10 : ℤ) ^ k ∣ n ↔ k ≤ multiplicity (10 : ℤ) n :=
  (Int.finiteMultiplicity_iff.2 ⟨by decide, hn⟩).pow_dvd_iff_le_multiplicity

theorem size10_zero : size10 0 = 0 := ite_eq_left rfl

theorem size10_of_ne {n : ℤ} (hn : n ≠ 0) : size10 n = (10 ^ multiplicity (10 : ℤ) n)⁻¹ :=
  ite_eq_right hn

theorem size10_nonneg (n : ℤ) : 0 ≤ size10 n := by
  unfold size10
  split_ifs <;> positivity

theorem size10_le_iff (n : ℤ) (k : ℕ) : size10 n ≤ (10 ^ k)⁻¹ ↔ (10 : ℤ) ^ k ∣ n := by
  by_cases hn : n = 0
  · subst hn
    simp [size10_zero]
  · rw [size10_of_ne hn, dvd_iff_le10 hn, inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_iff_right₀ (by norm_num)

theorem size10_eq {n : ℤ} {v : ℕ} (h : (10 : ℤ) ^ v ∣ n) (h' : ¬ (10 : ℤ) ^ (v + 1) ∣ n) :
    size10 n = (10 ^ v)⁻¹ := by
  have hn : n ≠ 0 := fun e => h' (e ▸ dvd_zero _)
  have h1 := (dvd_iff_le10 hn v).1 h
  have h2 := mt (dvd_iff_le10 hn (v + 1)).2 h'
  rw [size10_of_ne hn, show multiplicity (10 : ℤ) n = v by omega]

theorem size10_add (a b : ℤ) : size10 (a + b) ≤ max (size10 a) (size10 b) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rcases le_total (multiplicity (10 : ℤ) a) (multiplicity (10 : ℤ) b) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    rw [size10_of_ne ha, size10_le_iff]
    exact dvd_add ((dvd_iff_le10 ha _).2 le_rfl) ((dvd_iff_le10 hb _).2 h)
  · refine le_trans ?_ (le_max_right _ _)
    rw [size10_of_ne hb, size10_le_iff]
    exact dvd_add ((dvd_iff_le10 ha _).2 h) ((dvd_iff_le10 hb _).2 le_rfl)

theorem isDistance_D : IsDistance D where
  nonneg _ _ := size10_nonneg _
  zero_iff m n := by
    rw [D, ← sub_eq_zero (a := m)]
    refine ⟨fun h => ?_, fun h => by rw [h, size10_zero]⟩
    by_contra hn
    rw [size10_of_ne hn] at h
    exact absurd h (by positivity)
  symm m n := by
    unfold D size10
    rw [← neg_sub n m, multiplicity_neg]
    simp only [neg_eq_zero]
  triangle m k n := by
    have := size10_add (m - k) (k - n)
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le_add_of_nonneg (size10_nonneg _) (size10_nonneg _))

/-- For `D`, too, `y_n → p` says that every power of ten divides all late `y_n - p`. -/
theorem lim_D_iff {y : ℕ → ℤ} {p : ℤ} :
    Lim D y p ↔ ∀ k : ℕ, ∃ N, ∀ n ≥ N, (10 : ℤ) ^ k ∣ y n - p := by
  rw [lim_iff isDistance_D]
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h (10 ^ k)⁻¹ (by positivity)
    exact ⟨N, fun n hn => (size10_le_iff _ k).1 (hN n hn).le⟩
  · intro h r hr
    obtain ⟨k, hk⟩ := ((inv_pow_lim (b := 10) (by norm_num)).eventually_lt_const hr).exists
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => ((size10_le_iff _ k).2 (hN n hn)).trans_lt hk⟩

theorem x_eq (n : ℕ) : x n = 5 ^ 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [x, ih, ← pow_mul, pow_succ 2 n]

theorem five_dvd (n : ℕ) : (5 : ℤ) ^ (n + 1) ∣ x n := by
  rw [x_eq]
  exact pow_dvd_pow 5 Nat.lt_two_pow_self

theorem x_odd (n : ℕ) : Odd (x n) := by
  rw [x_eq]
  exact Odd.pow (by decide)

theorem two_dvd (n : ℕ) : (2 : ℤ) ^ (n + 1) ∣ x n - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : x (n + 1) - 1 = (x n - 1) * (x n + 1) := by rw [x]; ring
    rw [e, pow_succ]
    exact mul_dvd_mul ih (even_iff_two_dvd.1 (x_odd n).add_one)

theorem ten_dvd (n : ℕ) : (10 : ℤ) ^ (n + 1) ∣ x (n + 1) - x n := by
  have e : x (n + 1) - x n = x n * (x n - 1) := by rw [x]; ring
  have co : IsCoprime ((5 : ℤ) ^ (n + 1)) (2 ^ (n + 1)) := IsCoprime.pow ⟨1, -2, by norm_num⟩
  rw [e, show (10 : ℤ) = 5 * 2 by norm_num, mul_pow]
  exact mul_dvd_mul (five_dvd n) (two_dvd n)

/-- Any two terms from `x n` on differ by a multiple of `10^{n+1}`. -/
theorem late_dvd {n m : ℕ} (h : n ≤ m) : (10 : ℤ) ^ (n + 1) ∣ x m - x n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have := dvd_add ((pow_dvd_pow 10 (Nat.succ_le_succ hm)).trans (ten_dvd m)) ih
    rwa [sub_add_sub_cancel] at this

theorem cauchy : IsCauchy D x := by
  intro ε hε
  obtain ⟨k, hk⟩ := ((inv_pow_lim (b := 10) (by norm_num)).eventually_lt_const hε).exists
  refine ⟨k, fun m hm n hn => ((size10_le_iff _ k).2 ?_).trans_lt hk⟩
  have := dvd_sub (late_dvd hm) (late_dvd hn)
  rw [sub_sub_sub_cancel_right] at this
  exact (pow_dvd_pow 10 k.le_succ).trans this

/-- Squaring keeps limits for `D`. -/
theorem sq_lim {y : ℕ → ℤ} {t : ℤ} (h : Lim D y t) : Lim D (fun n => y n ^ 2) (t ^ 2) := by
  rw [lim_D_iff] at *
  intro k
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [sq_sub_sq]; exact (hN n hn).mul_left _⟩

theorem mod_ten (n : ℕ) : x n % 10 = 5 := by
  have h1 := (dvd_pow_self (5 : ℤ) n.succ_ne_zero).trans (five_dvd n)
  have h2 := Int.odd_iff.1 (x_odd n)
  omega

/-- The numbers `x_n` keep the distance 1 from 0 and from 1. -/
theorem far (n : ℕ) : D (x n) 0 = 1 ∧ D (x n) 1 = 1 := by
  have h := mod_ten n
  constructor
  · have := size10_eq (n := x n - 0) (v := 0) (by simp) (by rw [zero_add, pow_one]; omega)
    simpa [D] using this
  · have := size10_eq (n := x n - 1) (v := 0) (by simp) (by rw [zero_add, pow_one]; omega)
    simpa [D] using this

/-- A limit of the sequence would be its own square. -/
theorem limit_sq {t : ℤ} (h : Lim D x t) : t ^ 2 = t := by
  have h1 : Lim D (fun n => x (n + 1)) (t ^ 2) := sq_lim h
  have h2 : Lim D (fun n => x (n + 1)) t := h.comp (tendsto_add_atTop_nat 1)
  refine (isDistance_D.zero_iff _ _).1 (le_antisymm ?_ (isDistance_D.nonneg _ _))
  have sum := h1.add h2
  rw [add_zero] at sum
  refine ge_of_tendsto' sum fun n => ?_
  have := isDistance_D.triangle (t ^ 2) (x (n + 1)) t
  rwa [isDistance_D.symm (t ^ 2) (x (n + 1))] at this

theorem no_limit (t : ℤ) : ¬ Lim D x t := by
  intro h
  have ht : t = 0 ∨ t = 1 := by
    have : t * (t - 1) = 0 := by linarith [limit_sq h, sq t]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have one : Tendsto (fun n => D (x n) t) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n => ?_
    rcases ht with rfl | rfl
    exacts [(far n).1.symm, (far n).2.symm]
  exact zero_ne_one (tendsto_nhds_unique h one)

/-- The claim `m12`. -/
theorem certificate :
    -- the distance `D`
    ((∀ (m n : ℤ) (v : ℕ), (10 : ℤ) ^ v ∣ m - n → ¬ (10 : ℤ) ^ (v + 1) ∣ m - n →
        D m n = 1 / 10 ^ v) ∧ (∀ m, D m m = 0) ∧ IsDistance D) ∧
    -- the sequence `5, 25, 625, 390625, …`
    (x 0 = 5 ∧ (∀ n, x (n + 1) = x n ^ 2) ∧ x 1 = 25 ∧ x 2 = 625 ∧ x 3 = 390625) ∧
    -- the divisibilities
    (∀ n, x n = 5 ^ 2 ^ n ∧ (5 : ℤ) ^ (n + 1) ∣ x n ∧ (2 : ℤ) ^ (n + 1) ∣ x n - 1 ∧
      (10 : ℤ) ^ (n + 1) ∣ x (n + 1) - x n) ∧
    -- it is a Cauchy sequence
    IsCauchy D x ∧
    -- squaring keeps limits, so a limit would be its own square
    (∀ (y : ℕ → ℤ) (t : ℤ), Lim D y t → Lim D (fun n => y n ^ 2) (t ^ 2)) ∧
    (∀ t : ℤ, Lim D x t → t ^ 2 = t) ∧
    -- but the sequence keeps the distance 1 from 0 and from 1, and it converges to no integer
    (∀ n, x n % 10 = 5 ∧ D (x n) 0 = 1 ∧ D (x n) 1 = 1) ∧ ∀ t : ℤ, ¬ Lim D x t :=
  ⟨⟨fun m n v h h' => by rw [one_div]; exact size10_eq h h',
      fun m => (isDistance_D.zero_iff m m).2 rfl, isDistance_D⟩,
    ⟨rfl, fun _ => rfl, by decide, by decide, by norm_num [x]⟩,
    fun n => ⟨x_eq n, five_dvd n, two_dvd n, ten_dvd n⟩, cauchy, fun _ _ => sq_lim,
    fun _ => limit_sq, fun n => ⟨mod_ten n, far n⟩, no_limit⟩

end Arche.Developments.DistancesAlone.Claim12
