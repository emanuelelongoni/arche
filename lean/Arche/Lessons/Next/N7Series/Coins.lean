import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Next.N7Series.Coins
open Finset PowerSeries Filter Topology

/-! ## Coins of one, two and three -/

/-- The number `N(n)` of `(x, y, z)` with `x + 2y + 3z = n`. -/
noncomputable def N (n : ℕ) : ℕ :=
  Nat.card {t : (ℕ × ℕ) × ℕ // t.1.1 + 2 * t.1.2 + 3 * t.2 = n}

/-- The series for coins of the one kind `a`. -/
noncomputable def coin (a : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (Nat.card {x : ℕ // a * x = n} : ℂ)

/-- Pairs with a given total weight are counted by the product of the two series. -/
lemma pairs {α β : Type} (f : α → ℕ) (g : β → ℕ) (hf : ∀ n, Finite {x // f x = n})
    (hg : ∀ n, Finite {x // g x = n}) :
    (PowerSeries.mk fun n => (Nat.card {p : α × β // f p.1 + g p.2 = n} : ℂ)) =
      (PowerSeries.mk fun n => (Nat.card {x // f x = n} : ℂ)) *
        PowerSeries.mk fun n => (Nat.card {x // g x = n} : ℂ) := by
  ext n
  rw [coeff_mk, coeff_mul]
  simp only [coeff_mk]
  let e : {p : α × β // f p.1 + g p.2 = n} ≃
      Σ ij : antidiagonal n, {x // f x = ij.1.1} × {x // g x = ij.1.2} :=
    { toFun := fun p => ⟨⟨(f p.1.1, g p.1.2), mem_antidiagonal.mpr p.2⟩, ⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩
      invFun := fun q => ⟨(q.2.1.1, q.2.2.1), by
        rw [q.2.1.2, q.2.2.2]; exact mem_antidiagonal.mp q.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨⟨i, j⟩, h⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
        dsimp at hx hy
        subst hx hy
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_prod]
  push_cast
  exact sum_coe_sort (antidiagonal n)
    (fun ij => (Nat.card {x // f x = ij.1} : ℂ) * (Nat.card {x // g x = ij.2} : ℂ))

lemma one_coin {a : ℕ} (ha : 0 < a) (n : ℕ) :
    Nat.card {x : ℕ // a * x = n} = if a ∣ n then 1 else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x =>
      show a * x = a * m ↔ x = m from Nat.mul_right_inj ha.ne')]
    simp
  · have : IsEmpty {x : ℕ // a * x = n} := ⟨fun x => h ⟨x.1, x.2.symm⟩⟩
    exact Nat.card_of_isEmpty

lemma fin_coin {a : ℕ} (ha : 0 < a) (n : ℕ) : Finite {x : ℕ // a * x = n} := by
  refine Set.Finite.to_subtype (s := {x | a * x = n}) ((Set.finite_Iic n).subset ?_)
  intro x (hx : a * x = n)
  exact hx ▸ Nat.le_mul_of_pos_left x ha

lemma coin_mul {a : ℕ} (ha : 0 < a) : (1 - X ^ a) * coin a = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coin, coeff_mk, one_coin ha, coeff_one]
  by_cases h : a ≤ n
  · rw [ite_eq_left h, coeff_mk, one_coin ha, ite_eq_right (show n ≠ 0 by omega)]
    simp only [sub_self, Nat.dvd_sub_iff_left h dvd_rfl]
  · rw [ite_eq_right h]
    by_cases z : n = 0
    · simp [z]
    · rw [ite_eq_right z, ite_eq_right fun d => h (Nat.le_of_dvd (Nat.pos_of_ne_zero z) d)]; simp

/-- The three factors are the series for coins of one kind each. -/
lemma left : (PowerSeries.mk fun n => (N n : ℂ)) = coin 1 * coin 2 * coin 3 := by
  have f2 (n) : Finite {p : ℕ × ℕ // 1 * p.1 + 2 * p.2 = n} := by
    refine Set.Finite.to_subtype (s := {p : ℕ × ℕ | 1 * p.1 + 2 * p.2 = n})
      (((Set.finite_Iic n).prod (Set.finite_Iic n)).subset ?_)
    rintro ⟨x, y⟩ (h : 1 * x + 2 * y = n)
    exact ⟨show x ≤ n by omega, show y ≤ n by omega⟩
  rw [coin, coin, coin, ← pairs _ _ (fin_coin one_pos) (fin_coin two_pos),
    ← pairs (fun p : ℕ × ℕ => 1 * p.1 + 2 * p.2) _ f2 (fin_coin three_pos)]
  simp only [N, one_mul]

lemma geom (a : ℂ) : (1 - C a * X) * (PowerSeries.mk fun n => a ^ n) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul, coeff_one, pow_succ']

lemma inv_eq {f g : PowerSeries ℂ} (h : f * g = 1) : f⁻¹ = g := by
  have c : constantCoeff f ≠ 0 := fun z => by
    have := congrArg constantCoeff h
    rw [map_mul, z, zero_mul, map_one] at this
    exact zero_ne_one this
  exact ((PowerSeries.eq_inv_iff_mul_eq_one c).mpr (by rwa [mul_comm])).symm

/-- Step 1. The partial fractions. -/
lemma fractions {w : ℂ} (hw : w ^ 2 + w + 1 = 0) :
    (PowerSeries.mk fun n => (N n : ℂ)) = ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3))⁻¹ ∧
    ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) : PowerSeries ℂ)⁻¹ =
      C (1 / 6) * ((1 - X) ^ 3)⁻¹ + C (1 / 4) * ((1 - X) ^ 2)⁻¹ + C (17 / 72) * (1 - X)⁻¹ +
        C (1 / 8) * (1 + X)⁻¹ + C (1 / 9) * ((1 - C w * X)⁻¹ + (1 - C (w ^ 2) * X)⁻¹) := by
  have p1 := coin_mul one_pos
  have p2 := coin_mul two_pos
  have p3 := coin_mul three_pos
  rw [pow_one] at p1
  constructor
  · rw [left]
    refine (inv_eq ?_).symm
    linear_combination (1 - X ^ 2) * coin 2 * ((1 - X ^ 3) * coin 3) * p1 +
      (1 - X ^ 3) * coin 3 * p2 + p3
  · -- multiply by the denominator and compare
    set A : PowerSeries ℂ := PowerSeries.mk fun n => 1 ^ n
    set B : PowerSeries ℂ := PowerSeries.mk fun n => (-1) ^ n
    set U : PowerSeries ℂ := PowerSeries.mk fun n => w ^ n
    set V : PowerSeries ℂ := PowerSeries.mk fun n => (w ^ 2) ^ n
    have a : (1 - X) * A = 1 := by have := geom 1; rwa [map_one, one_mul] at this
    have b : (1 + X) * B = 1 := by simpa using geom (-1)
    have u : (1 - C w * X) * U = 1 := geom w
    have v : (1 - C (w ^ 2) * X) * V = 1 := geom (w ^ 2)
    have cw : (C w : PowerSeries ℂ) ^ 2 + C w + 1 = 0 := by
      rw [← map_pow, ← map_add, ← map_one (C (R := ℂ)), ← map_add, hw, map_zero]
    rw [map_pow] at v
    rw [inv_eq a, inv_eq b, inv_eq u, map_pow, inv_eq v,
      inv_eq (show (1 - X) ^ 2 * A ^ 2 = 1 by rw [← mul_pow, a, one_pow]),
      inv_eq (show (1 - X) ^ 3 * A ^ 3 = 1 by rw [← mul_pow, a, one_pow])]
    set c : PowerSeries ℂ := C (1 / 72)
    have num (q : ℂ) (m : ℕ) (h : q = m * (1 / 72)) : (C q : PowerSeries ℂ) = m * c := by
      rw [h, map_mul, map_natCast]
    rw [num (1 / 6) 12 (by norm_num), num (1 / 4) 18 (by norm_num), num (17 / 72) 17 (by norm_num),
      num (1 / 8) 9 (by norm_num), num (1 / 9) 8 (by norm_num)]
    have hc : 72 * c = 1 := by
      have := num 1 72 (by norm_num)
      rw [map_one] at this; exact_mod_cast this.symm
    set o : PowerSeries ℂ := C w
    have den : (1 - o * X) * (1 - o ^ 2 * X) = 1 + X + X ^ 2 := by
      linear_combination (-X + (o - 1) * X ^ 2) * cw
    have a2 : (1 - X) ^ 2 * A ^ 2 = 1 := by rw [← mul_pow, a, one_pow]
    have a3 : (1 - X) ^ 3 * A ^ 3 = 1 := by rw [← mul_pow, a, one_pow]
    refine inv_eq ?_
    have full : (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) =
        (1 - X) ^ 3 * (1 + X) * ((1 - o * X) * (1 - o ^ 2 * X)) := by rw [den]; ring
    have t3 : (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * A ^ 3 = (1 + X) * (1 + X + X ^ 2) := by
      linear_combination (1 + X) * (1 + X + X ^ 2) * a3
    have t2 : (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * A ^ 2 =
        (1 - X) * (1 + X) * (1 + X + X ^ 2) := by
      linear_combination (1 - X) * (1 + X) * (1 + X + X ^ 2) * a2
    have t1 : (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * A =
        (1 - X) ^ 2 * (1 + X) * (1 + X + X ^ 2) := by
      linear_combination (1 - X) ^ 2 * (1 + X) * (1 + X + X ^ 2) * a
    have s1 : (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * B = (1 - X) ^ 3 * (1 + X + X ^ 2) := by
      linear_combination (1 - X) ^ 3 * (1 + X + X ^ 2) * b
    have r1 : (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * U =
        (1 - X) ^ 3 * (1 + X) * (1 - o ^ 2 * X) := by
      rw [full]; linear_combination (1 - X) ^ 3 * (1 + X) * (1 - o ^ 2 * X) * u
    have r2 : (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * V =
        (1 - X) ^ 3 * (1 + X) * (1 - o * X) := by
      rw [full]; linear_combination (1 - X) ^ 3 * (1 + X) * (1 - o * X) * v
    push_cast
    linear_combination 12 * c * t3 + 18 * c * t2 + 17 * c * t1 + 9 * c * s1 + 8 * c * (r1 + r2) +
      hc - 8 * c * (1 - X) ^ 3 * (1 + X) * X * cw

/-- Step 2. The coefficients on the right. -/
lemma coefficients {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (n : ℕ) :
    (N n : ℂ) = 1 / 6 * ((n + 2).choose 2 : ℕ) + 1 / 4 * (n + 1) + 17 / 72 + 1 / 8 * (-1) ^ n +
      1 / 9 * (w ^ n + w ^ (2 * n)) := by
  have a1 : (1 - X : PowerSeries ℂ) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm]; exact mk_one_mul_one_sub_eq_one ℂ
  have b : (1 + X : PowerSeries ℂ) * (PowerSeries.mk fun n => (-1) ^ n) = 1 := by
    simpa using geom (-1)
  have e := congrArg (coeff n) ((fractions hw).1.trans (fractions hw).2)
  rw [inv_eq a1, inv_eq b, inv_eq (geom w), inv_eq (geom (w ^ 2)),
    inv_eq (show (1 - X : PowerSeries ℂ) ^ 2 * PowerSeries.mk 1 ^ 2 = 1 by
      rw [← mul_pow, a1, one_pow]),
    inv_eq (show (1 - X : PowerSeries ℂ) ^ 3 * PowerSeries.mk 1 ^ 3 = 1 by
      rw [← mul_pow, a1, one_pow]),
    mk_one_pow_eq_mk_choose_add ℂ 1, mk_one_pow_eq_mk_choose_add ℂ 2] at e
  simp only [map_add, coeff_C_mul, coeff_mk, Pi.one_apply] at e
  rw [e, add_comm 2 n, Nat.choose_one_right, pow_mul]
  push_cast; ring

/-- The number `ωⁿ + ω²ⁿ`. -/
lemma cube {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (n : ℕ) :
    w ^ n + w ^ (2 * n) = if 3 ∣ n then 2 else -1 := by
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have red (r q : ℕ) : w ^ (3 * q + r) = w ^ r := by rw [pow_add, pow_mul, h3, one_pow, one_mul]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * q + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ three_pos, (Nat.div_add_mod n 3).symm⟩
  rw [red, show 2 * (3 * q + r) = 3 * (2 * q) + 2 * r by ring, red]
  interval_cases r
  · rw [ite_eq_left (by omega)]; norm_num
  · rw [ite_eq_right (by omega)]; linear_combination hw
  · rw [ite_eq_right (by omega)]; linear_combination w * h3 + hw

lemma exists_root : ∃ w : ℂ, w ^ 2 + w + 1 = 0 := by
  have s : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨-1 / 2, √3 / 2⟩, Complex.ext ?_ ?_⟩ <;> simp [pow_two] <;> nlinarith

/-- The six values of the error. -/
def e (n : ℕ) : ℚ :=
  match n % 6 with
  | 0 => 1 / 4
  | 1 => -1 / 3
  | 2 => -1 / 12
  | 3 => 0
  | 4 => -1 / 12
  | _ => -1 / 3

lemma e_formula (n : ℕ) :
    e n = -7 / 72 + (-1) ^ n / 8 + (if 3 ∣ n then 2 else -1) / 9 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ n = 6 * q + r :=
    ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 6).symm⟩
  have m : (6 * q + r) % 6 = r := by omega
  have p : ((-1 : ℚ)) ^ (6 * q + r) = (-1) ^ r := by
    rw [pow_add, pow_mul]; norm_num
  have d : 3 ∣ 6 * q + r ↔ 3 ∣ r := by omega
  simp only [e, m, p, d]
  interval_cases r <;> norm_num

lemma e_small (n : ℕ) : |e n| < 1 / 2 := by
  unfold e; split <;> norm_num [abs_lt]

lemma formula (n : ℕ) : (N n : ℚ) = (n + 3 : ℚ) ^ 2 / 12 + e n := by
  obtain ⟨w, hw⟩ := exists_root
  have h := coefficients hw n
  rw [cube hw, Nat.cast_choose_two] at h
  have h' : ((N n : ℚ) : ℂ) = (((n + 3 : ℚ) ^ 2 / 12 + e n : ℚ) : ℂ) := by
    rw [e_formula]
    push_cast at h ⊢
    rw [h]
    split_ifs <;> push_cast <;> ring
  exact_mod_cast h'

/-- A number with an error below one half is the nearest integer. -/
lemma nearest {a : ℤ} {x : ℚ} (h : |(a : ℚ) - x| < 1 / 2) : round x = a := by
  rw [round_eq, Int.floor_eq_iff]
  have := abs_lt.mp h
  constructor <;> linarith [this.1, this.2]

lemma N_round (n : ℕ) : round ((n + 3 : ℚ) ^ 2 / 12) = N n := by
  refine nearest ?_
  have := formula n
  push_cast
  rw [this, add_sub_cancel_left]; exact e_small n

/-- comb.series.three-coins.proof. The partial fractions, the coefficients, the formula with its
six errors, and the nearest integer. -/
theorem threeCoins :
    (∀ w : ℂ, w ^ 2 + w + 1 = 0 →
      (PowerSeries.mk fun n => (N n : ℂ)) = ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3))⁻¹ ∧
      ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) : PowerSeries ℂ)⁻¹ =
        C (1 / 6) * ((1 - X) ^ 3)⁻¹ + C (1 / 4) * ((1 - X) ^ 2)⁻¹ + C (17 / 72) * (1 - X)⁻¹ +
          C (1 / 8) * (1 + X)⁻¹ + C (1 / 9) * ((1 - C w * X)⁻¹ + (1 - C (w ^ 2) * X)⁻¹)) ∧
    ∀ n : ℕ, (N n : ℚ) = (n + 3 : ℚ) ^ 2 / 12 + e n ∧
      (n % 6 = 0 → e n = 1 / 4) ∧ (n % 6 = 1 → e n = -1 / 3) ∧ (n % 6 = 2 → e n = -1 / 12) ∧
      (n % 6 = 3 → e n = 0) ∧ (n % 6 = 4 → e n = -1 / 12) ∧ (n % 6 = 5 → e n = -1 / 3) ∧
      |(N n : ℚ) - (n + 3 : ℚ) ^ 2 / 12| < 1 / 2 ∧ round ((n + 3 : ℚ) ^ 2 / 12) = N n := by
  refine ⟨fun w hw => fractions hw, fun n => ⟨formula n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, N_round n⟩⟩
  iterate 6 exact fun h => by simp [e, h]
  rw [formula, add_sub_cancel_left]; exact e_small n

/-! ## Coins of two and four -/

/-- The number of ways to pay `n` with coins of the values `a 0, …, a (k-1)`. -/
noncomputable def ways {k : ℕ} (a : Fin k → ℕ) (n : ℕ) : ℕ :=
  Nat.card {x : Fin k → ℕ // ∑ i, a i * x i = n}

lemma ways_two (n : ℕ) : ways ![2, 4] n = Nat.card {p : ℕ × ℕ // 2 * p.1 + 4 * p.2 = n} :=
  Nat.card_congr ((finTwoArrowEquiv ℕ).subtypeEquiv fun x => by simp [Fin.sum_univ_two])

lemma ways_odd {n : ℕ} (h : Odd n) : ways ![2, 4] n = 0 := by
  rw [ways_two]
  have : IsEmpty {p : ℕ × ℕ // 2 * p.1 + 4 * p.2 = n} := ⟨fun p => by
    obtain ⟨m, rfl⟩ := h; have := p.2; omega⟩
  exact Nat.card_of_isEmpty

lemma ways_even {n : ℕ} (h : Even n) : ways ![2, 4] n = n / 4 + 1 := by
  obtain ⟨m, rfl⟩ := h
  -- the number of coins of `4` is `0, 1, …, ⌊n/4⌋`
  let f : {p : ℕ × ℕ // 2 * p.1 + 4 * p.2 = m + m} ≃ Fin ((m + m) / 4 + 1) :=
    { toFun := fun p => ⟨p.1.2, by have := p.2; omega⟩
      invFun := fun y => ⟨(m - 2 * y, y), by have := y.2; dsimp only; omega⟩
      left_inv := fun p => Subtype.ext (Prod.ext (by have := p.2; dsimp only; omega) rfl)
      right_inv := fun _ => rfl }
  rw [ways_two, Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma along_even :
    Tendsto (fun m : ℕ => (ways ![2, 4] (2 * m) : ℝ) / (2 * m : ℕ)) atTop (𝓝 (1 / 4)) := by
  -- between `n/4` and `n/4 + 1`
  have up : Tendsto (fun m : ℕ => (1 / 4 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 (1 / 4)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with m hm <;>
    rw [ways_even (even_two_mul m)] <;>
    have pos : (0 : ℝ) < m := by exact_mod_cast hm
  · rw [le_div_iff₀ (by push_cast; linarith)]
    have : 2 * m ≤ 4 * (2 * m / 4 + 1) := by omega
    have : ((2 * m : ℕ) : ℝ) ≤ 4 * ((2 * m / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  · rw [div_le_iff₀ (by push_cast; linarith)]
    have : 4 * (2 * m / 4 + 1) ≤ 2 * m + 4 := by omega
    have : 4 * ((2 * m / 4 + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) + 4 := by exact_mod_cast this
    have e : (1 / 4 + 1 / (m : ℝ)) * ((2 * m : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) / 4 + 2 := by
      push_cast; field_simp
    rw [e]; linarith

lemma no_limit : ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => (ways ![2, 4] n : ℝ) / n) atTop (𝓝 l) := by
  rintro ⟨l, h⟩
  have a := h.comp (tendsto_id.const_mul_atTop' (r := 2) two_pos)
  have b := h.comp (tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * m + 1)) tendsto_id)
  have la : l = 1 / 4 := tendsto_nhds_unique a along_even
  have lb : l = 0 := by
    refine tendsto_nhds_unique b (tendsto_const_nhds.congr fun m => ?_)
    simp [ways_odd (odd_two_mul_add_one m)]
  rw [la] at lb; norm_num at lb

/-- The part of the pole at `1`, the equal part of the pole at `-1`, and a bounded rest. -/
lemma poles (n : ℕ) : (ways ![2, 4] n : ℂ) =
    (n + 3) / 8 + (-1) ^ n * ((n + 3) / 8) + (Complex.I ^ n + (-Complex.I) ^ n) / 8 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have i4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow]; norm_num
  have m4 : (-1 : ℂ) ^ 4 = 1 := by norm_num
  simp only [pow_add, pow_mul, Complex.I_pow_four, i4, m4, one_pow, one_mul]
  interval_cases r
  · rw [ways_even ⟨2 * q, by ring⟩, show (4 * q + 0) / 4 = q by omega]; push_cast; ring
  · rw [ways_odd ⟨2 * q, by ring⟩]; push_cast; ring
  · rw [ways_even ⟨2 * q + 1, by ring⟩, show (4 * q + 2) / 4 = q by omega]
    push_cast; linear_combination (-1 / 4 : ℂ) * Complex.I_sq
  · rw [ways_odd ⟨2 * q + 1, by ring⟩]; push_cast; ring

/-- If the coins have no common divisor greater than `1`, only `1` is a zero of all factors. -/
lemma only_one {k : ℕ} (a : Fin k → ℕ) (h : univ.gcd a = 1) (z : ℂ) :
    (∀ i, 1 - z ^ a i = 0) ↔ z = 1 := by
  constructor
  · intro hz
    have d : orderOf z ∣ univ.gcd a :=
      Finset.dvd_gcd fun i _ => orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp (hz i)).symm
    rw [h, Nat.dvd_one] at d
    exact orderOf_eq_one_iff.mp d
  · rintro rfl i; simp

/-- comb.series.false-one-pole.witness. The numbers of ways for the coins `2` and `4`, the two
different limits, the refutation, and where the argument breaks. -/
theorem falseOnePole :
    (∀ n, Odd n → ways ![2, 4] n = 0) ∧ (∀ n, Even n → ways ![2, 4] n = n / 4 + 1) ∧
    (∀ n, Odd n → (ways ![2, 4] n : ℝ) / n = 0) ∧
    Tendsto (fun m : ℕ => (ways ![2, 4] (2 * m) : ℝ) / (2 * m : ℕ)) atTop (𝓝 (1 / 4)) ∧
    (¬ ∃ l : ℝ, Tendsto (fun n : ℕ => (ways ![2, 4] n : ℝ) / n) atTop (𝓝 l)) ∧
    (¬ ∀ k : ℕ, 1 ≤ k → ∀ a : Fin k → ℕ, Function.Injective a → (∀ i, 0 < a i) →
      ∃ l : ℝ, Tendsto (fun n : ℕ => (ways a n : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 l)) ∧
    -- the double zeros `1` and `-1` of the denominator
    (∃ q : Polynomial ℂ, (1 - Polynomial.X ^ 2) * (1 - Polynomial.X ^ 4) =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 2 * q ∧ q.eval 1 ≠ 0 ∧ q.eval (-1) ≠ 0) ∧
    -- their contributions grow equally fast
    (∀ n : ℕ, (ways ![2, 4] n : ℂ) =
      (n + 3) / 8 + (-1) ^ n * ((n + 3) / 8) + (Complex.I ^ n + (-Complex.I) ^ n) / 8) ∧
    ∀ (k : ℕ) (a : Fin k → ℕ), univ.gcd a = 1 →
      ∀ z : ℂ, (∀ i, 1 - z ^ a i = 0) ↔ z = 1 := by
  refine ⟨fun _ => ways_odd, fun _ => ways_even, fun n h => by simp [ways_odd h], along_even,
    no_limit, fun h => no_limit ?_, ⟨1 + Polynomial.X ^ 2, by ring, ?_, ?_⟩, poles,
    fun _ => only_one⟩
  · simpa using h 2 (by norm_num) ![2, 4] (by decide) (by decide)
  · norm_num
  · norm_num

/-! ## Triangles with a rope -/

/-- The triangles with the perimeter `p` that are not flat, by their sides `a ≥ b ≥ c`. -/
abbrev Triangles (p : ℕ) :=
  {s : ℕ × ℕ × ℕ // s.2.1 ≤ s.1 ∧ s.2.2 ≤ s.2.1 ∧ 1 ≤ s.2.2 ∧ s.1 < s.2.1 + s.2.2 ∧
    s.1 + s.2.1 + s.2.2 = p}

/-- Step 1. With `x = m - a`, `y = m - b`, `z = m - c` the numbers `w = z - y`, `v = y - x` and
`u = x - 1` are the coins of `1`, `2` and `3`. -/
def even_perimeter {m : ℕ} (hm : 3 ≤ m) : Triangles (2 * m) ≃
    {t : (ℕ × ℕ) × ℕ // t.1.1 + 2 * t.1.2 + 3 * t.2 = m - 3} where
  toFun s := ⟨(((m - s.1.2.2) - (m - s.1.2.1), (m - s.1.2.1) - (m - s.1.1)), (m - s.1.1) - 1), by
    have := s.2; dsimp only; omega⟩
  invFun t := ⟨(m - (t.1.2 + 1), m - (t.1.2 + 1 + t.1.1.2),
    m - (t.1.2 + 1 + t.1.1.2 + t.1.1.1)), by have := t.2; dsimp only; omega⟩
  left_inv s := by
    have := s.2
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
  right_inv t := by
    have := t.2
    refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) ?_) <;> dsimp only <;> omega

/-- Step 2. Add `1` to each side. -/
def odd_perimeter : Triangles 99 ≃ Triangles 102 where
  toFun s := ⟨(s.1.1 + 1, s.1.2.1 + 1, s.1.2.2 + 1), by have := s.2; dsimp only; omega⟩
  invFun s := ⟨(s.1.1 - 1, s.1.2.1 - 1, s.1.2.2 - 1), by
    have h := s.2
    -- the difference is even and positive
    have two : 2 ≤ s.1.2.1 + s.1.2.2 - s.1.1 := by omega
    have : 2 ≤ s.1.2.2 := by omega
    dsimp only; omega⟩
  left_inv s := rfl
  right_inv s := by
    have := s.2
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega

lemma even_count {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (Triangles (2 * m)) = N (m - 3) ∧
      round ((m : ℚ) ^ 2 / 12) = Nat.card (Triangles (2 * m)) := by
  have c : Nat.card (Triangles (2 * m)) = N (m - 3) := Nat.card_congr (even_perimeter hm)
  refine ⟨c, ?_⟩
  rw [c, ← N_round, Nat.cast_sub hm]
  norm_num

/-- x.comb.series.triangles.solution. -/
theorem triangles :
    (∀ m : ℕ, 3 ≤ m → Nat.card (Triangles (2 * m)) = N (m - 3) ∧
      round ((m : ℚ) ^ 2 / 12) = Nat.card (Triangles (2 * m))) ∧
    Nat.card (Triangles 99) = Nat.card (Triangles 102) ∧
    Nat.card (Triangles 99) = 217 ∧ Nat.card (Triangles 100) = 208 ∧
    Nat.card (Triangles 100) < Nat.card (Triangles 99) := by
  have h100 : Nat.card (Triangles 100) = 208 := by
    have h := (even_count (m := 50) (by norm_num)).2
    rw [nearest (a := 208) (by norm_num [abs_lt])] at h
    exact_mod_cast h.symm
  have h102 : Nat.card (Triangles 102) = 217 := by
    have h := (even_count (m := 51) (by norm_num)).2
    rw [nearest (a := 217) (by norm_num [abs_lt])] at h
    exact_mod_cast h.symm
  have h99 := Nat.card_congr odd_perimeter
  exact ⟨fun _ => even_count, h99, h99.trans h102, h100, by rw [h99, h102, h100]; norm_num⟩

end Arche.Lessons.Next.N7Series.Coins
