import Mathlib

/-! One denominator for several numbers (`nt.good-fractions.simultaneous`). -/

namespace Arche.Lessons.Next.N5GoodFractions.Simultaneous

/-- Step 1. Two of the points lie in one box, so their coordinates differ by less than `1/N`. -/
lemma box {m N : ℕ} (hN : 1 ≤ N) (α : Fin m → ℝ) : ∃ j k : ℕ, j < k ∧ k ≤ N ^ m ∧
    ∀ i, |Int.fract (k * α i) - Int.fract (j * α i)| < 1 / N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- the box of the number `k` has the coordinates `⌊N · {k α_i}⌋`
  let t (k : ℕ) (i : Fin m) : ℕ := ⌊N * Int.fract (k * α i)⌋₊
  have ht (k i) : t k i < N := by
    rw [Nat.floor_lt (by positivity)]
    exact (mul_lt_mul_of_pos_left (Int.fract_lt_one _) N0).trans_eq (mul_one _)
  let f (k : Fin (N ^ m + 1)) : Fin m → Fin N := fun i => ⟨t k i, ht k i⟩
  obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have near (x y : Fin (N ^ m + 1)) (e : f x = f y) (i : Fin m) :
      |Int.fract ((x : ℕ) * α i) - Int.fract ((y : ℕ) * α i)| < 1 / N := by
    have ei : t x i = t y i := congrArg Fin.val (congrFun e i)
    have x1 := Nat.floor_le (show 0 ≤ N * Int.fract ((x : ℕ) * α i) by positivity)
    have x2 := Nat.lt_floor_add_one (N * Int.fract ((x : ℕ) * α i))
    have y1 := Nat.floor_le (show 0 ≤ N * Int.fract ((y : ℕ) * α i) by positivity)
    have y2 := Nat.lt_floor_add_one (N * Int.fract ((y : ℕ) * α i))
    change ((t x i : ℕ) : ℝ) ≤ _ at x1
    change _ < ((t x i : ℕ) : ℝ) + 1 at x2
    rw [ei] at x1 x2
    change ((t y i : ℕ) : ℝ) ≤ _ at y1
    change _ < ((t y i : ℕ) : ℝ) + 1 at y2
    rw [lt_div_iff₀ N0, ← abs_of_pos N0, ← abs_mul, abs_lt]
    constructor <;> linarith
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨x, y, h, by omega, near y x e.symm⟩
  · exact ⟨y, x, h, by omega, near x y e⟩

/-- Step 2, which is part (a). -/
lemma part_a {m N : ℕ} (hN : 1 ≤ N) (α : Fin m → ℝ) : ∃ (q : ℕ) (p : Fin m → ℤ),
    1 ≤ q ∧ q ≤ N ^ m ∧ ∀ i, |q * α i - p i| < 1 / N := by
  obtain ⟨j, k, jk, kN, h⟩ := box hN α
  refine ⟨k - j, fun i => ⌊k * α i⌋ - ⌊j * α i⌋, by omega, by omega, fun i => ?_⟩
  have e : ((k - j : ℕ) : ℝ) * α i - ((⌊k * α i⌋ - ⌊j * α i⌋ : ℤ) : ℝ) =
      Int.fract (k * α i) - Int.fract (j * α i) := by
    rw [Nat.cast_sub jk.le, Int.fract, Int.fract]; push_cast; ring
  rw [e]; exact h i

/-- The good denominators of part (b). -/
def Good {m : ℕ} (α : Fin m → ℝ) : Set ℕ :=
  {q | 1 ≤ q ∧ ∃ p : Fin m → ℤ, ∀ i, |α i - p i / q| < 1 / (q : ℝ) ^ (1 + 1 / (m : ℝ))}

/-- Step 3: the `q` of part (a) is good. -/
lemma good {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {α : Fin m → ℝ} {q : ℕ} {p : Fin m → ℤ}
    (h1 : 1 ≤ q) (h2 : q ≤ N ^ m) (h : ∀ i, |q * α i - p i| < 1 / N) : q ∈ Good α := by
  refine ⟨h1, p, fun i => ?_⟩
  have q0 : (0 : ℝ) < q := by exact_mod_cast h1
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have r0 : (0 : ℝ) < (q : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos q0 _
  have root : (q : ℝ) ^ (1 / (m : ℝ)) ≤ N := by
    have : (q : ℝ) ≤ (N : ℝ) ^ m := by exact_mod_cast h2
    refine (Real.rpow_le_rpow q0.le this (by positivity)).trans_eq ?_
    rw [one_div]; exact Real.pow_rpow_inv_natCast N0.le (by omega)
  have s : |q * α i - p i| < 1 / (q : ℝ) ^ (1 / (m : ℝ)) :=
    (h i).trans_le (one_div_le_one_div_of_le r0 root)
  have e : α i - p i / q = (q * α i - p i) / q := by field_simp
  rw [e, abs_div, abs_of_pos q0, Real.rpow_add q0, Real.rpow_one, div_lt_div_iff₀ q0 (by positivity)]
  rw [lt_div_iff₀ r0] at s
  nlinarith

/-- `nt.good-fractions.simultaneous`. Part (a), and part (b) if one of the numbers is irrational. -/
theorem simultaneous {m : ℕ} (hm : 1 ≤ m) (α : Fin m → ℝ) :
    (∀ N : ℕ, 1 ≤ N → ∃ (q : ℕ) (p : Fin m → ℤ),
      1 ≤ q ∧ q ≤ N ^ m ∧ ∀ i, |q * α i - p i| < 1 / N) ∧
    ((∃ i, Irrational (α i)) →
      {q : ℕ | 1 ≤ q ∧ ∃ p : Fin m → ℤ,
        ∀ i, |α i - p i / q| < 1 / (q : ℝ) ^ (1 + 1 / (m : ℝ))}.Infinite) := by
  refine ⟨fun N hN => part_a hN α, fun ⟨i, hi⟩ fin => ?_⟩
  change (Good α).Finite at fin
  -- the distance of `q α_i` from the nearest integer
  let d (q : ℕ) : ℝ := |q * α i - round (q * α i)|
  have pos (q : ℕ) (hq : q ∈ Good α) : 0 < d q := by
    have : Irrational (q * α i) := hi.natCast_mul (by have := hq.1; omega)
    exact abs_pos.mpr (sub_ne_zero.mpr (this.ne_int _))
  -- a fixed `q` belongs to finitely many `N` only, so some `N` belongs to no `q`
  have far (q : ℕ) (hq : q ∈ Good α) : ∀ᶠ N : ℕ in Filter.atTop, 1 / (N : ℝ) < d q :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (pos q hq)
  obtain ⟨N, hN, h1⟩ := (((Filter.eventually_all_finite fin).mpr far).and
    (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨q, p, q1, q2, h⟩ := part_a h1 α
  have g := hN q (good hm h1 q1 q2 h)
  exact absurd ((round_le _ (p i)).trans_lt (h i)) g.not_gt

end Arche.Lessons.Next.N5GoodFractions.Simultaneous
