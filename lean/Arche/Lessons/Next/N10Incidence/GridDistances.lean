import Arche.Lessons.Next.N10Incidence.Shared
import Arche.Lessons.QSeries.TwoSquares

/-! A grid in which one distance is very frequent. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N10Incidence.GridDistances
open Shared

/-- Step 1. There are exactly `4 (j + 1)` pairs of integers with `x² + y² = 5^j`, because all
`j + 1` divisors of `5^j` leave the remainder `1` after division by `4`. -/
lemma step1 (j : ℕ) : ∃ S : Finset (ℤ × ℤ), (∀ v, v ∈ S ↔ v.1 ^ 2 + v.2 ^ 2 = 5 ^ j) ∧
    #S = 4 * (j + 1) := by
  obtain ⟨fin, h⟩ := QSeries.TwoSquares.two_squares (5 ^ j) (Nat.one_le_pow _ _ (by norm_num))
  have rem : ∀ c ∈ (5 ^ j).divisors, c % 4 = 1 := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := (Nat.mem_divisors_prime_pow Nat.prime_five j).mp hc
    rw [Nat.pow_mod]; simp
  have d1 : #{c ∈ (5 ^ j).divisors | c % 4 = 1} = j + 1 := by
    rw [filter_true_of_mem rem, Nat.divisors_prime_pow Nat.prime_five, card_map, card_range]
  have d3 : #{c ∈ (5 ^ j).divisors | c % 4 = 3} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc; rw [rem c hc]; decide
  rw [d1, d3] at h
  have fin' : {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = ((5 ^ j : ℕ) : ℤ)}.Finite := fin
  refine ⟨fin'.toFinset, fun v => by simp, ?_⟩
  have : Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = ((5 ^ j : ℕ) : ℤ)} = #fin'.toFinset :=
    Nat.card_eq_card_finite_toFinset fin'
  rw [this] at h
  push_cast at h
  omega

/-- The grid `{1, …, k}²`. -/
def square (k : ℕ) : Finset (ℤ × ℤ) := Icc 1 (k : ℤ) ×ˢ Icc 1 (k : ℤ)

/-- Step 2. There are `(k - |x|) (k - |y|)` points `p` with `p` and `p + v` in the grid. -/
lemma shifted {k : ℕ} (v : ℤ × ℤ) (h1 : |v.1| ≤ k) (h2 : |v.2| ≤ k) :
    (#((square k).filter fun p => p + v ∈ square k) : ℤ) = (k - |v.1|) * (k - |v.2|) := by
  have line (x : ℤ) (hx : |x| ≤ k) :
      (#((Icc 1 (k : ℤ)).filter fun a => a + x ∈ Icc 1 (k : ℤ)) : ℤ) = k - |x| := by
    have : (Icc 1 (k : ℤ)).filter (fun a => a + x ∈ Icc 1 (k : ℤ)) =
        Icc (max 1 (1 - x)) (min k (k - x)) := by
      ext a; simp only [mem_filter, mem_Icc]; omega
    rw [this, Int.card_Icc]
    rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at hx ⊢ <;> omega
  have : (square k).filter (fun p => p + v ∈ square k) =
      ((Icc 1 (k : ℤ)).filter fun a => a + v.1 ∈ Icc 1 (k : ℤ)) ×ˢ
        ((Icc 1 (k : ℤ)).filter fun a => a + v.2 ∈ Icc 1 (k : ℤ)) := by
    ext p; simp only [square, mem_filter, mem_product, Prod.fst_add, Prod.snd_add]; tauto
  rw [this, card_product, Nat.cast_mul, line _ h1, line _ h2]

/-- Step 2. For `x² + y² = m` and `k ≥ 4 √m` there are at least `9 k² / 16` such points. -/
lemma step2 {k m : ℕ} (hk : 4 * √(m : ℝ) ≤ k) (v : ℤ × ℤ) (hv : v.1 ^ 2 + v.2 ^ 2 = m) :
    9 / 16 * (k : ℝ) ^ 2 ≤ #((square k).filter fun p => p + v ∈ square k) := by
  have hv' : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 = m := by exact_mod_cast hv
  have a1 : |(v.1 : ℝ)| ≤ k / 4 := by
    have := Real.abs_le_sqrt (show (v.1 : ℝ) ^ 2 ≤ m by nlinarith [sq_nonneg (v.2 : ℝ)])
    linarith
  have a2 : |(v.2 : ℝ)| ≤ k / 4 := by
    have := Real.abs_le_sqrt (show (v.2 : ℝ) ^ 2 ≤ m by nlinarith [sq_nonneg (v.1 : ℝ)])
    linarith
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have b1 : |(v.1 : ℝ)| ≤ k := by linarith
  have b2 : |(v.2 : ℝ)| ≤ k := by linarith
  have h := shifted (k := k) v (by exact_mod_cast b1) (by exact_mod_cast b2)
  have h' : (#((square k).filter fun p => p + v ∈ square k) : ℝ) =
      (k - |(v.1 : ℝ)|) * (k - |(v.2 : ℝ)|) := by exact_mod_cast h
  rw [h']
  nlinarith [mul_le_mul (show 3 / 4 * (k : ℝ) ≤ k - |(v.1 : ℝ)| by linarith)
    (show 3 / 4 * (k : ℝ) ≤ k - |(v.2 : ℝ)| by linarith) (by positivity) (by linarith)]

/-- The point `(x, y) / √m` of the plane. -/
def point (m : ℕ) (p : ℤ × ℤ) : ℂ := (p.1 + p.2 * Complex.I) / (√(m : ℝ) : ℝ)

/-- The points `(x, y) / √m` with `x, y ∈ {1, …, k}`. -/
def points (m k : ℕ) : Finset ℂ := (square k).image (point m)

lemma point_injective {m : ℕ} (hm : 0 < m) : Function.Injective (point m) := by
  have r : ((√(m : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h := (div_left_inj₀ r).mp h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact Prod.ext h1 h2

lemma card_points {m : ℕ} (hm : 0 < m) (k : ℕ) : #(points m k) = k ^ 2 := by
  rw [points, card_image_of_injective _ (point_injective hm), square, card_product, Int.card_Icc,
    pow_two]
  simp

/-- Dividing by `√m` turns the distance `√m` into `1`. -/
lemma dist_point {m : ℕ} (hm : 0 < m) (p v : ℤ × ℤ) (hv : v.1 ^ 2 + v.2 ^ 2 = m) :
    dist (point m p) (point m (p + v)) = 1 := by
  have r : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hv' : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 = m := by exact_mod_cast hv
  have e : point m (p + v) - point m p =
      (((v.1 : ℝ) : ℂ) + ((v.2 : ℝ) : ℂ) * Complex.I) / (√(m : ℝ) : ℝ) := by
    simp only [point, Prod.fst_add, Prod.snd_add]; push_cast; ring
  rw [dist_comm, dist_eq_norm, e, norm_div, Complex.norm_add_mul_I, hv', Complex.norm_real,
    Real.norm_of_nonneg r.le, div_self r.ne']

/-- Step 3. The pairs `(p, v)` give the ordered pairs `(p, p + v)`, and `v` and `-v` give the same
unordered pairs. -/
lemma step3 (j k : ℕ) (hk : 4 * √((5 ^ j : ℕ) : ℝ) ≤ k) :
    (j + 1) * k ^ 2 ≤ #(apart (points (5 ^ j) k) 1) := by
  have hm : 0 < 5 ^ j := by positivity
  obtain ⟨S, hS, card⟩ := step1 j
  have hS' (v) (hv : v ∈ S) : v.1 ^ 2 + v.2 ^ 2 = ((5 ^ j : ℕ) : ℤ) := by
    rw [(hS v).mp hv]; push_cast; rfl
  let T := S.sigma fun v => (square k).filter fun p => p + v ∈ square k
  have many : 4 * ((j : ℝ) + 1) * (9 / 16 * (k : ℝ) ^ 2) ≤ #T := by
    have : (#S : ℝ) = 4 * ((j : ℝ) + 1) := by rw [card]; push_cast; ring
    rw [card_sigma, Nat.cast_sum, ← this, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun v hv => step2 hk v (hS' v hv)
  have le : #T ≤ #((points (5 ^ j) k).offDiag.filter fun x => dist x.1 x.2 = 1) := by
    refine card_le_card_of_injOn (fun x => (point (5 ^ j) x.2, point (5 ^ j) (x.2 + x.1))) ?_ ?_
    · rintro ⟨v, p⟩ h
      obtain ⟨hv, hp⟩ := mem_sigma.mp (mem_coe.mp h)
      obtain ⟨hp, hq⟩ := mem_filter.mp hp
      have d := dist_point hm p v (hS' v hv)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hq, fun h => ?_⟩, d⟩)
      simp only at h
      rw [h, dist_self] at d
      exact zero_ne_one d
    · rintro ⟨v, p⟩ - ⟨w, q⟩ - h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl : p = q := point_injective hm h1
      obtain rfl : v = w := add_left_cancel (point_injective hm h2)
      rfl
  rw [ordered] at le
  have le' : (#T : ℝ) ≤ 2 * #(apart (points (5 ^ j) k) 1) := by exact_mod_cast le
  have pos : 0 ≤ ((j : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  have : ((j : ℝ) + 1) * (k : ℝ) ^ 2 ≤ #(apart (points (5 ^ j) k) 1) := by linarith
  exact_mod_cast this

/-- geo.incidence.grid-distances.proof. For `m = 5^j` and `k ≥ 4 √m` the `n = k²` points
`(x, y) / √m` with `x, y ∈ {1, …, k}` have at least `(j + 1) n` pairs at the distance `1`. So the
number of these pairs is not bounded by a multiple of the number of points. -/
theorem grid_distances :
    (∀ j k : ℕ, 4 * √((5 ^ j : ℕ) : ℝ) ≤ k → #(points (5 ^ j) k) = k ^ 2 ∧
      (j + 1) * #(points (5 ^ j) k) ≤ #(apart (points (5 ^ j) k) 1)) ∧
    ∀ C : ℝ, ∃ M : Finset ℂ, C * #M < #(apart M 1) := by
  have first : ∀ j k : ℕ, 4 * √((5 ^ j : ℕ) : ℝ) ≤ k → #(points (5 ^ j) k) = k ^ 2 ∧
      (j + 1) * #(points (5 ^ j) k) ≤ #(apart (points (5 ^ j) k) 1) := fun j k hk => by
    have c := card_points (m := 5 ^ j) (by positivity) k
    exact ⟨c, by rw [c]; exact step3 j k hk⟩
  refine ⟨first, fun C => ?_⟩
  -- choose `j ≥ C`
  obtain ⟨j, hj⟩ := exists_nat_ge C
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * √((5 ^ j : ℕ) : ℝ))
  obtain ⟨c, h⟩ := first j k hk
  refine ⟨points (5 ^ j) k, ?_⟩
  have k0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have n0 : (0 : ℝ) < #(points (5 ^ j) k) := by rw [c]; push_cast; positivity
  have h' : ((j : ℝ) + 1) * #(points (5 ^ j) k) ≤ #(apart (points (5 ^ j) k) 1) := by
    exact_mod_cast h
  nlinarith

end Arche.Lessons.Next.N10Incidence.GridDistances
