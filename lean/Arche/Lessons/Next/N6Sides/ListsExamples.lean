import Arche.Lessons.Next.N6Sides.Lists
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Numbers that are left when a list is struck out

The squares, the triangular numbers, the powers of two and the multiples of an irrational number,
each read from the other side of the staircase of `cat.sides.two-lists`.
-/

namespace Arche.Lessons.Next.N6Sides.ListsExamples

open Lists

/-- The map `f` that belongs to the struck out list `b n = (n + 1) + G n`: its value at `m` is the
least `y` with `m ≤ G y`, and the `m`-th number that is left is `m + f m`. -/
theorem left_formula {b G : ℕ → ℕ} (hG : ∀ n, b n = (n + 1) + G n) (hb : StrictMono b)
    (hgap : ∀ n, 1 ≤ n → b n + 1 < b (n + 1)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ k, IsLeast {y | m ≤ G y} k ∧
      Nat.nth (· ∈ {n | 1 ≤ n ∧ n ∉ Set.range b}) (m - 1) = m + k := by
  have hAB : {n | 1 ≤ n ∧ n ∉ Set.range b} ∪ Set.range b = {n | 1 ≤ n} := by
    ext N
    constructor
    · rintro (h | ⟨n, rfl⟩)
      · exact h.1
      · change 1 ≤ b n
        rw [hG]; omega
    · intro h
      by_cases h' : N ∈ Set.range b
      · exact Or.inr h'
      · exact Or.inl ⟨h, h'⟩
  have hd : Disjoint {n | 1 ≤ n ∧ n ∉ Set.range b} (Set.range b) :=
    Set.disjoint_left.2 fun _ h => h.2
  have e : b = fun n => (n + 1) + G n := funext hG
  obtain ⟨f, -, hf, hn⟩ := left_over (G := G) hAB hd (left_infinite hb hgap) ⟨e ▸ hb, by rw [← e]⟩
  exact ⟨f m, ⟨(hf m _).1 le_rfl, fun y hy => (hf m y).2 hy⟩, hn m hm⟩

/-- A number with the property such that no smaller one has it is the least one. -/
theorem least_eq {G : ℕ → ℕ} {m k c : ℕ} (h : IsLeast {y | m ≤ G y} k) (hc : m ≤ G c)
    (hlt : ∀ j < c, G j < m) : k = c := by
  refine le_antisymm (h.2 hc) (not_lt.1 fun hk => ?_)
  have h1 : m ≤ G k := h.1
  have := hlt k hk
  omega

/-! ### The squares -/

/-- The positive integers that are not squares. -/
def NonSquare (n : ℕ) : Prop := 1 ≤ n ∧ ¬ IsSquare n

theorem nonSquare_eq : NonSquare = (· ∈ {n | 1 ≤ n ∧ n ∉ Set.range fun n : ℕ => (n + 1) ^ 2}) := by
  funext N
  refine propext ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    exact h.2 ⟨n + 1, sq _⟩
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := by rintro rfl; exact absurd h.1 (by norm_num)
    exact h.2 ⟨r - 1, by dsimp only; rw [Nat.sub_add_cancel (by omega), sq]⟩

/-- Steps 1 and 2: the squares are `n + g (n - 1)` with `g y = y² + y`, and `f m` is the integer
`k ≥ 1` with `k² - k < m ≤ k² + k`. -/
theorem nonSquare_formula {m : ℕ} (hm : 1 ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ ((k : ℤ) ^ 2 - k < m ∧ (m : ℤ) ≤ k ^ 2 + k) ∧
      Nat.nth NonSquare (m - 1) = m + k := by
  obtain ⟨k, hk, hn⟩ := left_formula (b := fun n => (n + 1) ^ 2) (G := fun y => y ^ 2 + y)
    (fun n => by ring) (strictMono_nat_of_lt_succ fun n =>
      Nat.pow_lt_pow_left (Nat.lt_succ_self (n + 1)) (by norm_num))
    (fun n h => by nlinarith) hm
  rw [← nonSquare_eq] at hn
  have h1 : m ≤ k ^ 2 + k := hk.1
  have hk0 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at h1; omega
    · exact h
  refine ⟨k, hk0, ⟨?_, by exact_mod_cast h1⟩, hn⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h2 : ¬ m ≤ j ^ 2 + j := fun h => by
    have := hk.2 h
    omega
  have h3 : ((j ^ 2 + j : ℕ) : ℤ) < m := by exact_mod_cast not_le.1 h2
  push_cast at h3 ⊢
  linarith

/-- `k` is an integer nearest to `x`. -/
def IsNearest (x : ℝ) (k : ℤ) : Prop := ∀ j : ℤ, |x - k| ≤ |x - j|

/-- Step 3: the bounds give `k - 1/2 < √m < k + 1/2`. -/
theorem sqrt_near {m : ℕ} {k : ℤ} (hk : 1 ≤ k) (h1 : k ^ 2 - k < m) (h2 : (m : ℤ) ≤ k ^ 2 + k) :
    |√(m : ℝ) - k| < 1 / 2 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1' : (k : ℝ) ^ 2 - k + 1 ≤ m := by exact_mod_cast h1
  have h2' : (m : ℝ) ≤ k ^ 2 + k := by exact_mod_cast h2
  have h3 : (k : ℝ) - 1 / 2 < √m := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have h4 : √(m : ℝ) < k + 1 / 2 := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  rw [abs_lt]
  constructor <;> linarith

/-- An integer at a distance less than `1/2` is the only nearest one. -/
theorem nearest_iff {x : ℝ} {K : ℤ} (h : |x - K| < 1 / 2) (k : ℤ) : IsNearest x k ↔ k = K := by
  have far : ∀ j : ℤ, j ≠ K → 1 / 2 < |x - j| := fun j hj => by
    have h1 : (1 : ℝ) ≤ |(K : ℝ) - j| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hj.symm)
    have h2 := abs_sub_le (K : ℝ) x j
    rw [abs_sub_comm (K : ℝ) x] at h2
    linarith
  constructor
  · intro hk
    by_contra hne
    have := far k hne
    have := hk K
    linarith
  · rintro rfl j
    by_cases hj : j = k
    · rw [hj]
    · exact (h.trans (far j hj)).le

/-- `cat.sides.non-squares.proof`. For `m ≥ 1` there is exactly one integer nearest to `√m`, it is
the integer `k ≥ 1` with `k² - k < m ≤ k² + k`, and the `m`-th positive integer that is not a
square is `m + k`. The hundredth is `110` and the thousandth is `1032`. -/
theorem non_squares :
    (∀ m : ℕ, 1 ≤ m → (∃! k : ℤ, IsNearest √(m : ℝ) k) ∧
      ∀ k : ℤ, IsNearest √(m : ℝ) k →
        (Nat.nth NonSquare (m - 1) : ℤ) = m + k ∧
        ∀ j : ℤ, (1 ≤ j ∧ j ^ 2 - j < m ∧ (m : ℤ) ≤ j ^ 2 + j) ↔ j = k) ∧
    Nat.nth NonSquare 99 = 110 ∧ Nat.nth NonSquare 999 = 1032 := by
  have main : ∀ m : ℕ, 1 ≤ m → (∃! k : ℤ, IsNearest √(m : ℝ) k) ∧
      ∀ k : ℤ, IsNearest √(m : ℝ) k →
        (Nat.nth NonSquare (m - 1) : ℤ) = m + k ∧
        ∀ j : ℤ, (1 ≤ j ∧ j ^ 2 - j < m ∧ (m : ℤ) ≤ j ^ 2 + j) ↔ j = k := fun m hm => by
    obtain ⟨K, hK, ⟨h1, h2⟩, hn⟩ := nonSquare_formula hm
    have hnear := nearest_iff (sqrt_near (k := K) (by exact_mod_cast hK) h1 h2)
    refine ⟨⟨K, (hnear _).2 rfl, fun k hk => (hnear k).1 hk⟩, fun k hk => ?_⟩
    obtain rfl := (hnear k).1 hk
    refine ⟨by exact_mod_cast hn, fun j => ⟨fun h => ?_, ?_⟩⟩
    · exact (hnear j).1 ((nearest_iff (sqrt_near h.1 h.2.1 h.2.2) j).2 rfl)
    · rintro rfl
      exact ⟨by exact_mod_cast hK, h1, h2⟩
  have value : ∀ (m : ℕ) (j : ℤ), 1 ≤ m → 1 ≤ j → j ^ 2 - j < m → (m : ℤ) ≤ j ^ 2 + j →
      (Nat.nth NonSquare (m - 1) : ℤ) = m + j := fun m j hm h0 h1 h2 => by
    obtain ⟨⟨k, hk, -⟩, h⟩ := main m hm
    obtain ⟨h3, h4⟩ := h k hk
    rw [h3, (h4 j).1 ⟨h0, h1, h2⟩]
  refine ⟨main, ?_, ?_⟩
  · have := value 100 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this
    exact_mod_cast this
  · have := value 1000 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this
    exact_mod_cast this

/-! ### The false count -/

instance : DecidablePred NonSquare := fun n => inferInstanceAs (Decidable (1 ≤ n ∧ ¬ IsSquare n))

/-- The positive squares below `a`. -/
def squaresBelow (a : ℕ) : Finset ℕ := (Finset.range a).filter fun n => 1 ≤ n ∧ IsSquare n

/-- Step 2: the `m`-th number that is no square is `m` plus the number of squares below it. -/
theorem nonSquare_count {m : ℕ} (hm : 1 ≤ m) :
    Nat.nth NonSquare (m - 1) = m + (squaresBelow (Nat.nth NonSquare (m - 1))).card := by
  have hAB : {n | NonSquare n} ∪ {n | 1 ≤ n ∧ IsSquare n} = {n | 1 ≤ n} := by
    ext N
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases h' : IsSquare N
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl ⟨h, h'⟩
  have hd : Disjoint {n | NonSquare n} {n | 1 ≤ n ∧ IsSquare n} :=
    Set.disjoint_left.2 fun _ h h' => h.2 h'.2
  have hA : {n | NonSquare n}.Infinite := by
    rw [nonSquare_eq]
    exact left_infinite (strictMono_nat_of_lt_succ fun n =>
      Nat.pow_lt_pow_left (Nat.lt_succ_self (n + 1)) (by norm_num)) fun n h => by nlinarith
  have h := sub_eq_count hAB hd hA (m - 1)
  rw [Nat.sub_add_cancel hm, Nat.count_eq_card_filter_range] at h
  refine h.trans ?_
  congr 2
  ext n
  simp only [squaresBelow, Finset.mem_filter]
  rfl

theorem nth_of_count {a i : ℕ} (ha : NonSquare a) (h : Nat.count NonSquare a = i) :
    Nat.nth NonSquare i = a := by
  subst h; exact Nat.nth_count ha

/-- `cat.sides.false-count.witness`. The formula `m + ⌊√m⌋` fails for `m = 3`: the numbers that are
not squares begin `2, 3, 5`, and the formula gives `4`, which is a square. The `m`-th number that
is no square is `m` plus the number of squares below it: two squares lie below `5` and one below
`3`. For `m = 1` and `m = 2` the formula is right. -/
theorem false_count :
    (¬ ∀ m : ℕ, 1 ≤ m → Nat.nth NonSquare (m - 1) = m + ⌊√(m : ℝ)⌋₊) ∧
    (Nat.nth NonSquare 0 = 2 ∧ Nat.nth NonSquare 1 = 3 ∧ Nat.nth NonSquare 2 = 5) ∧
    (3 + ⌊√(3 : ℝ)⌋₊ = 4 ∧ IsSquare 4) ∧
    (∀ m : ℕ, 1 ≤ m →
      Nat.nth NonSquare (m - 1) = m + (squaresBelow (Nat.nth NonSquare (m - 1))).card) ∧
    (squaresBelow 5 = {1, 4} ∧ squaresBelow 3 = {1}) ∧
    (1 + ⌊√(1 : ℝ)⌋₊ = 2 ∧ 2 + ⌊√(2 : ℝ)⌋₊ = 3) := by
  have h0 : Nat.nth NonSquare 0 = 2 := nth_of_count (by decide +kernel) (by decide +kernel)
  have h1 : Nat.nth NonSquare 1 = 3 := nth_of_count (by decide +kernel) (by decide +kernel)
  have h2 : Nat.nth NonSquare 2 = 5 := nth_of_count (by decide +kernel) (by decide +kernel)
  have fl : ∀ x : ℝ, 1 ≤ x → x < 4 → ⌊√x⌋₊ = 1 := fun x hx hx' => by
    rw [Nat.floor_eq_iff (Real.sqrt_nonneg x)]
    refine ⟨by rw [Nat.cast_one]; exact Real.one_le_sqrt.2 hx, ?_⟩
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
    exact hx'
  have f3 : ⌊√(3 : ℝ)⌋₊ = 1 := fl 3 (by norm_num) (by norm_num)
  refine ⟨fun h => ?_, ⟨h0, h1, h2⟩, ⟨by rw [f3], ⟨2, rfl⟩⟩, fun m hm => nonSquare_count hm,
    ⟨by decide +kernel, by decide +kernel⟩, by rw [fl 1 le_rfl (by norm_num)],
    by rw [fl 2 (by norm_num) (by norm_num)]⟩
  have h3 := h 3 (by norm_num)
  have h4 : ⌊√((3 : ℕ) : ℝ)⌋₊ = 1 := by exact_mod_cast f3
  rw [h4] at h3
  norm_num at h3
  omega

/-! ### Triangular numbers, powers of two, multiples of an irrational number -/

theorem triangle (n : ℕ) : (n + 1) * (n + 2) / 2 = (n + 1) + n * (n + 1) / 2 := by
  rw [show (n + 1) * (n + 2) = n * (n + 1) + (n + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ (by norm_num)]
  exact Nat.add_comm _ _

/-- The numbers that are left in (a): the positive integers that are not `n (n + 1) / 2`. -/
def LeftA (N : ℕ) : Prop := N ∈ {N | 1 ≤ N ∧ N ∉ Set.range fun n : ℕ => (n + 1) * (n + 2) / 2}

/-- The numbers that are left in (b): the positive integers that are not powers of `2`. -/
def LeftB (N : ℕ) : Prop := N ∈ {N | 1 ≤ N ∧ N ∉ Set.range fun n : ℕ => 2 ^ n}

/-- Step 1. -/
theorem formulaA {m : ℕ} (hm : 1 ≤ m) :
    ∃ k, IsLeast {k : ℕ | m ≤ k * (k + 1) / 2} k ∧ Nat.nth LeftA (m - 1) = m + k := by
  have hs : ∀ n : ℕ, (n + 1 + 1) * (n + 1 + 2) / 2 = (n + 1) * (n + 2) / 2 + (n + 2) := fun n => by
    rw [triangle (n + 1)]; exact Nat.add_comm _ _
  exact left_formula (b := fun n => (n + 1) * (n + 2) / 2) (G := fun y => y * (y + 1) / 2) triangle
    (strictMono_nat_of_lt_succ fun n => by have := hs n; omega)
    (fun n h => by have := hs n; omega) hm

/-- Step 2. -/
theorem formulaB {m : ℕ} (hm : 1 ≤ m) :
    ∃ k, IsLeast {k : ℕ | m ≤ 2 ^ k - k - 1} k ∧ Nat.nth LeftB (m - 1) = m + k := by
  refine left_formula (b := fun n => 2 ^ n) (G := fun y => 2 ^ y - y - 1) (fun n => ?_)
    (pow_right_strictMono₀ (by norm_num)) (fun n h => ?_) hm
  · have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  · have : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem valueA {m : ℕ} (c : ℕ) (hm : 1 ≤ m) (hc : m ≤ c * (c + 1) / 2)
    (hlt : ∀ j < c, j * (j + 1) / 2 < m) : Nat.nth LeftA (m - 1) = m + c := by
  obtain ⟨k, hk, h⟩ := formulaA hm
  rw [h, least_eq (G := fun k => k * (k + 1) / 2) hk hc hlt]

theorem valueB {m : ℕ} (c : ℕ) (hm : 1 ≤ m) (hc : m ≤ 2 ^ c - c - 1)
    (hlt : ∀ j < c, 2 ^ j - j - 1 < m) : Nat.nth LeftB (m - 1) = m + c := by
  obtain ⟨k, hk, h⟩ := formulaB hm
  rw [h, least_eq (G := fun k => 2 ^ k - k - 1) hk hc hlt]

section Irrational

variable {α : ℝ}

/-- `⌊m α⌋ = m + ⌊m (α - 1)⌋`. -/
theorem floor_split (hα : 1 < α) (m : ℕ) : ⌊m * α⌋₊ = m + ⌊m * (α - 1)⌋₊ := by
  have h : (m : ℝ) * α = m * (α - 1) + m := by ring
  rw [h, Nat.floor_add_natCast (mul_nonneg m.cast_nonneg (by linarith)), Nat.add_comm]

/-- The numbers that are kept are different. -/
theorem kept_mono (hα : 1 < α) : StrictMono fun m : ℕ => ⌊m * α⌋₊ := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have h : (m : ℝ) * α + (1 : ℕ) ≤ (m + 1 : ℕ) * α := by push_cast; linarith
  have h0 : (0 : ℝ) ≤ m * α := mul_nonneg m.cast_nonneg (by linarith)
  have := Nat.floor_mono h
  rw [Nat.floor_add_natCast h0] at this
  exact this

theorem floor_staircase (hα : 1 < α) : Staircase fun m : ℕ => ⌊m * (α - 1)⌋₊ := by
  have ha : 0 < α - 1 := by linarith
  refine ⟨by simp, fun m => Nat.floor_mono ?_, fun y => ?_⟩
  · push_cast; linarith
  · obtain ⟨m, hm⟩ := exists_nat_gt (((y + 1 : ℕ) : ℝ) / (α - 1))
    exact ⟨m, Nat.le_floor ((div_lt_iff₀ ha).1 hm).le⟩

/-- `f m ≤ y` means `m a < y + 1`, and since `(y + 1) / a` is not an integer, the greatest such `m`
is `⌊(y + 1) / a⌋`. -/
theorem floor_other (hα : 1 < α) (hi : Irrational α) :
    IsOther (fun m : ℕ => ⌊m * (α - 1)⌋₊) fun y => ⌊((y + 1 : ℕ) : ℝ) / (α - 1)⌋₊ := by
  have ha : 0 < α - 1 := by linarith
  have hia : Irrational (α - 1) := by simpa using hi.sub_natCast 1
  intro y
  have h1 : ∀ m : ℕ, ⌊m * (α - 1)⌋₊ ≤ y ↔ (m : ℝ) < ((y + 1 : ℕ) : ℝ) / (α - 1) := fun m => by
    rw [← Nat.lt_succ_iff, Nat.floor_lt (mul_nonneg m.cast_nonneg ha.le), lt_div_iff₀ ha]
  have h0 : 0 ≤ ((y + 1 : ℕ) : ℝ) / (α - 1) := div_nonneg (Nat.cast_nonneg _) ha.le
  have hirr : Irrational (((y + 1 : ℕ) : ℝ) / (α - 1)) := hia.natCast_div (Nat.succ_ne_zero y)
  refine ⟨(h1 _).2 (lt_of_le_of_ne (Nat.floor_le h0) (hirr.ne_nat _).symm), fun m hm => ?_⟩
  exact Nat.le_floor ((h1 m).1 hm).le

/-- Step 3: the `n`-th number that is struck out is `⌊n β⌋` with `β = α / (α - 1)`. -/
theorem formulaC (hα : 1 < α) (hi : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    Nat.nth (fun N => 1 ≤ N ∧ ¬ ∃ m : ℕ, 1 ≤ m ∧ ⌊m * α⌋₊ = N) (n - 1) = ⌊n * (α / (α - 1))⌋₊ := by
  have ha : 0 < α - 1 := by linarith
  have hr : Set.range (fun m : ℕ => (m + 1) + ⌊((m + 1 : ℕ) : ℝ) * (α - 1)⌋₊) =
      {N | ∃ m : ℕ, 1 ≤ m ∧ ⌊m * α⌋₊ = N} := by
    ext N
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m + 1, by omega, floor_split hα _⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨m - 1, ?_⟩
      simp only [Nat.sub_add_cancel hm]
      exact (floor_split hα m).symm
  have hAB : {N | ∃ m : ℕ, 1 ≤ m ∧ ⌊m * α⌋₊ = N} ∪
      {N | 1 ≤ N ∧ ¬ ∃ m : ℕ, 1 ≤ m ∧ ⌊m * α⌋₊ = N} = {N | 1 ≤ N} := by
    ext N
    constructor
    · rintro (⟨m, hm, rfl⟩ | h)
      · change 1 ≤ ⌊m * α⌋₊
        rw [floor_split hα]; omega
      · exact h.1
    · intro h
      by_cases h' : ∃ m : ℕ, 1 ≤ m ∧ ⌊m * α⌋₊ = N
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
  have h := runs_nth (second_runs (floor_staircase hα) (floor_other hα hi) hAB
    (Set.disjoint_left.2 fun _ h h' => h'.2 h) hr) (n - 1)
  refine h.symm.trans ?_
  have e : (n : ℝ) * (α / (α - 1)) = n / (α - 1) + n := by
    field_simp
    ring
  rw [e, Nat.floor_add_natCast (div_nonneg n.cast_nonneg ha.le), Nat.sub_add_cancel hn,
    Nat.add_comm]

end Irrational

/-- `x.cat.sides.struck-out.solution`. (a) The `m`-th positive integer that is not of the form
`n (n + 1) / 2` is `m + k`, where `k` is the least natural number with `m ≤ k (k + 1) / 2`; the
numbers begin `2, 4, 5, 7, 8, 9, 11`. (b) The `m`-th one that is not a power of `2` is `m + k`,
where `k` is the least natural number with `m ≤ 2 ^ k - k - 1`; the numbers begin `3, 5, 6, 7, 9`,
with `k = 2, 3, 3, 3, 4`. (c) For an irrational `α > 1` the numbers `⌊m α⌋` are different, and the
`n`-th positive integer that is not among them is `⌊n α / (α - 1)⌋`. -/
theorem struck_out :
    ((∀ m, 1 ≤ m → ∃ k, IsLeast {k : ℕ | m ≤ k * (k + 1) / 2} k ∧ Nat.nth LeftA (m - 1) = m + k) ∧
      (List.range 7).map (Nat.nth LeftA) = [2, 4, 5, 7, 8, 9, 11]) ∧
    ((∀ m, 1 ≤ m → ∃ k, IsLeast {k : ℕ | m ≤ 2 ^ k - k - 1} k ∧ Nat.nth LeftB (m - 1) = m + k) ∧
      (List.range 5).map (Nat.nth LeftB) = [1 + 2, 2 + 3, 3 + 3, 4 + 3, 5 + 4]) ∧
    (∀ α : ℝ, 1 < α → Irrational α → (StrictMono fun m : ℕ => ⌊m * α⌋₊) ∧
      ∀ n : ℕ, 1 ≤ n →
        Nat.nth (fun N => 1 ≤ N ∧ ¬ ∃ m : ℕ, 1 ≤ m ∧ ⌊m * α⌋₊ = N) (n - 1) =
          ⌊n * (α / (α - 1))⌋₊) := by
  refine ⟨⟨fun m hm => formulaA hm, ?_⟩, ⟨fun m hm => formulaB hm, ?_⟩,
    fun α hα hi => ⟨kept_mono hα, fun n hn => formulaC hα hi hn⟩⟩
  · have h1 := valueA (m := 1) 1 (by decide) (by decide) (by decide)
    have h2 := valueA (m := 2) 2 (by decide) (by decide) (by decide)
    have h3 := valueA (m := 3) 2 (by decide) (by decide) (by decide)
    have h4 := valueA (m := 4) 3 (by decide) (by decide) (by decide)
    have h5 := valueA (m := 5) 3 (by decide) (by decide) (by decide)
    have h6 := valueA (m := 6) 3 (by decide) (by decide) (by decide)
    have h7 := valueA (m := 7) 4 (by decide) (by decide) (by decide)
    norm_num at h1 h2 h3 h4 h5 h6 h7
    simp [List.range_succ, h1, h2, h3, h4, h5, h6, h7]
  · have h1 := valueB (m := 1) 2 (by decide) (by decide) (by decide)
    have h2 := valueB (m := 2) 3 (by decide) (by decide) (by decide)
    have h3 := valueB (m := 3) 3 (by decide) (by decide) (by decide)
    have h4 := valueB (m := 4) 3 (by decide) (by decide) (by decide)
    have h5 := valueB (m := 5) 4 (by decide) (by decide) (by decide)
    norm_num at h1 h2 h3 h4 h5
    simp [List.range_succ, h1, h2, h3, h4, h5]

end Arche.Lessons.Next.N6Sides.ListsExamples
