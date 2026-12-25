import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.PNat.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.LeastUpperBounds

/-!
Certificates for the drills of `library/drills/ana.line.supremum.yaml`.

`IsLUB S s` says that `s` is the least upper bound of `S`: it is an upper bound, and it is at most
every upper bound. `IsGLB S s` says the same of the greatest lower bound. Each is unique if it exists.
-/

/-- For each `ε > 0` some `1 / n` with `n ≥ 1` is smaller than `ε`. -/
theorem exists_small {ε : ℝ} (h : 0 < ε) : ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
  exact ⟨n + 1, n.succ_pos, by exact_mod_cast hn⟩

/-- The least upper bound of all `c - 1 / n` with `n = 1, 2, 3, …` is `c`. -/
theorem isLUB_sub_one_div (c : ℝ) : IsLUB {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = c - 1 / n} c := by
  constructor
  · rintro _ ⟨n, _, rfl⟩
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  · intro b hb
    by_contra hlt
    obtain ⟨n, hn, h⟩ := exists_small (sub_pos.2 (not_le.1 hlt))
    have := hb ⟨n, hn, rfl⟩
    linarith

/-! ### The lowest ceiling -/

/-- Drill `ana.line.supremum/find-them`. The least upper bounds are `5`, `9` and `3`. All `5 - 1 / n`
are below `5` and come as near to it as one likes; `6x - x² = 9 - (x - 3)²`, and `9` is the largest of
these values, taken only at `x = 3`; and `x² < 3x` means `0 < x < 3`. -/
theorem find_them :
    (IsLUB {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 5 - 1 / n} 5 ∧
      IsLUB {y : ℝ | ∃ x : ℝ, y = 6 * x - x ^ 2} 9 ∧
      IsLUB {x : ℝ | x ^ 2 < 3 * x} 3) ∧
    (∀ n : ℕ, 0 < n → (5 - 1 / n : ℝ) < 5) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ 5 - ε < 5 - 1 / (n : ℝ)) ∧
    (∀ x : ℝ, 6 * x - x ^ 2 = 9 - (x - 3) ^ 2) ∧
    (∀ x : ℝ, 6 * x - x ^ 2 = 9 ↔ x = 3) ∧
    (∀ x : ℝ, x ^ 2 < 3 * x ↔ 0 < x ∧ x < 3) := by
  have h3 : ∀ x : ℝ, x ^ 2 < 3 * x ↔ 0 < x ∧ x < 3 := by
    intro x
    constructor
    · intro h
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x - 3)]
    · rintro ⟨h1, h2⟩
      nlinarith
  refine ⟨⟨isLUB_sub_one_div 5, IsGreatest.isLUB ⟨⟨3, by norm_num⟩, ?_⟩, ?_⟩, fun n hn => ?_,
    fun ε hε => ?_, fun x => by ring, fun x => ⟨fun h => ?_, ?_⟩, h3⟩
  · rintro _ ⟨x, rfl⟩
    nlinarith [sq_nonneg (x - 3)]
  · have : {x : ℝ | x ^ 2 < 3 * x} = Set.Ioo 0 3 := Set.ext h3
    rw [this]
    exact isLUB_Ioo (by norm_num)
  · have : (0 : ℝ) < 1 / n := by positivity
    linarith
  · obtain ⟨n, hn, h⟩ := exists_small hε
    exact ⟨n, hn, by linarith⟩
  · have : (x - 3) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · rintro rfl
    norm_num

/-- A set of real numbers contains its least upper bound. -/
def ContainsLUB (S : Set ℝ) : Prop := ∃ s, IsLUB S s ∧ s ∈ S

/-- Drill `ana.line.supremum/contains-it`. The numbers `1 / n` (option 0) and all `x` with `x² ≤ 2`
(option 2) contain their least upper bound, the numbers `1 - 1 / n` (option 1) and all fractions `x`
with `x² ≤ 2` (option 3) do not. The largest elements in the first two cases are `1` and `√2`; in the
others the least upper bounds are `1` and `√2`. No `1 - 1 / n` is `1`, `√2` is not a fraction, and there
are fractions below `√2` as near to it as one likes. -/
theorem contains_it :
    let A : Set ℝ := {x | ∃ n : ℕ, 0 < n ∧ x = 1 / n}
    let B : Set ℝ := {x | ∃ n : ℕ, 0 < n ∧ x = 1 - 1 / n}
    let C : Set ℝ := {x | x ^ 2 ≤ 2}
    let D : Set ℝ := {x | (∃ q : ℚ, (q : ℝ) = x) ∧ x ^ 2 ≤ 2}
    (ContainsLUB A ∧ ¬ ContainsLUB B ∧ ContainsLUB C ∧ ¬ ContainsLUB D) ∧
    (IsGreatest A 1 ∧ IsGreatest C (√2)) ∧
    (IsLUB B 1 ∧ (1 : ℝ) ∉ B ∧ IsLUB D (√2) ∧ √2 ∉ D) ∧
    (¬ ∃ q : ℚ, (q : ℝ) = √2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, √2 - ε < q ∧ (q : ℝ) < √2) := by
  intro A B C D
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) < √2 := by positivity
  have hA : IsGreatest A 1 := by
    refine ⟨⟨1, one_pos, by norm_num⟩, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_one (by linarith)).2 this
  have hC : IsGreatest C (√2) := ⟨hs.le, fun x hx => Real.le_sqrt_of_sq_le hx⟩
  have hB : IsLUB B 1 := isLUB_sub_one_div 1
  have hB' : (1 : ℝ) ∉ B := by
    rintro ⟨n, hn, h⟩
    have : (0 : ℝ) < 1 / n := by positivity
    linarith
  have hq : ¬ ∃ q : ℚ, (q : ℝ) = √2 := fun ⟨q, h⟩ => irrational_sqrt_two ⟨q, h⟩
  have hD : IsLUB D (√2) := by
    refine ⟨fun x hx => hC.2 hx.2, fun b hb => ?_⟩
    by_contra hlt
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (max_lt (not_le.1 hlt) h0)
    have h3 := (max_lt_iff.1 h1)
    have : (q : ℝ) ≤ b := hb ⟨⟨q, rfl⟩, by nlinarith⟩
    linarith
  have hD' : √2 ∉ D := fun h => hq h.1
  refine ⟨⟨⟨1, hA.isLUB, hA.1⟩, ?_, ⟨_, hC.isLUB, hC.1⟩, ?_⟩, ⟨hA, hC⟩, ⟨hB, hB', hD, hD'⟩, hq,
    fun ε hε => exists_rat_btwn (by linarith)⟩
  · rintro ⟨s, h1, h2⟩
    exact hB' (h1.unique hB ▸ h2)
  · rintro ⟨s, h1, h2⟩
    exact hD' (h1.unique hD ▸ h2)

/-- Drill `ana.line.supremum/empty-set`. The upper bounds of the empty set are all real numbers
(option 3), so not none (option 0), not only `0` (option 1) and not only those that are at least `0`
(option 2); `-1` is one of them. A number `b` fails to be an upper bound of a set exactly if some
element is greater than `b`. The empty set has no least upper bound among the real numbers. -/
theorem empty_set :
    (upperBounds (∅ : Set ℝ) ≠ ∅ ∧ upperBounds (∅ : Set ℝ) ≠ {0} ∧
      upperBounds (∅ : Set ℝ) ≠ {b | 0 ≤ b} ∧ upperBounds (∅ : Set ℝ) = Set.univ) ∧
    (-1 : ℝ) ∈ upperBounds (∅ : Set ℝ) ∧
    (∀ (S : Set ℝ) (b : ℝ), b ∉ upperBounds S ↔ ∃ x ∈ S, b < x) ∧
    ¬ ∃ s : ℝ, IsLUB ∅ s := by
  have h : (-1 : ℝ) ∈ upperBounds (∅ : Set ℝ) := by simp
  refine ⟨⟨fun e => ?_, fun e => ?_, fun e => ?_, upperBounds_empty⟩, h, fun S b => ?_, ?_⟩
  · rw [e] at h; exact h
  · rw [e] at h; norm_num at h
  · rw [e] at h; norm_num at h
  · simp [mem_upperBounds]
  · rintro ⟨s, hs⟩
    have : s ≤ s - 1 := hs.2 (by simp)
    linarith

/-! ### One comparison for all -/

/-- Drill `ana.line.supremum/all-below-five`. The answer is no: all numbers less than `5` are a
non-empty set whose least upper bound is `5`. What one gets for every such set is a least upper bound
that is at most `5`, for `5` is an upper bound. -/
theorem all_below_five :
    (¬ ∀ (S : Set ℝ) (s : ℝ), S.Nonempty → (∀ x ∈ S, x < 5) → IsLUB S s → s < 5) ∧
    (∀ S : Set ℝ, S.Nonempty → (∀ x ∈ S, x < 5) →
      5 ∈ upperBounds S ∧ ∃ s, IsLUB S s ∧ s ≤ 5) ∧
    IsLUB {x : ℝ | x < 5} 5 := by
  have h5 : IsLUB {x : ℝ | x < 5} 5 := isLUB_Iio
  refine ⟨fun h => lt_irrefl _ (h _ 5 ⟨0, by norm_num⟩ (fun _ hx => hx) h5), fun S hS h => ?_, h5⟩
  have hb : 5 ∈ upperBounds S := fun x hx => (h x hx).le
  obtain ⟨s, hs⟩ := Real.exists_isLUB hS ⟨5, hb⟩
  exact ⟨hb, s, hs, hs.2 hb⟩

/-- Drill `ana.line.supremum/someone-above`. The answer is yes, in every ordered set, also if some
elements cannot be compared: `sup T` is an upper bound of `S`, so `sup S ≤ sup T`. -/
theorem someone_above {P : Type*} [PartialOrder P] (S T : Set P) (s t : P)
    (hS : IsLUB S s) (hT : IsLUB T t) (h : ∀ x ∈ S, ∃ y ∈ T, x ≤ y) :
    t ∈ upperBounds S ∧ s ≤ t := by
  have hb : t ∈ upperBounds S := fun x hx =>
    let ⟨_, hy, hxy⟩ := h x hx
    hxy.trans (hT.1 hy)
  exact ⟨hb, hS.2 hb⟩

/-- All `a + b` are at most `c` exactly if `sup A + sup B ≤ c`. -/
theorem add_le_iff {A B : Set ℝ} {s t : ℝ} (hA : IsLUB A s) (hB : IsLUB B t) (c : ℝ) :
    (∀ a ∈ A, ∀ b ∈ B, a + b ≤ c) ↔ s + t ≤ c := by
  constructor
  · intro h
    have h1 : ∀ b ∈ B, s ≤ c - b := fun b hb => hA.2 fun a ha => by linarith [h a ha b hb]
    have h2 : t ≤ c - s := hB.2 fun b hb => by linarith [h1 b hb]
    linarith
  · intro h a ha b hb
    linarith [hA.1 ha, hB.1 hb]

/-- Drill `ana.line.supremum/sums-and-differences`. For all sets `A`, `B` with `inf A = -1`,
`sup A = 3`, `inf B = 2`, `sup B = 5` the three numbers are `8`, `1` and `-6`. There are such sets.
For all sets with bounds, `a + b ≤ c` for all `a`, `b` exactly if `sup A + sup B ≤ c`; the least upper
bound of the differences is `sup A - inf B`, and the greatest lower bound is `inf A - sup B`. -/
theorem sums_and_differences :
    (∀ A B : Set ℝ, IsGLB A (-1) → IsLUB A 3 → IsGLB B 2 → IsLUB B 5 →
      IsLUB {x | ∃ a ∈ A, ∃ b ∈ B, x = a + b} 8 ∧
      IsLUB {x | ∃ a ∈ A, ∃ b ∈ B, x = a - b} 1 ∧
      IsGLB {x | ∃ a ∈ A, ∃ b ∈ B, x = a - b} (-6)) ∧
    (∃ A B : Set ℝ, IsGLB A (-1) ∧ IsLUB A 3 ∧ IsGLB B 2 ∧ IsLUB B 5) ∧
    (∀ (A B : Set ℝ) (s t : ℝ), IsLUB A s → IsLUB B t →
      ∀ c, (∀ a ∈ A, ∀ b ∈ B, a + b ≤ c) ↔ s + t ≤ c) ∧
    (∀ (A B : Set ℝ) (s t : ℝ), IsLUB A s → IsGLB B t →
      IsLUB {x | ∃ a ∈ A, ∃ b ∈ B, x = a - b} (s - t)) ∧
    (∀ (A B : Set ℝ) (s t : ℝ), IsGLB A s → IsLUB B t →
      IsGLB {x | ∃ a ∈ A, ∃ b ∈ B, x = a - b} (s - t)) := by
  have hadd : ∀ (A B : Set ℝ) (s t : ℝ), IsLUB A s → IsLUB B t →
      IsLUB {x | ∃ a ∈ A, ∃ b ∈ B, x = a + b} (s + t) := by
    intro A B s t hA hB
    constructor
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact add_le_add (hA.1 ha) (hB.1 hb)
    · exact fun c hc => (add_le_iff hA hB c).1 fun a ha b hb => hc ⟨a, ha, b, hb, rfl⟩
  have hsub : ∀ (A B : Set ℝ) (s t : ℝ), IsLUB A s → IsGLB B t →
      IsLUB {x | ∃ a ∈ A, ∃ b ∈ B, x = a - b} (s - t) := by
    intro A B s t hA hB
    constructor
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact sub_le_sub (hA.1 ha) (hB.1 hb)
    · intro c hc
      have h1 : ∀ b ∈ B, s ≤ c + b := fun b hb => hA.2 fun a ha => by
        linarith [hc ⟨a, ha, b, hb, rfl⟩]
      have h2 : s - c ≤ t := hB.2 fun b hb => by linarith [h1 b hb]
      linarith
  have hsub' : ∀ (A B : Set ℝ) (s t : ℝ), IsGLB A s → IsLUB B t →
      IsGLB {x | ∃ a ∈ A, ∃ b ∈ B, x = a - b} (s - t) := by
    intro A B s t hA hB
    constructor
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact sub_le_sub (hA.1 ha) (hB.1 hb)
    · intro c hc
      have h1 : ∀ b ∈ B, c + b ≤ s := fun b hb => hA.2 fun a ha => by
        linarith [hc ⟨a, ha, b, hb, rfl⟩]
      have h2 : t ≤ s - c := hB.2 fun b hb => by linarith [h1 b hb]
      linarith
  refine ⟨fun A B h1 h2 h3 h4 => ⟨?_, ?_, ?_⟩, ⟨Set.Icc (-1) 3, Set.Icc 2 5,
    isGLB_Icc (by norm_num), isLUB_Icc (by norm_num), isGLB_Icc (by norm_num),
    isLUB_Icc (by norm_num)⟩, fun A B s t hA hB => add_le_iff hA hB, hsub, hsub'⟩
  · convert hadd A B _ _ h2 h4 using 1; norm_num
  · convert hsub A B _ _ h2 h3 using 1; norm_num
  · convert hsub' A B _ _ h1 h4 using 1; norm_num

/-- Drill `ana.line.supremum/products`. Line 0 follows from the assumptions. Line 1 does not: `A` and
`B` can both consist of `-1` and `-2`, with `s = t = -1`, `st = 1` and `(-2)(-2) = 4`. Line 2 follows from
line 1, and line 3 from line 2; there the products do have a least upper bound. If all numbers in
`A` and `B` are at least `0`, line 1 is right. -/
theorem products :
    (∀ (A B : Set ℝ) (s t : ℝ), IsLUB A s → IsLUB B t → ∀ x ∈ A, ∀ y ∈ B, x ≤ s ∧ y ≤ t) ∧
    (¬ ∀ (A B : Set ℝ) (s t : ℝ), A.Nonempty → B.Nonempty → IsLUB A s → IsLUB B t →
      ∀ x ∈ A, ∀ y ∈ B, x * y ≤ s * t) ∧
    (∀ (A B : Set ℝ) (s t : ℝ), (∀ x ∈ A, ∀ y ∈ B, x * y ≤ s * t) →
      s * t ∈ upperBounds {z | ∃ x ∈ A, ∃ y ∈ B, z = x * y}) ∧
    (∀ (A B : Set ℝ) (s t : ℝ), A.Nonempty → B.Nonempty →
      s * t ∈ upperBounds {z | ∃ x ∈ A, ∃ y ∈ B, z = x * y} →
      ∃ p, IsLUB {z | ∃ x ∈ A, ∃ y ∈ B, z = x * y} p ∧ p ≤ s * t) ∧
    (IsLUB ({-1, -2} : Set ℝ) (-1) ∧ (-1 : ℝ) * -1 = 1 ∧ (-2 : ℝ) * -2 = 4) ∧
    (∀ (A B : Set ℝ) (s t : ℝ), IsLUB A s → IsLUB B t → (∀ x ∈ A, 0 ≤ x) → (∀ y ∈ B, 0 ≤ y) →
      ∀ x ∈ A, ∀ y ∈ B, x * y ≤ s * t) := by
  have h1 : IsLUB ({-1, -2} : Set ℝ) (-1) := by
    refine IsGreatest.isLUB ⟨by simp, ?_⟩
    rintro x (rfl | rfl) <;> norm_num
  refine ⟨fun A B s t hA hB x hx y hy => ⟨hA.1 hx, hB.1 hy⟩, fun h => ?_, ?_, ?_,
    ⟨h1, by norm_num, by norm_num⟩, fun A B s t hA hB h0 h0' x hx y hy =>
      mul_le_mul (hA.1 hx) (hB.1 hy) (h0' y hy) ((h0 x hx).trans (hA.1 hx))⟩
  · have := h _ _ _ _ ⟨-1, by simp⟩ ⟨-1, by simp⟩ h1 h1 (-2) (by simp) (-2) (by simp)
    norm_num at this
  · rintro A B s t h _ ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy
  · rintro A B s t ⟨x, hx⟩ ⟨y, hy⟩ h
    have hne : {z | ∃ x ∈ A, ∃ y ∈ B, z = x * y}.Nonempty := ⟨x * y, x, hx, y, hy, rfl⟩
    obtain ⟨p, hp⟩ := Real.exists_isLUB hne ⟨_, h⟩
    exact ⟨p, hp, hp.2 h⟩

/-! ### Where nobody measures -/

/-- The positive whole numbers, to be ordered by divisibility. -/
structure ByDivisibility where
  /-- The number itself. -/
  val : ℕ
  /-- It is positive. -/
  pos : 0 < val

/-- The order by divisibility: `a ≤ b` means that `a` divides `b`. -/
instance : PartialOrder ByDivisibility where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ := dvd_trans
  le_antisymm := by
    rintro ⟨a, _⟩ ⟨b, _⟩ h1 h2
    obtain rfl : a = b := Nat.dvd_antisymm h1 h2
    rfl

/-- Drill `ana.line.supremum/divisibility`. In the positive whole numbers ordered by divisibility the
set of `4`, `6`, `10` has the least upper bound `60` and the greatest lower bound `2`. Its upper bounds
are the common multiples, and these are the multiples of `60`; its lower bounds are the common
divisors, and these are `1` and `2`. -/
theorem divisibility :
    let S : Set ByDivisibility := {⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨10, by norm_num⟩}
    (∀ a b : ByDivisibility, a ≤ b ↔ a.val ∣ b.val) ∧
    (IsLUB S ⟨60, by norm_num⟩ ∧ IsGLB S ⟨2, by norm_num⟩) ∧
    (∀ b, b ∈ upperBounds S ↔ 4 ∣ b.val ∧ 6 ∣ b.val ∧ 10 ∣ b.val) ∧
    (∀ b, b ∈ upperBounds S ↔ 60 ∣ b.val) ∧
    (∀ b, b ∈ lowerBounds S ↔ b.val ∣ 4 ∧ b.val ∣ 6 ∧ b.val ∣ 10) ∧
    (∀ b, b ∈ lowerBounds S ↔ b.val = 1 ∨ b.val = 2) ∧
    1 ∣ 2 := by
  intro S
  have hle : ∀ a b : ByDivisibility, a ≤ b ↔ a.val ∣ b.val := fun _ _ => Iff.rfl
  have hu : ∀ b, b ∈ upperBounds S ↔ 4 ∣ b.val ∧ 6 ∣ b.val ∧ 10 ∣ b.val := by
    intro b; simp [S, upperBounds, hle]
  have hl : ∀ b, b ∈ lowerBounds S ↔ b.val ∣ 4 ∧ b.val ∣ 6 ∧ b.val ∣ 10 := by
    intro b; simp [S, lowerBounds, hle]
  have hu' : ∀ b, b ∈ upperBounds S ↔ 60 ∣ b.val := by
    intro b; rw [hu]; omega
  have hl' : ∀ b, b ∈ lowerBounds S ↔ b.val = 1 ∨ b.val = 2 := by
    intro b
    rw [hl]
    constructor
    · rintro ⟨h1, h2, _⟩
      have h3 : b.val ∣ 2 := (Nat.dvd_sub h2 h1)
      exact (Nat.dvd_prime Nat.prime_two).1 h3
    · rintro (h | h) <;> rw [h] <;> norm_num
  refine ⟨hle, ⟨⟨(hu' _).2 (dvd_refl 60), fun b hb => (hu' b).1 hb⟩,
    ⟨(hl' _).2 (Or.inr rfl), fun b hb => ?_⟩⟩, hu, hu', hl, hl', one_dvd 2⟩
  rw [hle]
  rcases (hl' b).1 hb with h | h <;> rw [h]
  exact one_dvd 2

/-- Drill `ana.line.supremum/whole-numbers`. The answer is yes: a non-empty set `S` of whole numbers
with a real upper bound has a least upper bound among the real numbers, and it belongs to `S`. The
steps: some `n` in `S` is greater than `s - 1`; every whole number greater than `n` is at least `n + 1`
and so greater than `s`; and each such `n` is the largest element of `S` and equal to `s`. -/
theorem whole_numbers (S : Set ℤ) (hS : S.Nonempty)
    (hb : BddAbove ((fun n : ℤ => (n : ℝ)) '' S)) :
    (∃ s : ℝ, IsLUB ((fun n : ℤ => (n : ℝ)) '' S) s) ∧
    ∀ s : ℝ, IsLUB ((fun n : ℤ => (n : ℝ)) '' S) s →
      s ∈ (fun n : ℤ => (n : ℝ)) '' S ∧
      (∃ n ∈ S, s - 1 < n) ∧
      ∀ n ∈ S, s - 1 < n →
        (∀ m : ℤ, n < m → n + 1 ≤ m ∧ s < m) ∧ IsGreatest S n ∧ s = n := by
  refine ⟨Real.exists_isLUB (hS.image _) hb, fun s hs => ?_⟩
  have h1 : ∃ n ∈ S, s - 1 < (n : ℝ) := by
    obtain ⟨_, ⟨n, hn, rfl⟩, h, _⟩ := hs.exists_between (sub_one_lt s)
    exact ⟨n, hn, h⟩
  have h2 : ∀ n ∈ S, s - 1 < (n : ℝ) →
      (∀ m : ℤ, n < m → n + 1 ≤ m ∧ s < m) ∧ IsGreatest S n ∧ s = n := by
    intro n hn h
    have h3 : ∀ m : ℤ, n < m → n + 1 ≤ m ∧ s < m := by
      intro m hm
      have h4 : n + 1 ≤ m := hm
      have h5 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h4
      exact ⟨h4, by linarith⟩
    have h6 : IsGreatest S n := by
      refine ⟨hn, fun m hm => ?_⟩
      by_contra hlt
      exact absurd (hs.1 ⟨m, hm, rfl⟩) (not_le.2 (h3 m (not_le.1 hlt)).2)
    refine ⟨h3, h6, le_antisymm (hs.2 ?_) (hs.1 ⟨n, hn, rfl⟩)⟩
    rintro _ ⟨m, hm, rfl⟩
    exact Int.cast_le.2 (h6.2 hm)
  obtain ⟨n, hn, h⟩ := h1
  exact ⟨⟨n, hn, (h2 n hn h).2.2.symm⟩, ⟨n, hn, h⟩, h2⟩

/-- Drill `ana.line.supremum/refute-least`. In every ordered set, an upper bound `s` of `S` is not the
least one exactly if some upper bound `b` does not satisfy `s ≤ b` (option 2). Options 0, 1 and 3 do
not say this, already among the real numbers: each can hold although `s` is the least upper bound.
The notes: `2` is the least upper bound of all `x < 2` and not one of them; in a set with two or more
elements some element is not `s`, whatever `s` is; and among the real numbers there is always a greater
upper bound. If any two elements can be compared, `s ≤ b` fails exactly if `b < s`. -/
theorem refute_least :
    (∀ (P : Type*) [PartialOrder P] (S : Set P) (s : P), s ∈ upperBounds S →
      (¬ IsLUB S s ↔ ∃ b ∈ upperBounds S, ¬ s ≤ b)) ∧
    ((¬ ∀ (S : Set ℝ) (s : ℝ), s ∈ upperBounds S → (¬ IsLUB S s ↔ s ∉ S)) ∧
      (¬ ∀ (S : Set ℝ) (s : ℝ), s ∈ upperBounds S → (¬ IsLUB S s ↔ ∃ x ∈ S, x ≠ s)) ∧
      (¬ ∀ (S : Set ℝ) (s : ℝ), s ∈ upperBounds S →
        (¬ IsLUB S s ↔ ∃ b ∈ upperBounds S, b ≠ s))) ∧
    (IsLUB {x : ℝ | x < 2} 2 ∧ (2 : ℝ) ∉ {x : ℝ | x < 2}) ∧
    (∀ (P : Type*) (S : Set P) (s : P), S.Nontrivial → ∃ x ∈ S, x ≠ s) ∧
    (∀ (S : Set ℝ) (s : ℝ), s ∈ upperBounds S → ∃ b ∈ upperBounds S, s < b) ∧
    (∀ (P : Type*) [LinearOrder P] (s b : P), ¬ s ≤ b ↔ b < s) := by
  have h2 : IsLUB {x : ℝ | x < 2} 2 := isLUB_Iio
  have hn : (2 : ℝ) ∉ {x : ℝ | x < 2} := lt_irrefl (2 : ℝ)
  have hg : ∀ (S : Set ℝ) (s : ℝ), s ∈ upperBounds S → ∃ b ∈ upperBounds S, s < b :=
    fun S s hs => ⟨s + 1, fun x hx => (hs hx).trans (by linarith), by linarith⟩
  refine ⟨fun P _ S s hs => ?_, ⟨fun h => (h _ 2 h2.1).2 hn h2,
    fun h => (h _ 2 h2.1).2 ⟨0, by norm_num, by norm_num⟩ h2, fun h => ?_⟩, ⟨h2, hn⟩,
    fun P S s hS => hS.exists_ne s, hg, fun P _ s b => not_le⟩
  · constructor
    · intro h
      by_contra h'
      push Not at h'
      exact h ⟨hs, h'⟩
    · rintro ⟨b, hb, h⟩ hl
      exact h (hl.2 hb)
  · obtain ⟨b, hb, hlt⟩ := hg _ 2 h2.1
    exact (h _ 2 h2.1).2 ⟨b, hb, hlt.ne'⟩ h2

end Arche.Drills.Items.LeastUpperBounds
