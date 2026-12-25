import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.AtMostThree

/-!
Certificates for the drills of `library/drills/dev.lin.nearest.length.at-most-three.yaml`.

A list `(x₁, x₂)` is a function on `Fin 2`, so `x₁` is `x 0` and `x₂` is `x 1`.
-/

open Matrix
open LinearMap (BilinForm)

/-! ### Is it positive? -/

/-- An inner product on a real vector space, as the drill says it: a symmetric bilinear form `b` with
`b(x, x) > 0` for every `x ≠ 0`. -/
def IsInner {V : Type*} [AddCommGroup V] [Module ℝ V] (b : BilinForm ℝ V) : Prop :=
  (∀ x y, b x y = b y x) ∧ ∀ x, x ≠ 0 → 0 < b x x

/-- The form `p x₁y₁ + q x₁y₂ + q x₂y₁ + r x₂y₂` on the real plane. -/
def form (p q r : ℝ) : BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => p * (x 0 * y 0) + q * (x 0 * y 1) + q * (x 1 * y 0) + r * (x 1 * y 1))
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The value of `form`. -/
theorem form_apply (p q r : ℝ) (x y : Fin 2 → ℝ) :
    form p q r x y = p * (x 0 * y 0) + q * (x 0 * y 1) + q * (x 1 * y 0) + r * (x 1 * y 1) := rfl

/-- A list of two numbers is not `0` exactly if one of the numbers is not `0`. -/
theorem ne_zero_iff (x : Fin 2 → ℝ) : x ≠ 0 ↔ x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  rw [Ne, funext_iff, Fin.forall_fin_two, not_and_or]
  rfl

/-- **Which are inner products?** The five expressions are symmetric bilinear forms. The first and the
third are inner products, and the other three are not. The values `b(x, x)` of the first and the third
are the sums of squares of the explanation. The second gives `0` for `(1, 1)`, the fourth gives `0` for
`(0, 1)`, and the fifth gives `-2` for `(1, -1)`. -/
theorem which_are_inner :
    ((∀ x y, form 1 0 2 x y = x 0 * y 0 + 2 * (x 1 * y 1)) ∧
      (∀ x y, form 1 0 (-1) x y = x 0 * y 0 - x 1 * y 1) ∧
      (∀ x y, form 2 1 1 x y = 2 * (x 0 * y 0) + x 0 * y 1 + x 1 * y 0 + x 1 * y 1) ∧
      (∀ x y, form 1 0 0 x y = x 0 * y 0) ∧
      ∀ x y, form 1 2 1 x y = x 0 * y 0 + 2 * (x 0 * y 1) + 2 * (x 1 * y 0) + x 1 * y 1) ∧
    (∀ p q r x y, form p q r x y = form p q r y x) ∧
    (IsInner (form 1 0 2) ∧ ¬ IsInner (form 1 0 (-1)) ∧ IsInner (form 2 1 1) ∧
      ¬ IsInner (form 1 0 0) ∧ ¬ IsInner (form 1 2 1)) ∧
    (∀ x, form 1 0 2 x x = x 0 ^ 2 + 2 * x 1 ^ 2) ∧
    (∀ x, form 2 1 1 x x = 2 * x 0 ^ 2 + 2 * (x 0 * x 1) + x 1 ^ 2 ∧
      form 2 1 1 x x = x 0 ^ 2 + (x 0 + x 1) ^ 2) ∧
    form 1 0 (-1) ![1, 1] ![1, 1] = 0 ∧ form 1 0 0 ![0, 1] ![0, 1] = 0 ∧
    form 1 2 1 ![1, -1] ![1, -1] = -2 := by
  have hs : ∀ p q r x y, form p q r x y = form p q r y x := fun p q r x y => by
    simp only [form_apply]; ring
  have h1 : ∀ x, form 1 0 2 x x = x 0 ^ 2 + 2 * x 1 ^ 2 := fun x => by rw [form_apply]; ring
  have h3 : ∀ x, form 2 1 1 x x = x 0 ^ 2 + (x 0 + x 1) ^ 2 := fun x => by rw [form_apply]; ring
  have v2 : form 1 0 (-1) ![1, 1] ![1, 1] = 0 := by simp [form_apply]
  have v4 : form 1 0 0 ![0, 1] ![0, 1] = 0 := by simp [form_apply]
  have v5 : form 1 2 1 ![1, -1] ![1, -1] = -2 := by norm_num [form_apply]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hs, ⟨⟨hs _ _ _, fun x hx => ?_⟩, fun h => ?_, ⟨hs _ _ _, fun x hx => ?_⟩,
    fun h => ?_, fun h => ?_⟩, h1, fun x => ⟨by rw [form_apply]; ring, h3 x⟩, v2, v4, v5⟩
  iterate 5 · intro x y; rw [form_apply]; ring
  · rw [h1]
    rcases (ne_zero_iff x).1 hx with h | h <;> positivity
  · have := h.2 ![1, 1] ((ne_zero_iff _).2 (Or.inl (by simp)))
    linarith
  · rw [h3]
    by_cases h : x 0 = 0
    · have h' := ((ne_zero_iff x).1 hx).resolve_left (not_not.2 h)
      rw [h, zero_add]
      positivity
    · positivity
  · have := h.2 ![0, 1] ((ne_zero_iff _).2 (Or.inr (by simp)))
    linarith
  · have := h.2 ![1, -1] ((ne_zero_iff _).2 (Or.inl (by simp)))
    linarith

/-- The standard inner product `x₁ȳ₁ + x₂ȳ₂` on `ℂ²`. -/
def std (x y : Fin 2 → ℂ) : ℂ := x 0 * star (y 0) + x 1 * star (y 1)

/-- **An inner product of complex lists.** For `v = (1 + i, 2)` and `w = (1, i)` the product `⟨v, v⟩` is
`6`, and `⟨v, w⟩` has the real part `1` and the imaginary part `-1`. The bar changes `a + bi` into
`a - bi`. The two calculations of the explanation are proved too. -/
theorem complex_lists :
    (∀ a b : ℝ, star (a + b * Complex.I) = a - b * Complex.I) ∧
    std ![1 + Complex.I, 2] ![1 + Complex.I, 2] = 6 ∧
    (std ![1 + Complex.I, 2] ![1, Complex.I]).re = 1 ∧
    (std ![1 + Complex.I, 2] ![1, Complex.I]).im = -1 ∧
    (std ![1 + Complex.I, 2] ![1 + Complex.I, 2] = ((‖1 + Complex.I‖ ^ 2 + ‖(2 : ℂ)‖ ^ 2 : ℝ) : ℂ) ∧
      ‖1 + Complex.I‖ ^ 2 = 2 ∧ ‖(2 : ℂ)‖ ^ 2 = 4) ∧
    std ![1 + Complex.I, 2] ![1, Complex.I] = (1 + Complex.I) * 1 + 2 * (-Complex.I) ∧
    std ![1 + Complex.I, 2] ![1, Complex.I] = 1 - Complex.I := by
  have n1 : ‖1 + Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have n2 : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
  have e6 : std ![1 + Complex.I, 2] ![1 + Complex.I, 2] = 6 := by
    apply Complex.ext <;> norm_num [std]
  have e : std ![1 + Complex.I, 2] ![1, Complex.I] = 1 - Complex.I := by
    apply Complex.ext <;> norm_num [std]
  refine ⟨fun a b => ?_, e6, by simp [e], by simp [e], ⟨?_, n1, n2⟩, ?_, e⟩
  · apply Complex.ext <;> simp
  · rw [e6, n1, n2]; norm_num
  · rw [e]; ring

/-! ### Read the sum as a product -/

/-- **The largest value on a circle.** If `x² + y² = 25`, then `3x + 4y` is at most `25`, and this value
is reached at `(3, 4)` and at no other point. Both lists `(x, y)` and `(3, 4)` have the length `5`. The
value `-25` is the smallest one, and it is reached exactly at `(-3, -4)`. -/
theorem largest_value :
    IsGreatest {t : ℝ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 25 ∧ t = 3 * x + 4 * y} 25 ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 25 → (3 * x + 4 * y = 25 ↔ x = 3 ∧ y = 4)) ∧
    ((∀ x y : ℝ, x ^ 2 + y ^ 2 = 25 → √(x ^ 2 + y ^ 2) = 5) ∧ √((3 : ℝ) ^ 2 + 4 ^ 2) = 5) ∧
    IsLeast {t : ℝ | ∃ x y : ℝ, x ^ 2 + y ^ 2 = 25 ∧ t = 3 * x + 4 * y} (-25) ∧
    ∀ x y : ℝ, x ^ 2 + y ^ 2 = 25 → (3 * x + 4 * y = -25 ↔ x = -3 ∧ y = -4) := by
  have r : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine ⟨⟨⟨3, 4, by norm_num, by norm_num⟩, ?_⟩, fun x y h => ⟨fun e => ?_, ?_⟩,
    ⟨fun x y h => by rw [h, r], by rw [← r]; norm_num⟩,
    ⟨⟨-3, -4, by norm_num, by norm_num⟩, ?_⟩, fun x y h => ⟨fun e => ?_, ?_⟩⟩
  · rintro _ ⟨x, y, h, rfl⟩
    nlinarith [sq_nonneg (x - 3), sq_nonneg (y - 4)]
  · constructor <;> nlinarith [sq_nonneg (x - 3), sq_nonneg (y - 4)]
  · rintro ⟨rfl, rfl⟩; norm_num
  · rintro _ ⟨x, y, h, rfl⟩
    nlinarith [sq_nonneg (x + 3), sq_nonneg (y + 4)]
  · constructor <;> nlinarith [sq_nonneg (x + 3), sq_nonneg (y + 4)]
  · rintro ⟨rfl, rfl⟩; norm_num

/-- **Which inequalities always hold?** The first, the third and the fourth hold for all real `a, b, c`.
The second fails for `a = b = 1`, where it says `4 ≤ 2`, and the fifth for `a = b = c = 1`, where it
says `9 ≤ 6`. The inequality of Cauchy and Schwarz for lists of three and of two real numbers is proved,
and the three inequalities that hold are its cases for the lists of the explanation. -/
theorem which_always_hold :
    ((∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2)) ∧
      (¬ ∀ a b : ℝ, (a + b) ^ 2 ≤ a ^ 2 + b ^ 2) ∧
      (∀ a b : ℝ, (a + 2 * b) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2)) ∧
      (∀ a b c : ℝ, a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2) ∧
      ¬ ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2 + c ^ 2)) ∧
    (∀ a b c p q r : ℝ,
      |a * p + b * q + c * r| ≤ √(a ^ 2 + b ^ 2 + c ^ 2) * √(p ^ 2 + q ^ 2 + r ^ 2)) ∧
    (∀ a b p q : ℝ, |a * p + b * q| ≤ √(a ^ 2 + b ^ 2) * √(p ^ 2 + q ^ 2)) ∧
    ((∀ a b c : ℝ, a + b + c = a * 1 + b * 1 + c * 1) ∧ (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 = 3 ∧
      (∀ a b : ℝ, a + 2 * b = a * 1 + b * 2) ∧ (1 : ℝ) ^ 2 + 2 ^ 2 = 5 ∧
      ∀ a b c : ℝ, √(b ^ 2 + c ^ 2 + a ^ 2) = √(a ^ 2 + b ^ 2 + c ^ 2)) ∧
    ((1 + 1 : ℝ) ^ 2 = 4 ∧ (1 : ℝ) ^ 2 + 1 ^ 2 = 2) ∧
    (1 + 1 + 1 : ℝ) ^ 2 = 9 ∧ 2 * ((1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2) = 6 := by
  have cs : ∀ a b c p q r : ℝ,
      |a * p + b * q + c * r| ≤ √(a ^ 2 + b ^ 2 + c ^ 2) * √(p ^ 2 + q ^ 2 + r ^ 2) := by
    intro a b c p q r
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (a * q - b * p), sq_nonneg (a * r - c * p), sq_nonneg (b * r - c * q)]
  refine ⟨⟨fun a b c => ?_, fun h => ?_, fun a b => ?_, fun a b c => ?_, fun h => ?_⟩, cs,
    fun a b p q => by simpa using cs a b 0 p q 0, ⟨fun a b c => by ring, by norm_num, fun a b => by ring,
    by norm_num, fun a b c => by congr 1; ring⟩, by norm_num, by norm_num, by norm_num⟩
  · nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  · have := h 1 1; norm_num at this
  · nlinarith [sq_nonneg (2 * a - b)]
  · nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  · have := h 1 1 1; norm_num at this

/-! ### Only lengths are measured -/

/-- **The product from three lengths.** In every real inner product space, if `‖v‖ = 3`, `‖w‖ = 5` and
`‖v + w‖ = 6`, then `⟨v, w⟩ = 1` and `‖v - w‖² = 32`. The length is the root of `⟨v, v⟩`, and the squares
of `‖v + w‖` and `‖v - w‖` expand as the explanation says. There are such vectors in the plane. -/
theorem product_from_lengths :
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V],
      (∀ v : V, ‖v‖ = √(inner ℝ v v)) ∧
      (∀ v w : V, ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + 2 * inner ℝ v w + ‖w‖ ^ 2) ∧
      (∀ v w : V, ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * inner ℝ v w + ‖w‖ ^ 2) ∧
      ∀ v w : V, ‖v‖ = 3 → ‖w‖ = 5 → ‖v + w‖ = 6 → inner ℝ v w = 1 ∧ ‖v - w‖ ^ 2 = 32) ∧
    ∃ v w : EuclideanSpace ℝ (Fin 2), ‖v‖ = 3 ∧ ‖w‖ = 5 ∧ ‖v + w‖ = 6 := by
  constructor
  · intro V _ _
    refine ⟨norm_eq_sqrt_real_inner, norm_add_sq_real, norm_sub_sq_real, fun v w hv hw h => ?_⟩
    have p := norm_add_sq_real v w
    have m := norm_sub_sq_real v w
    rw [hv, hw] at p m
    rw [h] at p
    have : inner ℝ v w = 1 := by linarith
    exact ⟨this, by rw [m, this]; norm_num⟩
  · have s : √(224 / 9 : ℝ) ^ 2 = 224 / 9 := Real.sq_sqrt (by norm_num)
    have key : ∀ (x : EuclideanSpace ℝ (Fin 2)) (c : ℝ), 0 ≤ c → x 0 ^ 2 + x 1 ^ 2 = c ^ 2 → ‖x‖ = c := by
      intro x c hc h
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h,
        Real.sqrt_sq hc]
    refine ⟨!₂[3, 0], !₂[1 / 3, √(224 / 9)], key _ _ (by norm_num) ?_, key _ _ (by norm_num) ?_,
      key _ _ (by norm_num) ?_⟩
    · simp
    · change (1 / 3 : ℝ) ^ 2 + √(224 / 9) ^ 2 = 5 ^ 2
      rw [s]; norm_num
    · change (3 + 1 / 3 : ℝ) ^ 2 + (0 + √(224 / 9)) ^ 2 = 6 ^ 2
      rw [zero_add, s]; norm_num

/-- The length `√(x² + y²)` of `(x, y)`. -/
noncomputable def len (v : Fin 2 → ℝ) : ℝ := √(v 0 ^ 2 + v 1 ^ 2)

/-- `Av` has the same length as `v` for every `v` in the real plane. -/
def Keeps (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop := ∀ v, len (A *ᵥ v) = len v

/-- The columns of `A` have the length `1` and are perpendicular. -/
def GoodColumns (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  len (A.col 0) = 1 ∧ len (A.col 1) = 1 ∧ A.col 0 ⬝ᵥ A.col 1 = 0

/-- Two lists have the same length exactly if the sums of the squares are equal. -/
theorem len_eq_iff (v w : Fin 2 → ℝ) : len v = len w ↔ v 0 ^ 2 + v 1 ^ 2 = w 0 ^ 2 + w 1 ^ 2 :=
  Real.sqrt_inj (by positivity) (by positivity)

/-- `(x, y)` has the length `1` exactly if `x² + y² = 1`. -/
theorem len_eq_one_iff (v : Fin 2 → ℝ) : len v = 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := Real.sqrt_eq_one

/-- A matrix of size two keeps all lengths exactly if its columns have the length `1` and are
perpendicular. -/
theorem keeps_iff (A : Matrix (Fin 2) (Fin 2) ℝ) : Keeps A ↔ GoodColumns A := by
  simp only [Keeps, GoodColumns, len_eq_iff, len_eq_one_iff, mulVec, dotProduct, Fin.sum_univ_two,
    col_apply]
  constructor
  · intro h
    have h0 := h ![1, 0]
    have h1 := h ![0, 1]
    have h2 := h ![1, 1]
    simp at h0 h1 h2
    exact ⟨h0, h1, by nlinarith⟩
  · rintro ⟨h0, h1, h2⟩ v
    linear_combination v 0 ^ 2 * h0 + v 1 ^ 2 * h1 + 2 * v 0 * v 1 * h2

/-- **Which matrices keep lengths?** The first, the third and the fifth, and not the other two. A real
matrix of size two that keeps all lengths keeps all products, and it keeps all lengths exactly if its
columns, the images of `(1, 0)` and `(0, 1)`, have the length `1` and are perpendicular. Then the square
of the length of `xa + yb` is `x² + y²` for the columns `a` and `b`. The second and the fourth matrix
have the determinant `1`, but the image of `(0, 1)` has another length than `(0, 1)`. -/
theorem which_keep_lengths :
    (Keeps !![0, -1; 1, 0] ∧ ¬ Keeps !![1, 1; 0, 1] ∧ Keeps !![0, 1; 1, 0] ∧
      ¬ Keeps !![2, 0; 0, 1 / 2] ∧ Keeps ((1 / 5 : ℝ) • !![3, -4; 4, 3])) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      (Keeps A → ∀ v w, (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w) ∧ (Keeps A ↔ GoodColumns A) ∧
      A *ᵥ ![1, 0] = A.col 0 ∧ A *ᵥ ![0, 1] = A.col 1) ∧
    (∀ a b : Fin 2 → ℝ, len a = 1 → len b = 1 → a ⬝ᵥ b = 0 →
      ∀ x y : ℝ, len (x • a + y • b) ^ 2 = x ^ 2 + y ^ 2) ∧
    ((!![1, 1; 0, 1] : Matrix _ _ ℝ).det = 1 ∧ (!![2, 0; 0, 1 / 2] : Matrix _ _ ℝ).det = 1) ∧
    len (!![1, 1; 0, 1] *ᵥ ![0, 1]) ≠ len ![0, 1] ∧
    len (!![2, 0; 0, 1 / 2] *ᵥ ![0, 1]) ≠ len ![0, 1] := by
  have n2 : len (!![1, 1; 0, 1] *ᵥ ![0, 1]) ≠ len ![0, 1] := by
    rw [Ne, len_eq_iff]; norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  have n4 : len (!![2, 0; 0, 1 / 2] *ᵥ ![0, 1]) ≠ len ![0, 1] := by
    rw [Ne, len_eq_iff]; norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨?_, fun h => n2 (h _), ?_, fun h => n4 (h _), ?_⟩, fun A => ⟨fun h v w => ?_, keeps_iff A, ?_, ?_⟩,
    ?_, ⟨?_, ?_⟩, n2, n4⟩
  iterate 3
    · rw [keeps_iff, GoodColumns, len_eq_one_iff, len_eq_one_iff]
      norm_num [dotProduct, Fin.sum_univ_two]
  · obtain ⟨h0, h1, h2⟩ := (keeps_iff A).1 h
    rw [len_eq_one_iff] at h0 h1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, col_apply] at h0 h1 h2 ⊢
    linear_combination v 0 * w 0 * h0 + v 1 * w 1 * h1 + (v 0 * w 1 + v 1 * w 0) * h2
  · ext i; simp [mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; simp [mulVec, dotProduct, Fin.sum_univ_two]
  · intro a b ha hb hab x y
    rw [len_eq_one_iff] at ha hb
    rw [dotProduct, Fin.sum_univ_two] at hab
    rw [len, Real.sq_sqrt (by positivity)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination x ^ 2 * ha + y ^ 2 * hb + 2 * x * y * hab
  · rw [det_fin_two_of]; norm_num
  · rw [det_fin_two_of]; norm_num

/-! ### Test a parallelogram -/

/-- The length of the streets, `N(x, y) = |x| + |y|`. -/
def N (v : Fin 2 → ℝ) : ℝ := |v 0| + |v 1|

/-- If a length comes from an inner product on a real space, the squares of the two diagonals of every
parallelogram add up to the squares of the four sides. -/
theorem parallelogram {V : Type*} [AddCommGroup V] [Module ℝ V] (b : BilinForm ℝ V) (hb : IsInner b)
    (v w : V) :
    √(b (v + w) (v + w)) ^ 2 + √(b (v - w) (v - w)) ^ 2 = 2 * √(b v v) ^ 2 + 2 * √(b w w) ^ 2 := by
  have nn : ∀ x, 0 ≤ b x x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hb.2 x hx).le
  rw [Real.sq_sqrt (nn _), Real.sq_sqrt (nn _), Real.sq_sqrt (nn _), Real.sq_sqrt (nn _)]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

/-- **The length of the streets.** For `v = (1, 0)` and `w = (0, 1)` the squares of the two diagonals add
up to `8`, and the squares of the four sides to `4`. If a length comes from an inner product on a real
space, the two sums are equal for all `v` and `w`. So `N` comes from no inner product. -/
theorem streets :
    N (![1, 0] + ![0, 1]) ^ 2 + N (![1, 0] - ![0, 1]) ^ 2 = 8 ∧
    2 * N ![1, 0] ^ 2 + 2 * N ![0, 1] ^ 2 = 4 ∧
    (N ![1, 1] = 2 ∧ N ![1, -1] = 2) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (b : BilinForm ℝ V), IsInner b → ∀ v w : V,
      √(b (v + w) (v + w)) ^ 2 + √(b (v - w) (v - w)) ^ 2 = 2 * √(b v v) ^ 2 + 2 * √(b w w) ^ 2) ∧
    ¬ ∃ b : BilinForm ℝ (Fin 2 → ℝ), IsInner b ∧ ∀ v, N v = √(b v v) := by
  have h1 : N (![1, 0] + ![0, 1]) ^ 2 + N (![1, 0] - ![0, 1]) ^ 2 = 8 := by norm_num [N]
  have h2 : 2 * N ![1, 0] ^ 2 + 2 * N ![0, 1] ^ 2 = 4 := by norm_num [N]
  refine ⟨h1, h2, by norm_num [N], parallelogram, ?_⟩
  rintro ⟨b, hb, h⟩
  have := parallelogram b hb ![1, 0] ![0, 1]
  rw [← h, ← h, ← h, ← h, h1, h2] at this
  norm_num at this

end Arche.Drills.Items.AtMostThree
