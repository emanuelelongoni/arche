import Arche.Lessons.Next.C4Numeric.Digits
import Mathlib.Analysis.Real.Sqrt

open Arche.Lessons.Next.C4Numeric.Digits

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Rounding

noncomputable section

variable {rd : ℝ → ℝ}

private lemma step (h : IsRounding 10 3 rd) (m : ℕ) (e : ℤ) {x y : ℝ}
    (h1 : 100 ≤ m) (h2 : m < 1000) (hm : y = m * (10 : ℝ)^e)
    (hx : 100 * (10 : ℝ)^e ≤ x) (hd : |x - y| < (10 : ℝ)^e / 2) : rd x = y :=
  (near3 m e (mem3 m e h1 h2 hm) hm h1 hx hd _).mp (h x)

def dot (rd : ℝ → ℝ) (x y z w : ℝ) := rd (rd (x*z) + rd (y*w))

def turn (rd : ℝ → ℝ) (c s x y : ℝ) :=
  (dot rd c s x y, rd (rd (c*y) - rd (s*x)))

def radius (rd : ℝ → ℝ) := rd (Real.sqrt (dot rd 1 0.99 1 0.99))

private lemma exact_entry :
    let r := radius id
    let a := (turn id (1/r) (0.99/r) 0.99 1).2
    a = 0.0199 / Real.sqrt 1.9801 ∧ 0.01414 < a ∧ a < 0.01415 := by
  dsimp only
  have he : (turn id (1 / radius id) (0.99 / radius id) 0.99 1).2 =
      0.0199 / Real.sqrt 1.9801 := by
    norm_num [turn, radius, dot]
    ring
  rw [he]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.9801)
  have hn := Real.sqrt_nonneg 1.9801
  have hl : 1.4071 < Real.sqrt 1.9801 := by
    by_contra! h
    nlinarith
  have hu : Real.sqrt 1.9801 < 1.4072 := by
    by_contra! h
    nlinarith
  refine ⟨rfl, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

set_option maxHeartbeats 1000000 in
theorem rotation (h : IsRounding 10 3 rd) :
    dot rd 1 0.99 1 0.99 = 1.98 ∧ dot rd 1 0.99 0.99 1 = 1.98 ∧
    dot rd 0.99 1 1 0.99 = 1.98 ∧ dot rd 0.99 1 0.99 1 = 1.98 ∧
    (let r := radius rd
     let c := rd (1/r)
     let s := rd (0.99/r)
     r = 1.41 ∧ c = 0.709 ∧ s = 0.702 ∧
     turn rd c s 1 0.99 = (1.40, 0) ∧ turn rd c s 0.99 1 = (1.40, 0.014) ∧
     turn rd c s 1.99 1.99 = (2.81, 0.01)) ∧
    (let r := radius id
     let a := (turn id (1/r) (0.99/r) 0.99 1).2
     a = 0.0199 / Real.sqrt 1.9801 ∧ 0.01414 < a ∧ a < 0.01415) := by
  have o : rd 1 = 1 := by apply step h 100 (-2) <;> norm_num [abs_lt]
  have z : rd 0 = 0 := h.fix (Or.inl rfl)
  have a : rd 0.99 = 0.99 := by apply step h 990 (-3) <;> norm_num [abs_lt]
  have b : rd (0.99 * 0.99) = 0.980 := by apply step h 980 (-3) <;> norm_num [abs_lt]
  have d : rd (1 + 0.980) = 1.98 := by apply step h 198 (-2) <;> norm_num [abs_lt]
  have e : rd (0.99 + 0.99) = 1.98 := by apply step h 198 (-2) <;> norm_num [abs_lt]
  have g : dot rd 1 0.99 1 0.99 = 1.98 := by simp only [dot, mul_one, o, b, d]
  refine ⟨g, ?_, ?_, ?_, ?_, exact_entry⟩
  · simp only [dot, mul_one, one_mul, a, e]
  · simp only [dot, mul_one, one_mul, a, e]
  · simp only [dot, mul_one, o, b, add_comm (0.980 : ℝ) 1, d]
  have hr : radius rd = 1.41 := by
    rw [radius, g]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.98)
    have hn := Real.sqrt_nonneg 1.98
    have hl : 1.405 < Real.sqrt 1.98 := by
      by_contra! h'
      nlinarith
    have hu : Real.sqrt 1.98 < 1.415 := by
      by_contra! h'
      nlinarith
    generalize Real.sqrt 1.98 = t at hl hu ⊢
    apply step h 141 (-2) <;> norm_num [abs_lt] <;> first | linarith | constructor <;> linarith
  have hc : rd (1 / 1.41) = 0.709 := by apply step h 709 (-3) <;> norm_num [abs_lt]
  have hs : rd (0.99 / 1.41) = 0.702 := by apply step h 702 (-3) <;> norm_num [abs_lt]
  have c : rd 0.709 = 0.709 := h.fix (hc ▸ (h (1 / 1.41)).1)
  have s : rd 0.702 = 0.702 := h.fix (hs ▸ (h (0.99 / 1.41)).1)
  have p : rd (0.709 * 0.99) = 0.702 := by apply step h 702 (-3) <;> norm_num [abs_lt]
  have q : rd (0.702 * 0.99) = 0.695 := by apply step h 695 (-3) <;> norm_num [abs_lt]
  have u : rd (0.709 * 1.99) = 1.41 := by apply step h 141 (-2) <;> norm_num [abs_lt]
  have v : rd (0.702 * 1.99) = 1.40 := by apply step h 140 (-2) <;> norm_num [abs_lt]
  dsimp only
  rw [hr, hc, hs]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [turn, dot, mul_one, c, s, p, q, sub_self, z, Prod.mk.injEq, and_true]
    apply step h 140 (-2) <;> norm_num [abs_lt]
  · simp only [turn, dot, mul_one, c, s, p, q, Prod.mk.injEq]
    constructor
    · apply step h 140 (-2) <;> norm_num [abs_lt]
    · apply step h 140 (-4) <;> norm_num [abs_lt]
  · simp only [turn, dot, u, v, Prod.mk.injEq]
    constructor
    · apply step h 281 (-2) <;> norm_num [abs_lt]
    · apply step h 100 (-4) <;> norm_num [abs_lt]

theorem back_substitution (h : IsRounding 10 3 rd) :
    let y := rd (0.01 / 0.014)
    let x := rd (rd (2.81 - rd (1.40 * y)) / 1.40)
    y = 0.714 ∧ x = 1.29 ∧ x + 0.99 * y = 1.99686 ∧ 0.99 * x + y = 1.9911 := by
  have hy : rd (0.01 / 0.014) = 0.714 := by apply step h 714 (-3) <;> norm_num [abs_lt]
  -- The product 0.9996 lies just below the next power of ten.
  have hp : rd (1.40 * 0.714) = 1 := by
    have ho : (1 : ℝ) ∈ Fl 10 3 := by apply mem3 100 (-2) <;> norm_num
    apply (near3 1000 (-3) (x := 1.40 * 0.714) ho (by norm_num) (by decide)
      (by norm_num) (by norm_num [abs_lt]) _).mp
    exact h _
  have hn : rd (2.81 - 1) = 1.81 := by apply step h 181 (-2) <;> norm_num [abs_lt]
  have hx : rd (1.81 / 1.40) = 1.29 := by apply step h 129 (-2) <;> norm_num [abs_lt]
  dsimp only
  rw [hy, hp, hn, hx]
  norm_num

end

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Rounding
