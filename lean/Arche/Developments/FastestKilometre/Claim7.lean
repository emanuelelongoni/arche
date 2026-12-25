import Arche.Developments.FastestKilometre.Claim4
import Arche.Lessons.ContinuousFunctions.Extreme

set_option autoImplicit false

namespace Arche.Developments.FastestKilometre.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.cont.extreme.fastest-kilometre`: the problems
"A lowest point of the whole line" and "Is the end needed?".
-/

open Set
open Arche.Developments.FastestKilometre.Claim4

/-- For every number `c` all values are larger than `c` outside some interval around `0`. -/
def Rises (f : ℝ → ℝ) : Prop := ∀ c : ℝ, ∃ R : ℝ, ∀ x : ℝ, R < |x| → c < f x

/-- Compare with `f 0`: outside `[-R, R]` the function can be forgotten. -/
theorem least {f : ℝ → ℝ} (hf : Continuous f) (h : Rises f) : ∃ x₀, ∀ x, f x₀ ≤ f x := by
  obtain ⟨R, hR⟩ := h (f 0)
  have r0 : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨-, ⟨x₀, -, H⟩, -⟩ := Arche.Lessons.ContinuousFunctions.Extreme.coverings
    (show -max R 0 ≤ max R 0 by linarith) hf.continuousOn
  refine ⟨x₀, fun x => ?_⟩
  by_cases hx : |x| ≤ max R 0
  · exact H x (abs_le.1 hx)
  · have a := H 0 ⟨by linarith, r0⟩
    have b := hR x ((le_max_left _ _).trans_lt (not_le.1 hx))
    linarith

/-- For `|x| ≥ 1` the polynomial is at least `|x| ^ 3 * (|x| - 12)`. -/
theorem poly_ge {x : ℝ} (hx : 1 ≤ |x|) :
    |x| ^ 3 * (|x| - 12) ≤ x ^ 4 - 3 * x ^ 3 + 2 * x + 7 := by
  have h4 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  have h3 : x ^ 3 ≤ |x| ^ 3 := by rw [← abs_pow]; exact le_abs_self _
  have h1 : |x| ≤ |x| ^ 3 := le_self_pow₀ hx (by norm_num)
  have h0 := neg_abs_le x
  nlinarith

theorem poly_rises : Rises fun x => x ^ 4 - 3 * x ^ 3 + 2 * x + 7 := by
  intro c
  refine ⟨12 + max c 0, fun x hx => ?_⟩
  have c0 := le_max_right c 0
  have h1 : 1 ≤ |x| := by linarith
  have h3 : 1 ≤ |x| ^ 3 := one_le_pow₀ h1
  have a := poly_ge h1
  have b : |x| - 12 ≤ |x| ^ 3 * (|x| - 12) := le_mul_of_one_le_left (by linarith) h3
  linarith [le_max_left c 0]

/-- Go from `x` to `1` in `N` steps shorter than `δ`. -/
theorem bounded {f : ℝ → ℝ} (h : UniformOn f (Ioc 0 1)) : ∃ M, ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ M := by
  obtain ⟨δ, hδ, H⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set s : ℝ := 1 / ((n : ℝ) + 1) with hs
  have s0 : 0 < s := by positivity
  have steps : ∀ k : ℕ, ∀ x ∈ Ioc (0 : ℝ) 1, 1 - x ≤ k * s → |f x - f 1| ≤ k := by
    intro k
    induction k with
    | zero =>
      intro x hx le
      have : x = 1 := le_antisymm hx.2 (by simpa using le)
      simp [this]
    | succ k ih =>
      intro x hx le
      push_cast at le ⊢
      have m1 := min_le_left 1 (x + s)
      have m2 := min_le_right 1 (x + s)
      have m3 : x ≤ min 1 (x + s) := le_min hx.2 (by linarith)
      have hy : min 1 (x + s) ∈ Ioc (0 : ℝ) 1 := ⟨hx.1.trans_le m3, m1⟩
      have a := ih _ hy (by
        rcases min_choice 1 (x + s) with e | e <;> rw [e]
        · rw [sub_self]; positivity
        · linarith)
      have b := H _ hy x hx (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
      linarith [abs_sub_le (f x) (f (min 1 (x + s))) (f 1)]
  refine ⟨|f 1| + (n + 1 : ℕ), fun x hx => ?_⟩
  have e : ((n + 1 : ℕ) : ℝ) * s = 1 := by rw [hs]; push_cast; field_simp
  have := steps (n + 1) x hx (by rw [e]; linarith [hx.1])
  linarith [abs_sub_abs_le_abs_sub (f x) (f 1)]

/-- The values of `sin (1 / x)` are `1` and `-1` at points that are as close to each other as one
likes: at `1 / (2πn + π/2)` and `1 / (2πn + 3π/2)`. -/
theorem sine_pairs {δ : ℝ} (hδ : 0 < δ) : ∃ x ∈ Ioc (0 : ℝ) 1, ∃ y ∈ Ioc (0 : ℝ) 1,
    |y - x| < δ ∧ Real.sin (1 / x) = 1 ∧ Real.sin (1 / y) = -1 := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have pi := Real.pi_gt_three
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have big : ∀ c : ℝ, 1 ≤ c → 0 < 1 / (2 * Real.pi * n + c) ∧
      1 / (2 * Real.pi * n + c) ≤ 1 / ((n : ℝ) + 1) := fun c hc => by
    have : (n : ℝ) + 1 ≤ 2 * Real.pi * n + c := by nlinarith
    exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) this⟩
  have one : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  obtain ⟨x0, x1⟩ := big (Real.pi / 2) (by linarith)
  obtain ⟨y0, y1⟩ := big (3 * Real.pi / 2) (by linarith)
  refine ⟨_, ⟨x0, x1.trans one⟩, _, ⟨y0, y1.trans one⟩, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [one_div_one_div, show 2 * Real.pi * n + Real.pi / 2 = Real.pi / 2 + n * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · rw [one_div_one_div, show 2 * Real.pi * n + 3 * Real.pi / 2 =
      Real.pi / 2 + Real.pi + n * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]

theorem sine_not_uniform : ¬ UniformOn (fun x => Real.sin (1 / x)) (Ioc 0 1) := by
  intro h
  obtain ⟨δ, hδ, H⟩ := h 2 two_pos
  obtain ⟨x, hx, y, hy, d, ex, ey⟩ := sine_pairs hδ
  have := H x hx y hy d
  simp only [ex, ey] at this
  norm_num at this

theorem sine_continuous : ContinuousOn (fun x : ℝ => Real.sin (1 / x)) (Ioc 0 1) :=
  Real.continuous_sin.comp_continuousOn
    (continuousOn_const.div continuousOn_id fun _ h => h.1.ne')

/-- The claim `m7`. -/
theorem certificate :
    (∀ f : ℝ → ℝ, Continuous f → (∀ c : ℝ, ∃ R : ℝ, ∀ x : ℝ, R < |x| → c < f x) →
      ∃ x₀, ∀ x, f x₀ ≤ f x) ∧
    (Rises (fun x => x ^ 4 - 3 * x ^ 3 + 2 * x + 7) ∧
      ∃ x₀ : ℝ, ∀ x : ℝ,
        x₀ ^ 4 - 3 * x₀ ^ 3 + 2 * x₀ + 7 ≤ x ^ 4 - 3 * x ^ 3 + 2 * x + 7) ∧
    (∀ f : ℝ → ℝ, UniformOn f (Ioc 0 1) → ∃ M, ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ M) ∧
    ContinuousOn (fun x : ℝ => Real.sin (1 / x)) (Ioc 0 1) ∧
    (∀ x ∈ Ioc (0 : ℝ) 1, |Real.sin (1 / x)| ≤ 1) ∧
    ¬ UniformOn (fun x => Real.sin (1 / x)) (Ioc 0 1) :=
  ⟨fun _ hf h => least hf h, ⟨poly_rises, least (by fun_prop) poly_rises⟩, fun _ h => bounded h,
    sine_continuous, fun _ _ => Real.abs_sin_le_one _, sine_not_uniform⟩

end Arche.Developments.FastestKilometre.Claim7
