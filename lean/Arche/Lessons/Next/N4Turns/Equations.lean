import Mathlib
import Arche.Lessons.Next.N4Turns.ZeroInside

/-!
Equations with a zero because of the number of turns on the rim.
-/

open scoped unitInterval Real Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.Next.N4Turns.Equations
open Arche.Lessons.Loops Lifting Degree ZeroInside

/-- Step 1. -/
lemma partA : ∃ z : ℂ, ‖z‖ < 2 ∧ z ^ 3 + conj z ^ 2 + 2 * (Real.cos ‖z‖ : ℂ) = 0 := by
  let F : C(Disc,ℂ) := ⟨fun z => (2 * z.val) ^ 3 +
    ((2 * conj z.val) ^ 2 + 2 * (Real.cos ‖2 * z.val‖ : ℂ)),by fun_prop⟩
  let f : C(Circle,ℂ) := ⟨fun z => (2 * (z:ℂ)) ^ 3,by fun_prop⟩
  let g : C(Circle,ℂ) := ⟨fun z => (2 * conj (z:ℂ)) ^ 2 + 2 * (Real.cos ‖2 * (z:ℂ)‖ : ℂ),
    by fun_prop⟩
  -- on the rim the first term has the absolute value 8, the two others at most 6
  have eight (z : Circle) : ‖f z‖ = 8 := by
    change ‖(2 * (z:ℂ)) ^ 3‖ = 8
    rw [norm_pow,norm_mul,Circle.norm_coe]
    norm_num
  have six (z : Circle) : ‖g z‖ ≤ 6 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow,norm_mul,norm_mul,RCLike.norm_conj,Circle.norm_coe,Complex.norm_real,
      Real.norm_eq_abs,Complex.norm_two]
    linarith [Real.abs_cos_le_one ‖2 * (z:ℂ)‖]
  have less (z : Circle) : ‖g z‖ < ‖f z‖ := by rw [eight]; linarith [six z]
  obtain ⟨hfg,hf,same⟩ := zeroInside.1 f g less
  have three : W (rim F) hfg = 3 :=
    same.trans (power_turns 8 (by norm_num) 3 f
      (fun z => by change (2 * (z:ℂ)) ^ 3 = _; ring) hf)
  obtain ⟨z,hz,zero⟩ := zeroInside.2.1 F hfg (by rw [three]; norm_num)
  refine ⟨2 * z.val,by rw [norm_mul,Complex.norm_two]; linarith,?_⟩
  have : (2 * z.val) ^ 3 + ((2 * conj z.val) ^ 2 + 2 * (Real.cos ‖2 * z.val‖ : ℂ)) = 0 := zero
  rw [map_mul,Complex.conj_ofNat,add_assoc]
  exact this

/-- Step 2 for `n > m`. -/
lemma larger (n m : ℕ) (h : m < n) (c : ℂ) : ∃ z : ℂ, z ^ n + conj z ^ m + c = 0 := by
  have lim : Filter.Tendsto (fun z : ℂ => (conj z ^ m + c) / ((‖z‖ ^ n : ℝ) : ℂ))
      (Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop) (𝓝 0) := by
    have real : Filter.Tendsto (fun r : ℝ => r ^ m / r ^ n + ‖c‖ / r ^ n) Filter.atTop (𝓝 0) := by
      have := (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) h).add
        ((Filter.tendsto_pow_atTop (α := ℝ) (by omega : n ≠ 0)).const_div_atTop ‖c‖)
      simpa using this
    refine squeeze_zero_norm (fun z => ?_) (real.comp Filter.tendsto_comap)
    change _ ≤ ‖z‖ ^ m / ‖z‖ ^ n + ‖c‖ / ‖z‖ ^ n
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),← add_div]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_pow,RCLike.norm_conj]
  obtain ⟨z,hz⟩ := zeroInside.2.2 n (by omega) 1 one_ne_zero (fun z => conj z ^ m + c)
    (by fun_prop) lim
  exact ⟨z,by rw [← hz]; ring⟩

/-- Step 2. -/
lemma partB (n m : ℕ) (h : n ≠ m) (c : ℂ) : ∃ z : ℂ, z ^ n + conj z ^ m + c = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · -- exchange the exponents, take `conj c`, and conjugate the equation
    obtain ⟨z,hz⟩ := larger m n h (conj c)
    refine ⟨z,?_⟩
    have := congrArg conj hz
    simp only [map_add,map_pow,Complex.conj_conj,map_zero] at this
    rw [← this]
    ring
  · exact larger n m h c

/-- Step 3. -/
lemma partC (n : ℕ) : ¬ ∃ z : ℂ, z ^ n + conj z ^ n + Complex.I = 0 := by
  rintro ⟨z,hz⟩
  have im := congrArg Complex.im hz
  -- `z ^ n` plus its conjugate is real
  rw [← map_pow,Complex.add_im,Complex.add_im,Complex.conj_im,Complex.I_im,Complex.zero_im] at im
  linarith

/-- The map of (d), on the disc. -/
def F₄ : C(Disc,ℂ) := ⟨fun z => ((‖z.val‖ ^ 2 - 1/4 : ℝ) : ℂ),by fun_prop⟩

/-- Step 4: on the rim the map is `3/4`. -/
lemma rim₄ (z : Circle) : rim F₄ z = 3/4 := by
  change ((‖(z:ℂ)‖ ^ 2 - 1/4 : ℝ) : ℂ) = 3/4
  rw [Circle.norm_coe]
  norm_num

lemma partD : ∃ h : ∀ z, rim F₄ z ≠ 0, W (rim F₄) h = 0 :=
  have h : ∀ z, rim F₄ z ≠ 0 := fun z => by rw [rim₄]; norm_num
  ⟨h,by simpa using power_turns (3/4) (by norm_num) 0 (rim F₄) (fun z => by rw [rim₄]; simp) h⟩

/-- `x.top.turns.equations.solution`. In (c) the constant `i` is a counterexample for every `n`, and
in (d) the map has a zero in the open disc and the number of turns `0`. -/
theorem equations :
    (∃ z : ℂ, ‖z‖ < 2 ∧ z ^ 3 + conj z ^ 2 + 2 * (Real.cos ‖z‖ : ℂ) = 0) ∧
    (∀ n m : ℕ, n ≠ m → ∀ c : ℂ, ∃ z : ℂ, z ^ n + conj z ^ m + c = 0) ∧
    (∀ n : ℕ, ¬ ∃ z : ℂ, z ^ n + conj z ^ n + Complex.I = 0) ∧
    ((∀ z : Disc, F₄ z = (‖z.val‖ : ℂ) ^ 2 - 1/4) ∧ (∃ z : Disc, ‖z.val‖ < 1 ∧ F₄ z = 0) ∧
      ∃ h : ∀ z, rim F₄ z ≠ 0, W (rim F₄) h = 0) := by
  refine ⟨partA,partB,partC,fun z => by simp [F₄],⟨⟨1/2,by norm_num⟩,by norm_num,?_⟩,partD⟩
  norm_num [F₄]

end Arche.Lessons.Next.N4Turns.Equations
