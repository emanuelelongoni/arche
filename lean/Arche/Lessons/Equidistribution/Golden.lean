import Mathlib
import Arche.Lessons.Equidistribution.ErdosTuran
open Set
open scoped Real
noncomputable section
namespace Arche.Lessons.Equidistribution.Golden
open Arche.Lessons.Equidistribution.Koksma (disc)
open Arche.Lessons.Equidistribution.ErdosTuran (S erdosTuran)

/-- The fractional parts of `α, 2α, 3α, …`; index `n` stands for `n+1`. -/
def pts (α : ℝ) (n : ℕ) : ℝ := Int.fract (((n:ℝ)+1)*α)

/-- The property of the exercise: `|hα - m| ≥ κ/h`. -/
def Bad (α κ : ℝ) : Prop := 0 < κ ∧ ∀ h : ℕ, 1 ≤ h → ∀ m : ℤ, κ/h ≤ |(h:ℝ)*α - m|

variable {α κ : ℝ}

/-- x.nt.equidistribution.golden.solution, step 1. -/
theorem oneFrequency (hα : Bad α κ) {h : ℕ} (hh : 1 ≤ h) {N : ℕ} (hN : 0 < N) :
    ‖S (pts α) N h‖ ≤ h/(2*κ*N) := by
  obtain ⟨k0,hκ⟩ := hα
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  -- the signed distance to the next integer
  let y : ℝ := (h:ℝ)*α - round ((h:ℝ)*α)
  have hy : κ/h ≤ |y| := hκ h hh _
  have hy2 : |y| ≤ 1/2 := abs_sub_round _
  let z : ℂ := Complex.exp (Complex.I*((2*π*y:ℝ):ℂ))
  have nz : ‖z‖ = 1 := by
    change ‖Complex.exp (Complex.I*_)‖ = 1
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  -- |z-1| = 2|sin(πy)| ≥ 4|y|
  have low : 4*(κ/h) ≤ ‖z-1‖ := by
    have e : ‖z-1‖ = ‖2*Real.sin (2*π*y/2)‖ := Complex.norm_exp_I_mul_ofReal_sub_one _
    have s : 2*|y| ≤ Real.sin (π*|y|) := by
      have := Real.mul_le_sin (x := π*|y|) (by positivity) (by nlinarith [Real.pi_pos])
      convert this using 1
      field_simp
    have a : Real.sin (π*|y|) ≤ |Real.sin (π*y)| := by
      rcases abs_choice y with c | c <;> rw [c]
      · exact le_abs_self _
      · rw [mul_neg, Real.sin_neg]; exact neg_le_abs _
    rw [e, Real.norm_eq_abs, abs_mul, abs_two, show 2*π*y/2 = π*y by ring]
    linarith
  have pz : 0 < ‖z-1‖ := lt_of_lt_of_le (by positivity) low
  have z1 : z ≠ 1 := fun e => by rw [e] at pz; simp at pz
  -- the sum is geometric
  have term (n : ℕ) : Complex.exp (2*π*Complex.I*h*pts α n) = z*z^n := by
    rw [← pow_succ', ← Complex.exp_natCast_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(n+1)*round ((h:ℝ)*α) - h*⌊((n:ℝ)+1)*α⌋,?_⟩
    have p : (pts α n : ℂ) = ((n:ℂ)+1)*α - (⌊((n:ℝ)+1)*α⌋:ℂ) := by
      rw [pts, Int.fract]; push_cast; ring
    rw [p]
    simp only [y]
    push_cast
    ring
  rw [S, norm_div, Complex.norm_natCast, Finset.sum_congr rfl (fun n _ => term n),
    ← Finset.mul_sum, norm_mul, nz, one_mul, geom_sum_eq z1, norm_div]
  have top : ‖z^N-1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_pow, nz]; norm_num)
  calc _ ≤ 2/(4*(κ/h))/N := by gcongr
    _ = _ := by field_simp; norm_num

/-- x.nt.equidistribution.golden.solution, step 2, with the constant of the text. -/
theorem bound (hα : Bad α κ) {N : ℕ} (hN : 1 ≤ N) :
    disc (pts α) N ≤ (168 + 2/(π*κ))/√N := by
  have k0 := hα.1
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have r0 : 0 < √(N:ℝ) := Real.sqrt_pos.mpr hN'
  have rr : √(N:ℝ)*√N = N := Real.mul_self_sqrt hN'.le
  let H := ⌊√(N:ℝ)⌋₊
  have h1 : 1 ≤ H := Nat.le_floor (by
    rw [Nat.cast_one, Real.one_le_sqrt]; exact_mod_cast hN)
  have h2 : (H:ℝ) ≤ √N := Nat.floor_le r0.le
  have h3 : √(N:ℝ) < H+1 := Nat.lt_floor_add_one _
  have t := erdosTuran (pts α) N hN (fun n _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩) H h1
  have s : ∑ h ∈ Finset.Icc 1 H, ‖S (pts α) N h‖/h ≤ H*(1/(2*κ*N)) := by
    have : ∑ h ∈ Finset.Icc 1 H, ‖S (pts α) N h‖/h ≤ ∑ _h ∈ Finset.Icc 1 H, 1/(2*κ*N) := by
      apply Finset.sum_le_sum
      intro h hh
      have hh' := (Finset.mem_Icc.mp hh).1
      have h0 : (0:ℝ) < h := by exact_mod_cast hh'
      rw [div_le_iff₀ h0]
      exact (oneFrequency hα hh' hN).trans (le_of_eq (by ring))
    simpa using this
  refine t.trans ?_
  calc _ ≤ 168/√N + 4/π*(√N*(1/(2*κ*N))) := by
        gcongr
        exact s.trans (by gcongr)
    _ = 168/√N + 4/π*(√N*(1/(2*κ*(√N*√N)))) := by rw [rr]
    _ = _ := by field_simp; ring

/-- The golden ratio has the property, with `κ = 1/4`. -/
theorem goldenBad : Bad ((1+√5)/2) (1/4) := by
  refine ⟨by norm_num,fun h hh m => ?_⟩
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h0 : (0:ℝ) < h := by linarith
  have s5 : √(5:ℝ)*√5 = 5 := Real.mul_self_sqrt (by norm_num)
  have s0 : 0 ≤ √(5:ℝ) := Real.sqrt_nonneg _
  have s3 : √(5:ℝ) ≤ 3 := by nlinarith
  let a : ℝ := (h:ℝ)*((1+√5)/2) - m
  let b : ℝ := (h:ℝ)*((1-√5)/2) - m
  have prod : a*b = ((m^2-m*h-h^2 : ℤ):ℝ) := by
    simp only [a,b]; push_cast; linear_combination -(h:ℝ)^2/4*s5
  have hne : (h:ℤ) ≠ 0 := by omega
  have na : a ≠ 0 := by
    have := (Real.goldenRatio_irrational.intCast_mul hne).ne_int m
    exact sub_ne_zero.mpr (by simpa [Real.goldenRatio] using this)
  have nb : b ≠ 0 := by
    have := (Real.goldenConj_irrational.intCast_mul hne).ne_int m
    exact sub_ne_zero.mpr (by simpa [Real.goldenConj] using this)
  have one : 1 ≤ |a| * |b| := by
    rw [← abs_mul, prod, ← Int.cast_abs]
    have : (m^2-m*h-h^2 : ℤ) ≠ 0 := by
      intro e
      rw [e, Int.cast_zero] at prod
      exact mul_ne_zero na nb prod
    exact_mod_cast Int.one_le_abs this
  have hb : |b| ≤ |a| + 3*h := by
    have e : b = a - h*√5 := by simp only [a,b]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ (h:ℝ)*√5 by positivity)]
    nlinarith
  change 1/4/(h:ℝ) ≤ |a|
  rw [div_le_iff₀ h0]
  by_contra! c
  have ha := abs_nonneg a
  have a1 : |a| < 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hb ha]

/-- x.nt.equidistribution.golden.solution. The discrepancy of `{α}, …, {Nα}` is at most `C/√N`;
the golden ratio is an example. -/
theorem golden : (∀ α κ : ℝ, Bad α κ → ∃ C, ∀ N : ℕ, 1 ≤ N → disc (pts α) N ≤ C/√N) ∧
    Bad ((1+√5)/2) (1/4) :=
  ⟨fun _ κ h => ⟨168+2/(π*κ),fun _ hN => bound h hN⟩,goldenBad⟩

end Arche.Lessons.Equidistribution.Golden
