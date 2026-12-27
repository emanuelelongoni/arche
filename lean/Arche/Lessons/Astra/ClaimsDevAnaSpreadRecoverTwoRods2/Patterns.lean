import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods2.Patterns
open Real MeasureTheory Set

def heat (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, (√(4*π*t))⁻¹ * exp (-(1/(4*t))*(x-y)^2) * f y

private lemma sine_im (u a : ℝ) :
    (Complex.exp ((u:ℂ) + (a:ℂ) * Complex.I)).im = exp u * sin a := by
  simp [Complex.exp_im]

theorem mode (t : ℝ) (ht : 0 < t) (k c A x : ℝ) :
    heat t (fun y => A * sin (k*y+c)) x = A * exp (-(k^2*t)) * sin (k*x+c) := by
  let b : ℂ := -(1/(4*(t:ℂ)))
  let d : ℂ := x/(2*(t:ℂ)) + k * Complex.I
  let e : ℂ := -(x:ℂ)^2/(4*t) + c * Complex.I
  have nt : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hb : b.re < 0 := by
    have h : b = ((-(1/(4*t)) : ℝ) : ℂ) := by unfold b; push_cast; rfl
    rw [h,Complex.ofReal_re]
    exact neg_neg_of_pos (by positivity)
  have h1 (y : ℝ) : b * y ^ 2 + d * y + e =
      ((-(1/(4*t))*(x-y)^2 : ℝ) : ℂ) + ((k*y+c : ℝ) : ℂ)*Complex.I := by
    unfold b d e
    push_cast
    ring
  have h2 : e - d^2/(4*b) =
      ((-(k^2*t) : ℝ) : ℂ) + ((k*x+c : ℝ) : ℂ) * Complex.I := by
    unfold e d b
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
    ring
  have h3 : ((π:ℂ) / -b) ^ (1/2:ℂ) = ((√(4*π*t)):ℂ) := by
    rw [sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    congr 1
    · unfold b
      push_cast
      field_simp
    · push_cast
      rfl

  have aux := integral_im (integrable_cexp_quadratic' hb d e)
  rw [integral_cexp_quadratic hb,h2,h3] at aux
  change (∫ y : ℝ, (Complex.exp (b * y ^ 2 + d * y + e)).im) =
    ((↑√(4 * π * t) : ℂ) * Complex.exp (↑(-(k ^ 2 * t)) + ↑(k * x + c) * Complex.I)).im at aux
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sine_im] at aux
  simp_rw [h1,sine_im] at aux
  unfold heat
  simp_rw [show ∀ y : ℝ, (√(4*π*t))⁻¹ * exp (-(1/(4*t))*(x-y)^2) * (A * sin (k*y+c)) =
    (A / √(4*π*t)) * (exp (-(1/(4*t))*(x-y)^2) * sin (k*y+c)) from fun y => by ring]
  rw [integral_const_mul,aux]
  have np : √(4*π*t) ≠ 0 := by positivity
  field_simp

def hidden (t : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ x, |heat t (fun y => sin (k*y)) x| < 1/1000

lemma iff_hidden (t : ℝ) (ht : 0 < t) (k : ℕ) (hk : 1 ≤ k) :
    hidden t k ↔ 1000 < exp ((k:ℝ)^2*t) := by
  have h (x : ℝ) : |heat t (fun y => sin (k*y)) x| =
      (exp ((k:ℝ)^2*t))⁻¹ * |sin (k*x)| := by
    simpa only [add_zero,one_mul,exp_neg,abs_mul,abs_inv,abs_of_pos (exp_pos _)]
      using congrArg abs (mode t ht k 0 1 x)
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have eq : (exp ((k:ℝ)^2*t))⁻¹ < 1/1000 ↔ 1000 < exp ((k:ℝ)^2*t) := by
    rw [← one_div,div_lt_div_iff₀ (exp_pos _) (by norm_num)]
    simp
  constructor
  · intro a
    have b := a.2 (π/2/k)
    rw [h,mul_div_cancel₀ _ hp.ne',sin_pi_div_two,abs_one,mul_one] at b
    exact eq.mp b
  · intro a
    refine ⟨hk,fun x => ?_⟩
    rw [h]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)) (eq.mpr a)

lemma high {x : ℝ} (h : 9 ≤ x) : 1000 < exp x := by
  calc
    _ < (5/2 : ℝ)^9 := by norm_num
    _ ≤ exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = exp 9 := by rw [← exp_natCast_mul]; norm_num
    _ ≤ _ := exp_le_exp.mpr h

lemma low {x : ℝ} (h : x ≤ 25/4) : exp x < 1000 := by
  apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
  calc
    exp x ^ 4 = exp (4*x) := by rw [← exp_natCast_mul]; norm_num
    _ ≤ exp 25 := exp_le_exp.mpr (by linarith)
    _ = exp 1 ^ 25 := by rw [← exp_natCast_mul]; norm_num
    _ ≤ (3 : ℝ)^25 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ < 1000 ^ 4 := by norm_num

lemma least (t : ℝ) (ht : 0 < t) (n : ℕ) (hn : 1 ≤ n)
    (hi : 9 ≤ (n:ℝ)^2 * t) (lo : ((n:ℝ)-1)^2 * t ≤ 25/4) :
    IsLeast {k | hidden t k} n := by
  refine ⟨(iff_hidden t ht n hn).mpr (high hi),?_⟩
  intro k hk
  by_contra! bad
  have le : (k:ℝ) + 1 ≤ n := by exact_mod_cast bad
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg k) (show (k:ℝ) ≤ n-1 by linarith) 2
  exact (low ((mul_le_mul_of_nonneg_right sq ht.le).trans lo)).not_ge
    ((iff_hidden t ht k hk.1).mp hk).le

theorem hidden_pattern :
    IsLeast {k | hidden 1 k} 3 ∧ IsLeast {k | hidden (1/4) k} 6 ∧
    IsLeast {k | hidden 4 k} 2 := by
  refine ⟨least 1 (by norm_num) 3 ?_ ?_ ?_, least _ (by norm_num) 6 ?_ ?_ ?_,
    least 4 (by norm_num) 2 ?_ ?_ ?_⟩ <;> norm_num

/-- Even a prescribed difference at one location is possible at every positive tolerance. -/
def ArbitraryGap (ε : ℝ) : Prop := ∀ x₀ A : ℝ, ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
    (∃ B : ℝ, ∀ x, |f x| ≤ B ∧ |g x| ≤ B) ∧ g x₀ - f x₀ = A ∧
    ∀ x, |heat 1 g x - heat 1 f x| < ε

theorem what_is_known : ArbitraryGap (1/10^9) ∧ ∀ ε : ℝ, 0 < ε → ArbitraryGap ε := by
  suffices h : ∀ ε : ℝ, 0 < ε → ArbitraryGap ε from ⟨h _ (by norm_num),h⟩
  intro ε he x₀ A
  obtain ⟨n,hn⟩ := exists_nat_gt (|A|/ε)
  let c := π/2 - n*x₀
  let g := fun y : ℝ => A * sin (n*y+c)
  refine ⟨fun _ => 0,g,continuous_const,by unfold g; fun_prop,⟨|A|,?_⟩,?_,?_⟩
  · intro x
    simp only [abs_zero,g,abs_mul]
    exact ⟨abs_nonneg _,mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)⟩
  · unfold g c
    rw [show (n:ℝ)*x₀ + (π/2 - n*x₀) = π/2 by ring,sin_pi_div_two,mul_one,sub_zero]
  · intro x
    have z : heat 1 (fun _ => 0) x = 0 := by simp [heat]
    have big : |A|/ε < exp ((n:ℝ)^2) :=
      hn.trans_le ((show (n:ℝ) ≤ (n:ℝ)^2 + 1 by nlinarith [sq_nonneg ((n:ℝ)-1)]).trans
        (add_one_le_exp _))
    unfold g
    rw [z,sub_zero,mode 1 one_pos,mul_one,abs_mul,abs_mul,abs_of_pos (exp_pos _),exp_neg]
    apply lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))
    rw [← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),mul_comm]
    exact (div_lt_iff₀ he).mp big

end Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods2.Patterns
