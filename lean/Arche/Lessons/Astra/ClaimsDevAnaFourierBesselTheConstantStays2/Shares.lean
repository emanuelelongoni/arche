import Arche.Lessons.FourierPointwise.Shared

open Arche.Lessons.FourierPointwise.Shared
open scoped Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays2.Shares

lemma add {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g) (n : ℤ) :
    coeff (fun x => f x + g x) n = coeff f n + coeff g n := by
  simp only [coeff, add_mul]
  exact intervalIntegral.integral_add ((cf.mul (wave_cont _)).intervalIntegrable _ _)
    ((cg.mul (wave_cont _)).intervalIntegrable _ _)

lemma pure (m n : ℤ) : coeff (wave m) n = if m = n then 1 else 0 := by
  simp only [coeff, wave_mul, wave_mean, ← sub_eq_add_neg, sub_eq_zero]

lemma const (z : ℂ) (n : ℤ) : coeff (fun _ => z) n = if n = 0 then z else 0 := by
  rw [coeff, intervalIntegral.integral_const_mul, wave_mean]
  simp

def square (x : ℝ) : ℂ := 3 + 4*(Real.cos (2*π*x) : ℂ)^2

lemma expand (x : ℝ) :
    square x = 5 + wave 2 x + wave (-2) x := by
  have e : Real.cos (4*π*x) = 2*Real.cos (2*π*x)^2 - 1 := by
    rw [show 4*π*x = 2*(2*π*x) by ring, Real.cos_two_mul]
  have h : wave 2 x + wave (-2) x = 2 * (Real.cos (4*π*x) : ℂ) := by
    rw [wave_trig, wave_trig]
    norm_num
    rw [show 2*(π:ℂ)*2*x = 4*π*x by ring]
    ring
  rw [add_assoc, h, e, square]
  push_cast
  ring

theorem shares_of_a_square :
    (∀ x, square x = 5 + wave 2 x + wave (-2) x) ∧
    coeff square 0 = 5 ∧ coeff square 1 = 0 ∧ coeff square 2 = 1 := by
  have e (n : ℤ) : coeff square n =
      (if n = 0 then 5 else 0) + (if 2 = n then 1 else 0) + (if -2 = n then 1 else 0) := by
    rw [show square = fun x => 5 + wave 2 x + wave (-2) x from funext expand,
      add (f := fun x => 5 + wave 2 x) (by fun_prop) (wave_cont (-2)),
      add (f := fun _ => 5) continuous_const (wave_cont 2), const, pure, pure]
  refine ⟨expand, ?_⟩
  norm_num [e]

lemma wave_half (n : ℤ) : wave n (1/2) = (-1 : ℂ)^n := by
  unfold wave
  rw [show 2 * (π : ℂ) * Complex.I * n * ((1/2 : ℝ) : ℂ) =
    (n : ℂ) * (π * Complex.I) by push_cast; ring,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

lemma shift {f : ℝ → ℂ} (hp : Function.Periodic f 1) (a : ℝ) (n : ℤ) :
    coeff (fun x => f (x+a)) n = wave n a * coeff f n := by
  let g (x : ℝ) := f x * wave (-n) x
  have pg : Function.Periodic g 1 := fun x => by simp only [g, hp x, wave_per (-n) x]
  have eg : (∫ x in (0 : ℝ)..1, g (x+a)) = coeff f n := by
    rw [intervalIntegral.integral_comp_add_right g, zero_add, add_comm 1 a,
      pg.intervalIntegral_add_eq a 0, zero_add]
    rfl
  have e : (fun x => f (x+a) * wave (-n) x) = fun x => wave n a * g (x+a) := by
    funext x
    unfold g
    rw [show wave (-n) x = wave (-n) (x+a) * wave n a by
      simpa using wave_sub (-n) (x+a) a]
    ring
  change (∫ x in (0 : ℝ)..1, f (x+a) * wave (-n) x) = _
  rw [e, intervalIntegral.integral_const_mul, eg]

def changes (f : ℝ → ℂ) := Continuous f ∧ Function.Periodic f 1 ∧ ∀ x, f (x + 1/2) = -f x

lemma even_zero {f : ℝ → ℂ} (hf : changes f) {n : ℤ} (hn : Even n) : coeff f n = 0 := by
  have h := shift hf.2.1 (1/2) n
  rw [wave_half, hn.neg_one_zpow, one_mul] at h
  simp only [coeff, hf.2.2, neg_mul, intervalIntegral.integral_neg] at h
  exact neg_eq_self.mp h

lemma odd_wave (n : ℤ) (hn : Odd n) : changes (wave n) := by
  refine ⟨wave_cont _, wave_per _, fun x => ?_⟩
  rw [show wave n (x+1/2) = wave n x * wave n (1/2) by
    simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add],
    wave_half, hn.neg_one_zpow, mul_neg_one]

theorem half_turn_changes_sign :
    (∀ n : ℤ, (∀ f, changes f → coeff f n = 0) ↔ Even n) ∧
    (∀ f, changes f → coeff f 0 = 0 ∧ coeff f 2 = 0 ∧ coeff f (-4) = 0) ∧
    (let g := fun x => wave 1 x + wave 3 x
     changes g ∧ coeff g 1 = 1 ∧ coeff g 3 = 1) := by
  refine ⟨fun n => ⟨?_, fun he _ hf => even_zero hf he⟩, fun _ hf =>
    ⟨even_zero hf (by decide), even_zero hf (by decide), even_zero hf (by decide)⟩, ?_⟩
  · intro h
    by_contra he
    have := h _ (odd_wave n (Int.not_even_iff_odd.mp he))
    simp [pure] at this
  · have a := odd_wave 1 (by decide)
    have b := odd_wave 3 (by decide)
    refine ⟨⟨a.1.add b.1, fun x => by simp only [a.2.1 x, b.2.1 x], fun x => ?_⟩, ?_⟩
    · simp only [a.2.2 x, b.2.2 x, neg_add]
    · norm_num [add a.1 b.1, pure]

end Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays2.Shares
