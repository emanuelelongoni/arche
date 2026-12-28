import Arche.Lessons.Next.CxWaves.Localisation
import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Wave

open Arche.Lessons.Next.CxWaves Shift Localisation
open intervalIntegral
theorem certificate (g : ℝ → ℂ) (hg : Continuous g) (_hp : Function.Periodic g 1) :
    let f := fun x => (wave 1 x - 1) * g x
    (∀ n, coeff f n = coeff g (n-1) - coeff g n) ∧
    ∀ N : ℕ, partialSum N f 0 = coeff g (-N-1) - coeff g N := by
  intro f
  have eq (n : ℤ) : coeff f n = coeff g (n-1) - coeff g n := by
    unfold coeff
    rw [← integral_sub (f := fun x => g x * wave (-(n-1)) x) (g := fun x => g x * wave (-n) x) ((hg.mul (wave_continuous _)).intervalIntegrable _ _)
      ((hg.mul (wave_continuous _)).intervalIntegrable _ _)]
    apply integral_congr
    intro x _
    have a : wave (-(n-1)) x = wave 1 x * wave (-n) x := by
      unfold wave
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp [f]
    rw [a]
    ring
  refine ⟨eq, fun N => ?_⟩
  have b := Finset.sum_Ico_int_sub N (fun j => coeff g (j-1))
  simp only [add_sub_cancel_right] at b
  unfold partialSum
  simp only [eq, wave, Complex.ofReal_zero, mul_zero, Complex.exp_zero,mul_one]
  rw [← Finset.insert_right_Ico (show -(N:ℤ) ≤ N by omega),Finset.sum_insert (by simp),b]
  abel

theorem half (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f 1)
    (n : ℤ) (hn : n ≠ 0) :
    let a := 1 / (2 * (n:ℝ))
    coeff f n = (∫ x in (0:ℝ)..1, (f x - f (x+a)) * wave (-n) x) / 2 ∧
    ∃ t ∈ Set.Icc (0:ℝ) 1, (∀ x ∈ Set.Icc (0:ℝ) 1, ‖f x - f (x+a)‖ ≤ ‖f t - f (t+a)‖) ∧
      ‖coeff f n‖ ≤ ‖f t - f (t+a)‖ / 2 := by
  intro a
  have w : wave (-n) a = -1 := by
    unfold wave a
    rw [← Complex.exp_neg_pi_mul_I]
    congr 1
    push_cast
    have ne : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
  let F := fun x => f x * wave (-n) x
  have p : Function.Periodic F 1 := fun x => by simp only [F,hp x,wave_periodic]
  have s : (∫ x in (0:ℝ)..1, F (x+a)) = coeff f n := by
    rw [integral_comp_add_right]
    simpa [coeff,F,add_comm a] using p.intervalIntegral_add_eq a 0
  have e : coeff f n = (∫ x in (0:ℝ)..1, (f x - f (x+a)) * wave (-n) x) / 2 := by
    have c : Continuous F := hf.mul (wave_continuous _)
    rw [integral_congr (g := fun x => F x + F (x+a)) (by
      intro x _
      simp only [F,wave_add,w]
      ring),integral_add (f := F) (g := fun x => F (x+a)) (c.intervalIntegrable _ _)
        ((c.comp (continuous_id.add continuous_const)).intervalIntegrable _ _),s]
    change coeff f n = (coeff f n + coeff f n) / 2
    ring
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    (show Continuous (fun x => ‖f x - f (x+a)‖) by fun_prop).continuousOn
  refine ⟨e,t,ht,fun x hx => hm hx,?_⟩
  rw [e,norm_div,Complex.norm_ofNat]
  gcongr
  have b := norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun x => (f x - f (x+a)) * wave (-n) x) (C := ‖f t - f (t+a)‖) (by
      intro x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      have nw : ‖wave (-n) x‖ = 1 := by simp [wave,Complex.norm_exp]
      rw [norm_mul,nw,mul_one]
      exact hm (Set.Ioc_subset_Icc_self hx))
  simpa using b
end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Wave
