import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone1.Wave
open Complex Set Filter Topology
open scoped Real

noncomputable section

def freq (n : ℤ) : ℂ := 2 * π * I * n
def rate (n : ℤ) : ℝ := -4 * π^2 * n^2
def mode (n : ℤ) (h : ℝ → ℂ) (x t : ℝ) := h t * exp (freq n * x)

def Heat (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, 0 < t → HasDerivAt (u x) (deriv (deriv (fun y => u y t)) x) t

lemma spatial (n : ℤ) (h : ℝ → ℂ) (t x : ℝ) :
    HasDerivAt (fun y => mode n h y t) (freq n * mode n h x t) x ∧
    HasDerivAt (deriv (fun y => mode n h y t)) (rate n * mode n h x t) x := by
  have dx (z : ℝ) : HasDerivAt (fun y => mode n h y t) (freq n * mode n h z t) z := by
    have d := (((hasDerivAt_id' z).ofReal_comp.const_mul (freq n)).cexp.const_mul (h t))
    exact d.congr_deriv (by simp [mode]; ring)
  have eq : freq n ^ 2 = rate n := by
    simp only [freq, rate, mul_pow, I_sq]
    push_cast
    ring
  refine ⟨dx x, ?_⟩
  rw [show deriv (fun y => mode n h y t) = fun z => freq n * mode n h z t from
    funext fun z => (dx z).deriv]
  exact ((dx x).const_mul _).congr_deriv (by rw [← mul_assoc, ← sq, eq])

lemma periodic (n : ℤ) (h : ℝ → ℂ) (t : ℝ) :
    Function.Periodic (fun x => mode n h x t) 1 := by
  intro x
  have he : exp (freq n) = 1 := by
    unfold freq
    rw [mul_comm, exp_int_mul_two_pi_mul_I]
  simp [mode, mul_add, exp_add, he]

lemma equation (n : ℤ) (h : ℝ → ℂ) :
    Heat (mode n h) ↔ ∀ t, 0 < t → HasDerivAt h (rate n * h t) t := by
  constructor
  · intro hp t ht
    have ht' := hp 0 t ht
    rw [(spatial n h t 0).2.deriv] at ht'
    rw [show mode n h 0 = h from funext fun u => by simp [mode]] at ht'
    exact ht'
  · intro hd x t ht
    rw [(spatial n h t x).2.deriv]
    exact ((hd t ht).mul_const _).congr_deriv (by simp [mode, mul_assoc])

lemma solve (a : ℝ) (h : ℝ → ℂ) (hc : ContinuousWithinAt h (Ici 0) 0) :
    (∀ t, 0 < t → HasDerivAt h (a * h t) t) ↔
    ∀ t, 0 ≤ t → h t = h 0 * Real.exp (a*t) := by
  have d (b t : ℝ) :
      HasDerivAt (fun u => (Real.exp (b*u) : ℂ)) (Real.exp (b*t) * (b:ℂ)) t := by
    simpa using! (((hasDerivAt_id' t).const_mul b).exp.ofReal_comp)
  constructor
  · intro hd
    let H (t : ℝ) := h t * Real.exp (-a*t)
    have dz (t : ℝ) (ht : 0 < t) : HasDerivAt H 0 t := by
      exact ((hd t ht).mul (d (-a) t)).congr_deriv (by push_cast; ring)
    have he : ∀ t : ℝ, 0 < t → H t = H 1 := by
      intro t ht
      exact (show IsOpen (Ioi (0:ℝ)) from isOpen_Ioi).is_const_of_deriv_eq_zero isPreconnected_Ioi
        (f := H) (fun u hu => (dz u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => (dz u hu).deriv) ht (by norm_num)
    have h0 : H 0 = H 1 := by
      have ch : ContinuousWithinAt H (Ioi 0) 0 :=
        (hc.mono Ioi_subset_Ici_self).mul (by fun_prop)
      have ee : (fun _ => H 1) =ᶠ[𝓝[>] (0:ℝ)] H := by
        filter_upwards [self_mem_nhdsWithin] with x hx using (he x hx).symm
      exact tendsto_nhds_unique ch (tendsto_const_nhds.congr' ee)
    intro t ht
    have e : H t = H 0 := ht.eq_or_lt.elim (fun e => by rw [e]) (fun p => (he t p).trans h0.symm)
    simp only [H, mul_zero, Real.exp_zero, ofReal_one, div_one, neg_mul, Real.exp_neg,
      ofReal_inv, ← div_eq_mul_inv] at e
    exact (div_eq_iff (ofReal_ne_zero.mpr (Real.exp_pos _).ne')).mp e
  · intro hs t ht
    have e : (fun u => h 0 * Real.exp (a*u)) =ᶠ[𝓝 t] h :=
      (eventually_gt_nhds ht).mono fun u hu => (hs u hu.le).symm
    exact (((d a t).const_mul (h 0)).congr_of_eventuallyEq e.symm).congr_deriv
      (by rw [hs t ht.le]; ring)

theorem wave :
    (∀ (n : ℤ) (h : ℝ → ℂ), ContinuousWithinAt h (Ici 0) 0 →
      (Heat (mode n h) ↔ ∀ t, 0 ≤ t → h t = h 0 * Real.exp (rate n * t))) ∧
    (∀ (n : ℤ) (h : ℝ → ℂ) (t : ℝ), Function.Periodic (fun x => mode n h x t) 1) ∧
    (∀ (n : ℤ) (t : ℝ), Real.exp (rate n * t) = Real.exp (-4 * π^2 * t) ^ n.natAbs^2) ∧
    (∀ t : ℝ, Real.exp (-4 * π^2 * t) = 1/2 → Real.exp (rate 10 * t) = 1/2^100) := by
  have pow (n : ℤ) (t : ℝ) :
      Real.exp (rate n * t) = Real.exp (-4 * π^2 * t) ^ n.natAbs^2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    unfold rate
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    ring
  refine ⟨fun n h hc => (equation n h).trans (solve (rate n) h hc), periodic, pow, ?_⟩
  intro t ht
  rw [pow, ht, div_pow, one_pow]
  rfl

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone1.Wave
