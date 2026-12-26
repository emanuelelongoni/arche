import Mathlib
namespace Arche.Lessons.Astra.AnaStepsComputation4.Two
open Set Filter
open scoped Topology
noncomputable section

def clock (T : ℝ) (N k : ℕ) := (k:ℝ)*(T/N)

def converges (u v : ℝ) :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ T : ℝ, 0 < T → ∀ (f : ℝ → E → E) (y : ℝ → E) (z : ℕ → ℕ → E),
  ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ) →
  (∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ x w, ‖f t x - f t w‖ ≤ L * ‖x-w‖) →
  (∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t)) (Icc 0 T) t) →
  (∀ N k : ℕ, k + 2 ≤ N → z N (k+2) = z N (k+1) + (T/N) •
    (v • f (clock T N (k+1)) (z N (k+1)) + u • f (clock T N k) (z N k))) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ j < 2, ‖y (clock T N j) - z N j‖ ≤ ε) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k ≤ N, ‖y (clock T N k) - z N k‖ ≤ ε

lemma necessary (u v : ℝ) (hc : converges u v) : u+v = 1 := by
  let z (N k : ℕ) := clock 1 N k * (u+v)
  have init : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ j < 2, ‖clock 1 N j - z N j‖ ≤ ε := by
    intro ε he
    have tend : Tendsto (fun n : ℕ => 1/(n:ℝ) - 1/n*(u+v)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.sub
        (tendsto_one_div_atTop_nhds_zero_nat.mul_const (u+v))
    filter_upwards [tend.norm.eventually (gt_mem_nhds (by simpa using he : ‖(0:ℝ)‖ < ε))]
      with N h
    intro j hj
    interval_cases j
    · simpa [clock,z] using he.le
    · simpa [clock,z] using h.le
  have out := hc ℝ 1 one_pos (fun _ _ => 1) id z continuousOn_const
    ⟨0,le_rfl,by simp⟩ (fun t _ => hasDerivWithinAt_id _ _)
    (by intro N k _;simp [clock,z];ring) init
  by_contra hn
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨N,hN,h⟩ := ((eventually_gt_atTop 0).and (out _ (half_pos pos))).exists
  have H := h N le_rfl
  have t : clock 1 N N = 1 := by unfold clock;field_simp
  simp only [id,z,t,one_mul] at H
  linarith

lemma estimate (e : ℕ → ℝ) {N : ℕ} {h D δ : ℝ} (hh : 0 < h) (hd : 0 ≤ D)
    (he : 0 < δ) (init : ∀ j < 2, e j ≤ δ)
    (step : ∀ k : ℕ, k+2 ≤ N → ∀ R : ℝ, e k ≤ R → e (k+1) ≤ R →
      e (k+2) ≤ (1+h*D)*R + h*δ) (j : ℕ) (hj : j ≤ N) :
    e j ≤ (δ + (N:ℝ)*h*δ)*Real.exp (N*(h*D)) := by
  let B (i : ℕ) := (δ + (i:ℝ)*h*δ)*(1+h*D)^i
  have base : 1 ≤ 1+h*D := le_add_of_nonneg_right (by positivity)
  have mono : Monotone B := by
    intro i j ij
    unfold B
    gcongr
  have bound (i : ℕ) (hi : i ≤ N) : e i ≤ B i := by
    induction i using Nat.twoStepInduction with
    | zero => simpa [B] using init 0 (by decide)
    | one => exact (init 1 (by decide)).trans (by simpa [B] using mono (Nat.zero_le 1))
    | more i ih jh =>
      refine (step i hi _ ((ih (by omega)).trans (mono (Nat.le_succ i))) (jh (by omega))).trans ?_
      have one := one_le_pow₀ base (n := i+2)
      have good := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ h*δ)
      unfold B
      rw [pow_succ _ (i+1)]
      rw [pow_succ _ (i+1)] at good
      push_cast
      simp only [Nat.succ_eq_add_one]
      linarith only [good]
  refine ((bound j hj).trans (mono hj)).trans ?_
  unfold B
  rw [Real.exp_natCast_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by simpa [add_comm] using Real.add_one_le_exp (h*D)) _) (by positivity)

end
end Arche.Lessons.Astra.AnaStepsComputation4.Two
