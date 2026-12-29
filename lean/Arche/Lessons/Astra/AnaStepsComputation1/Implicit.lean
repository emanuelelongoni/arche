import Mathlib

namespace Arche.Lessons.Astra.AnaStepsComputation1.Implicit

open Set
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Dissipative (T : ℝ) (f : ℝ → V → V) :=
  ∀ t ∈ Icc 0 T, ∀ x w, ⟪f t x - f t w,x-w⟫ ≤ 0

variable {T h M : ℝ} {f : ℝ → V → V}

lemma perturbed (hf : Dissipative T f) {s : ℝ} (hs : s ∈ Icc 0 T) (hh : 0 ≤ h)
    {z w x u r : V} (hx : x = z + h • f s x + r) (hu : u = w + h • f s u) :
    ‖x-u‖ ≤ ‖z-w‖ + ‖r‖ := by
  by_cases e : x = u
  · rw [e,sub_self,norm_zero]; positivity
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  have diff : x-u = z-w+r + h • (f s x - f s u) := by
    calc
      _ = (z + h • f s x + r) - (w + h • f s u) := congrArg₂ (· - ·) hx hu
      _ = _ := by rw [smul_sub]; abel
  apply le_of_mul_le_mul_right _ pos
  calc
    ‖x-u‖ * ‖x-u‖ = ⟪z-w+r + h • (f s x - f s u),x-u⟫ := by
      rw [← diff,real_inner_self_eq_norm_sq,pow_two]
    _ ≤ ⟪z-w+r,x-u⟫ := by
      rw [inner_add_left,real_inner_smul_left]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hh (hf s hs x u))
    _ ≤ ‖z-w+r‖ * ‖x-u‖ := real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_add_le _ _) pos.le

theorem contraction (hf : Dissipative T f) {t : ℝ} (ht : t+h ∈ Icc 0 T) (hh : 0 < h)
    {z w x u : V} (hx : x = z + h • f (t+h) x) (hu : u = w + h • f (t+h) u) :
    ‖x-u‖ ≤ ‖z-w‖ ∧ (z = w → x = u) := by
  have hle : ‖x-u‖ ≤ ‖z-w‖ := by
    simpa using perturbed hf ht hh.le (r := 0) (by simpa using hx) hu
  exact ⟨hle,fun e => by simpa [e,sub_eq_zero] using hle⟩

/-- Differentiate the endpoint Taylor remainder as the endpoint moves:
the velocity terms cancel and only the weighted acceleration remains. -/
lemma remainder {a b : ℝ} (hab : a ≤ b) (y v g : ℝ → V)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (v t) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (g t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ M) :
    ‖y b - y a - (b-a) • v b‖ ≤ (b-a)^2 * M / 2 := by
  let R (t : ℝ) := y t - y a - (t-a) • v t
  have d (t) (ht : t ∈ Icc a b) :
      HasDerivWithinAt R (-((t-a) • g t)) (Icc a b) t := by
    convert ((hy t ht).sub_const (y a)).sub
      (((hasDerivAt_id' t).sub_const a).hasDerivWithinAt.smul (hv t ht)) using 1
    simp
  have bd (t : ℝ) : HasDerivAt (fun s => (s-a)^2*M/2) ((t-a)*M) t := by
    convert ((((hasDerivAt_id' t).sub_const a).pow 2).mul_const M).div_const 2 using 1
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := R) (a := a) (b := b)
    (f' := fun t => -((t-a) • g t)) (fun t ht => (d t ht).continuousWithinAt)
    (fun t ht => (d t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by simp [R]) bd (by
      intro t ht
      rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact mul_le_mul_of_nonneg_left (hg t (Ico_subset_Icc_self ht)) (sub_nonneg.mpr ht.1))
  exact h (right_mem_Icc.mpr hab)

/-- The estimate does not need finite dimensionality. We use derivatives
within the closed interval, including at the two endpoints. -/
theorem error (hf : Dissipative T f) (hT : 0 ≤ T) (y : ℝ → V)
    (hy : ContDiffOn ℝ 2 y (Icc 0 T))
    (ode : ∀ t ∈ Icc 0 T, derivWithin y (Icc 0 T) t = f t (y t))
    (bound : ∀ t ∈ Icc 0 T, ‖iteratedDerivWithin 2 y (Icc 0 T) t‖ ≤ M)
    (N : ℕ) (hN : 0 < N) (hs : h = T / N)
    (z : ℕ → V) (init : z 0 = y 0)
    (step : ∀ k < N, z (k+1) = z k + h • f ((k+1:ℕ)*h) (z (k+1))) :
    ∀ k ≤ N, ‖y (k*h) - z k‖ ≤ (k*h)*M/2*h := by
  have hh : 0 ≤ h := hs ▸ by positivity
  have time (i : ℕ) (hi : i ≤ N) : (i:ℝ)*h ∈ Icc 0 T := by
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (N:ℝ)*h := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh
      _ = T := by rw [hs]; field_simp
  intro k hk
  induction k with
  | zero => simp [init]
  | succ k ih =>
    have prev := ih (by omega)
    have next := step k (by omega)
    by_cases zero : h = 0
    · rw [zero,zero_smul,add_zero] at next
      rw [next]
      simpa [zero] using prev
    have pos : 0 < T := lt_of_le_of_ne hT (by intro ht; apply zero; rw [hs,← ht,zero_div])
    let a := (k:ℝ)*h
    let b := ((k+1:ℕ):ℝ)*h
    have dt : b-a = h := by unfold a b; push_cast; ring
    have ab : a ≤ b := sub_nonneg.mp (dt.symm ▸ hh)
    have hb : b ∈ Icc 0 T := time _ hk
    have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc (time k (by omega)).1 hb.2
    have diff : DifferentiableOn ℝ (derivWithin y (Icc 0 T)) (Icc 0 T) := by
      rw [← iteratedDerivWithin_one]
      exact hy.differentiableOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc pos)
    have rem := remainder ab y (derivWithin y (Icc 0 T)) (iteratedDerivWithin 2 y (Icc 0 T))
      (fun t ht => ((hy.differentiableOn (by norm_num)) t (sub ht)).hasDerivWithinAt.mono sub)
      (by
        intro t ht
        rw [show 2 = 1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
        exact (diff t (sub ht)).hasDerivWithinAt.mono sub)
      (fun t ht => bound t (sub ht))
    rw [dt,ode b hb] at rem
    let r := y b - y a - h • f b (y b)
    have eq : y b = y a + h • f b (y b) + r := by unfold r; abel
    calc
      ‖y b - z (k+1)‖ ≤ ‖y a - z k‖ + ‖r‖ := perturbed hf hb hh eq next
      _ ≤ a*M/2*h + h^2*M/2 := add_le_add prev rem
      _ = b*M/2*h := by rw [show b = a+h by linarith]; ring

theorem implicit_method (hf : Dissipative T f) :
    (∀ (t h : ℝ), t+h ∈ Icc 0 T → 0 < h → ∀ z w x u : V,
      x = z + h • f (t+h) x → u = w + h • f (t+h) u →
      ‖x-u‖ ≤ ‖z-w‖ ∧ (z = w → x = u)) ∧
    (0 ≤ T → ∀ (y : ℝ → V) (M : ℝ), ContDiffOn ℝ 2 y (Icc 0 T) →
      (∀ t ∈ Icc 0 T, derivWithin y (Icc 0 T) t = f t (y t)) →
      (∀ t ∈ Icc 0 T, ‖iteratedDerivWithin 2 y (Icc 0 T) t‖ ≤ M) →
      ∀ N : ℕ, 0 < N → ∀ h : ℝ, h = T / N → ∀ z : ℕ → V,
        z 0 = y 0 →
        (∀ k < N, z (k+1) = z k + h • f ((k+1:ℕ)*h) (z (k+1))) →
        ∀ k ≤ N, ‖y (k*h) - z k‖ ≤ (k*h)*M/2*h) :=
  ⟨fun _ _ ht hh _ _ _ _ => contraction hf ht hh,
    fun hT y _ hy ode bound N hN _ => error hf hT y hy ode bound N hN⟩

end Arche.Lessons.Astra.AnaStepsComputation1.Implicit
