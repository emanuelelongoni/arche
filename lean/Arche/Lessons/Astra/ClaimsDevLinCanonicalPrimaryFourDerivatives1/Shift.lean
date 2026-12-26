import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Shift

open Polynomial Real
noncomputable section

def diffN (n : ℕ) (y : ℝ → ℝ) : Prop :=
  ∀ j < n, Differentiable ℝ (deriv^[j] y)

def shift (l : ℝ) (y : ℝ → ℝ) : ℝ → ℝ := fun x => deriv y x - l * y x

lemma diff_succ (n : ℕ) (y : ℝ → ℝ) :
    diffN (n + 1) y ↔ Differentiable ℝ y ∧ diffN n (deriv y) := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ n), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h, hd⟩ (_|i) hi
    · exact h
    · exact hd i (Nat.lt_of_succ_lt_succ hi)

private lemma combine (l : ℝ) {n : ℕ} {u v : ℝ → ℝ} (hu : diffN n u) (hv : diffN n v) :
    diffN n (fun x => u x - l * v x) := by
  induction n generalizing u v with
  | zero => intro j hj; omega
  | succ n ih =>
    obtain ⟨du, hu⟩ := (diff_succ n u).mp hu
    obtain ⟨dv, hv⟩ := (diff_succ n v).mp hv
    refine (diff_succ _ _).mpr ⟨du.sub (dv.const_mul l), ?_⟩
    have e : deriv (fun x => u x - l * v x) = fun x => deriv u x - l * deriv v x := by
      funext x
      rw [deriv_fun_sub (du x) ((dv.const_mul l) x), deriv_const_mul l (dv x)]
    rw [e]
    exact ih hu hv

/-- The exponential change of unknown turns D − l into ordinary differentiation. -/
lemma product (l : ℝ) (u : ℝ → ℝ) (hu : Differentiable ℝ u) :
    shift l (fun x => exp (l * x) * u x) = fun x => exp (l * x) * deriv u x := by
  funext x
  have he : HasDerivAt (fun t => exp (l * t)) (exp (l * x) * l) x := by
    simpa using ((hasDerivAt_id' x).const_mul l).exp
  unfold shift
  rw [(he.mul (hu x).hasDerivAt).deriv]
  ring

private lemma drop (n : ℕ) (p : ℝ[X]) :
    p ∈ degreeLT ℝ (n + 1) ↔ derivative p ∈ degreeLT ℝ n := by
  rw [mem_degreeLT, mem_degreeLT, degree_lt_iff_coeff_zero, degree_lt_iff_coeff_zero]
  constructor
  · intro h m hm
    rw [coeff_derivative, h (m+1) (by omega), zero_mul]
  · intro h m hm
    obtain _|m := m
    · omega
    have e := h m (by omega)
    rw [coeff_derivative] at e
    exact (mul_eq_zero.mp e).resolve_right (by positivity)

private lemma primitive (p : ℝ[X]) : ∃ q : ℝ[X], derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    exact ⟨u + v, map_add _ _ _⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a / (↑(n+1) : ℝ)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel, div_mul_cancel₀ _ (by positivity)]

private lemma smooth (n : ℕ) (l : ℝ) (p : ℝ[X]) :
    diffN n (fun x => exp (l * x) * p.eval x) := by
  induction n generalizing p with
  | zero => intro j hj; omega
  | succ n ih =>
    have d : Differentiable ℝ (fun x => exp (l * x)) := by fun_prop
    refine (diff_succ _ _).mpr ⟨d.mul p.differentiable, ?_⟩
    have e : deriv (fun x => exp (l * x) * p.eval x) =
        fun x => exp (l * x) * (derivative p + C l * p).eval x := by
      funext x
      have h := congrFun (product l _ p.differentiable) x
      simp only [shift, p.deriv] at h
      rw [eval_add, eval_mul, eval_C]
      linear_combination h
    rw [e]
    exact ih _

theorem solutions (n : ℕ) (l : ℝ) (y : ℝ → ℝ) :
    diffN n y ∧ (shift l)^[n] y = 0 ↔
      ∃ p : ℝ[X], p ∈ degreeLT ℝ n ∧ ∀ x, y x = exp (l * x) * p.eval x := by
  induction n generalizing y with
  | zero =>
    constructor
    · rintro ⟨_, h⟩
      change y = 0 at h
      exact ⟨0, Submodule.zero_mem _, by simp [h]⟩
    · rintro ⟨p, hp, e⟩
      have z : p = 0 := by
        ext m
        exact ((degree_lt_iff_coeff_zero p 0).mp (mem_degreeLT.mp hp)) m (by omega)
      refine ⟨fun j hj => by omega, ?_⟩
      change y = 0
      funext x
      simp [e, z]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    constructor
    · rintro ⟨hy, h⟩
      obtain ⟨dy, hd⟩ := (diff_succ n y).mp hy
      have lower : diffN n y := fun j hj => hy j (by omega)
      obtain ⟨p, hp, e⟩ := (ih (shift l y)).mp ⟨combine l hd lower, h⟩
      obtain ⟨q, hq⟩ := primitive p
      let u := fun x => exp (-l * x) * y x
      have du : Differentiable ℝ u := (show Differentiable ℝ (fun x => exp (-l * x)) by
        fun_prop).mul dy
      have eq : y = fun x => exp (l * x) * u x := by
        funext x
        simp [u, neg_mul, exp_neg, ← mul_assoc, exp_ne_zero]
      have same : Set.EqOn (deriv u) (deriv (fun x => q.eval x)) Set.univ := by
        intro x _
        have step := e x
        rw [eq, product l u du] at step
        rw [q.deriv, hq]
        exact mul_left_cancel₀ (exp_ne_zero _) step
      obtain ⟨c, hc⟩ := isOpen_univ.exists_eq_add_of_deriv_eq isPreconnected_univ
        du.differentiableOn q.differentiable.differentiableOn same
      refine ⟨q + C c, (drop _ _).mpr ?_, ?_⟩
      · simpa [hq] using hp
      · intro x
        rw [eq, eval_add, eval_C]
        exact congrArg (exp (l * x) * ·) (hc (Set.mem_univ x))
    · rintro ⟨p, hp, e⟩
      rw [show y = _ from funext e]
      refine ⟨smooth _ _ _, (ih _).mpr ?_⟩
      rw [product l _ p.differentiable]
      have d : deriv (fun x => p.eval x) = fun x => (derivative p).eval x :=
        funext fun _ => p.deriv
      rw [d]
      exact ⟨derivative p, (drop n p).mp hp, fun _ => rfl⟩

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Shift
