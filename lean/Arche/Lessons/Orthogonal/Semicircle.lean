import Mathlib
noncomputable section
open Polynomial MeasureTheory Filter Topology
namespace Arche.Lessons.Orthogonal.Semicircle

open Real
def p : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => X*p (n+1)-p n
/-- x.ana.orthogonal.semicircle.solution, including the endpoint identity. -/
theorem trig (n : ℕ) (t : ℝ) :
    eval (2*cos t) (p n)*sin t = sin (((n:ℝ)+1)*t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p]
  | one => norm_num [p, show 2*t = t+t by ring, sin_add]; ring
  | more n h j =>
    rw [p, eval_sub, eval_mul, eval_X, sub_mul, mul_assoc, h, j]
    push_cast
    rw [show (n+2+1:ℝ)*t = ((n:ℝ)+1+1)*t+t by ring,
      show ((n:ℝ)+1)*t = ((n:ℝ)+1+1)*t-t by ring, sin_add, sin_sub]
    ring
def angle (n j : ℕ) := ((j:ℝ)+1)*π/(n+1)
lemma inside (n j : ℕ) (hj : j < n) : angle n j ∈ Set.Ioo 0 π := by
  unfold angle
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hj) pi_pos

lemma mono (n : ℕ) : (p n).Monic ∧ (p n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p]
  | one => simp [p]
  | more n h j =>
    have H : (X*p (n+1)).natDegree = n+2 := by
      rw [monic_X.natDegree_mul j.1, natDegree_X, j.2]; omega
    have l : (p n).natDegree < (X*p (n+1)).natDegree := by rw [H,h.2]; omega
    rw [p]
    exact ⟨(monic_X.mul j.1).sub_of_left (degree_lt_degree l),
      (natDegree_sub_eq_left_of_natDegree_lt l).trans H⟩
/-- x.ana.orthogonal.semicircle.solution, the full root set. -/
theorem zeros (n : ℕ) : (p n).roots.toFinset =
    (Finset.range n).image (fun j => 2*cos (angle n j)) := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,b⟩ := inside n j (Finset.mem_range.mp hj)
    rw [Multiset.mem_toFinset, mem_roots (mono n).1.ne_zero, IsRoot.def]
    apply mul_right_cancel₀ (sin_pos_of_pos_of_lt_pi a b).ne'
    rw [trig, zero_mul, angle, mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
    simpa using sin_nat_mul_pi (j+1)
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (mono n).2)
    intro i hi j hj h
    have e := strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self (inside n i (Finset.mem_range.mp hi)))
      (Set.Ioo_subset_Icc_self (inside n j (Finset.mem_range.mp hj))) (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h)
    unfold angle at e
    have := mul_right_cancel₀ pi_pos.ne' (div_left_inj₀ (by positivity : (n:ℝ)+1 ≠ 0) |>.mp e)
    exact_mod_cast add_right_cancel this
lemma cosInt (a : ℝ) (ha : sin (a*π) = 0) :
    (∫ t in (0:ℝ)..π, cos (a*t)) = if a = 0 then π else 0 := by
  split_ifs with h
  · simp [h]
  rw [intervalIntegral.integral_comp_mul_left cos h, integral_cos]
  simp [ha]
lemma sineInt (m n : ℕ) :
    (∫ t in (0:ℝ)..π, sin ((m+1:ℝ)*t)*sin ((n+1:ℝ)*t)) =
      if m=n then π/2 else 0 := by
  let a := (m:ℝ)+1
  let b := (n:ℝ)+1
  have E (t : ℝ) : sin (a*t)*sin (b*t) =
      (cos ((a-b)*t)-cos ((a+b)*t))/2 := by
    rw [sub_mul a b, add_mul a b, cos_sub, cos_add (a*t) (b*t)]; ring
  have A : sin (a*π) = 0 := by simpa [a] using sin_nat_mul_pi (m+1)
  have B : sin (b*π) = 0 := by simpa [b] using sin_nat_mul_pi (n+1)
  change (∫ t in (0:ℝ)..π, sin (a*t)*sin (b*t)) = _
  simp_rw [E]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    cosInt _ (by rw [sub_mul, sin_sub, A, B]; ring),
    cosInt _ (by rw [add_mul, sin_add, A, B]; ring)]
  have hp : a+b ≠ 0 := by unfold a b; positivity
  simp [hp, sub_eq_zero, show a=b ↔ m=n by simp [a,b]]


  split <;> simp
def J (f : ℝ → ℝ) := (∫ x in (-2:ℝ)..2, f x * √(4-x^2))/(2*π)
/-- x.ana.orthogonal.semicircle.solution, orthonormality by cosine substitution. -/
theorem orth (m n : ℕ) :
    J (fun x => eval x (p m)*eval x (p n)) = if m=n then 1 else 0 := by
  let f := fun t => 2*cos t
  let g := fun x => eval x (p m)*eval x (p n)*√(4-x^2)
  have H := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π)
    (f := f) (f' := fun t => 2 * -sin t) (g := g)
    (fun t _ => (hasDerivAt_cos t).const_mul 2) (by fun_prop)
    (by unfold g; fun_prop)
  have E : (∫ t in (0:ℝ)..π, (g ∘ f) t * (2 * -sin t)) =
      ∫ t in (0:ℝ)..π, (-4:ℝ)*(sin ((m+1:ℝ)*t)*sin ((n+1:ℝ)*t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le pi_pos.le] at ht
    have S : √(4-(2*cos t)^2) = 2*sin t := by
      rw [show 4-(2*cos t)^2 = (2*sin t)^2 by nlinarith [sin_sq_add_cos_sq t],
        sqrt_sq (mul_nonneg (by norm_num) (sin_nonneg_of_mem_Icc ht))]
    dsimp only [Function.comp, g, f]
    rw [S, ← trig m, ← trig n]; ring
  rw [E, intervalIntegral.integral_const_mul, sineInt,
    show f 0 = 2 by simp [f], show f π = -2 by simp [f], intervalIntegral.integral_symm] at H
  change (∫ x in (-2:ℝ)..2, g x)/(2*π) = _
  rw [div_eq_iff (by positivity)]
  split_ifs at * <;> linarith


-- A path is read from its starting height. At zero its first step is forced.
def Walk : ℕ → ℕ → Type
  | 0, 0 => Unit
  | 0, _+1 => Empty
  | r+1, 0 => Walk r 1
  | r+1, j+1 => Sum (Walk r (j+2)) (Walk r j)
instance finiteWalk (r j : ℕ) : Finite (Walk r j) := by
  induction r generalizing j with
  | zero => cases j <;> rw [Walk] <;> infer_instance
  | succ r ih =>
    cases j with
    | zero => rw [Walk]; exact ih 1
    | succ j =>
      rw [Walk]
      have := ih (j+2)
      have := ih j
      infer_instance

lemma Jadd (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    J (fun x => f x + g x) = J f + J g := by
  unfold J
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), add_div]

lemma paths (r j : ℕ) : J (fun x => x^r * eval x (p j)) = Nat.card (Walk r j) := by
  induction r generalizing j with
  | zero =>
    have H := orth 0 j
    cases j <;> rw [Walk] <;> simpa [p] using H
  | succ r ih =>
    cases j with
    | zero =>
      rw [Walk, ← ih]
      simp [pow_succ, p]
    | succ j =>
      have E : (fun x : ℝ => x^(r+1)*eval x (p (j+1))) =
          fun x => x^r * eval x (p (j+2)) + x^r * eval x (p j) := by
        ext x
        rw [show p (j+2) = X*p (j+1)-p j by rw [p], eval_sub, eval_mul, eval_X, pow_succ]; ring
      rw [E, Jadd _ _ (by fun_prop) (by fun_prop), ih, ih, Walk, Nat.card_sum, Nat.cast_add]
/-- x.ana.orthogonal.semicircle.solution, even moments count nonnegative return paths. -/
theorem moment (k : ℕ) : J (fun x => x^(2*k)) = Nat.card (Walk (2*k) 0) := by
  simpa [p] using paths (2*k) 0
