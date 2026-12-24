import Mathlib
open Set Filter intervalIntegral
open scoped Topology
namespace Arche.Lessons.RiemannIntegral.Averages
/-- ana.integral.mean-value.proof -/
theorem weighted {a b : ℝ} (h : a ≤ b) {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (hg : ∀ t ∈ Icc a b, 0 ≤ g t) :
    ∃ t ∈ Icc a b, (∫ x in a..b, f x * g x) = f t * ∫ x in a..b, g x := by
  obtain ⟨l,hl,L⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h) cf
  obtain ⟨r,hr,R⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) cf
  let w := ∫ x in a..b, g x
  let z := ∫ x in a..b, f x * g x
  have hw : 0 ≤ w := integral_nonneg h hg
  have ig : IntervalIntegrable g MeasureTheory.volume a b := cg.intervalIntegrable_of_Icc h
  have iz : IntervalIntegrable (fun x => f x * g x) MeasureTheory.volume a b := (cf.mul cg).intervalIntegrable_of_Icc h
  have lo : f l * w ≤ z := by
    unfold w z
    rw [← integral_const_mul]
    exact integral_mono_on h (ig.const_mul _) iz fun x hx =>
      mul_le_mul_of_nonneg_right (L hx) (hg x hx)
  have hi : z ≤ f r * w := by
    unfold w z
    rw [← integral_const_mul]
    exact integral_mono_on h iz (ig.const_mul _) fun x hx =>
      mul_le_mul_of_nonneg_right (R hx) (hg x hx)
  rcases hw.eq_or_lt with e|e
  · have all (t : ℝ) : z = f t * w := by rw [← e] at lo hi ⊢; linarith
    exact ⟨l,hl,all l⟩
  obtain ⟨t,ht,et⟩ := isPreconnected_Icc.intermediate_value hl hr cf
    (show z / w ∈ Icc (f l) (f r) from ⟨(le_div_iff₀ e).mpr lo,(div_le_iff₀ e).mpr hi⟩)
  exact ⟨t,ht, (div_eq_iff e.ne').mp et.symm⟩

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a x : ℝ}

def weight (x : ℝ) (k : ℕ) (t : ℝ) := (x-t)^k / k.factorial

lemma primitive (k : ℕ) (t : ℝ) :
    HasDerivAt (fun y => -weight x (k+1) y) (weight x k t) t := by
  have d := ((((hasDerivAt_id' t).const_sub x).pow (k+1)).div_const
    ((k+1).factorial : ℝ)).neg
  convert d using 1
  · rfl
  simp only [weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel]
  field_simp

-- Integration by parts with a real scalar and a vector, hence componentwise over ℂ.
lemma advance (k : ℕ) {u v : ℝ → E} (cu : ContinuousOn u (uIcc a x))
    (cv : ContinuousOn v (uIcc a x))
    (du : ∀ t ∈ Ioo (min a x) (max a x), HasDerivAt u (v t) t) :
    (∫ t in a..x, weight x k t • u t) =
      weight x (k+1) a • u a + ∫ t in a..x, weight x (k+1) t • v t := by
  have cw (j : ℕ) : ContinuousOn (weight x j) (uIcc a x) := by unfold weight; fun_prop
  have i : IntervalIntegrable (fun t => weight x (k+1) t • v t) MeasureTheory.volume a x :=
    ((cw _).smul cv).intervalIntegrable
  have j : IntervalIntegrable (fun t => weight x k t • u t) MeasureTheory.volume a x :=
    ((cw _).smul cu).intervalIntegrable
  have h := integral_eq_sub_of_hasDeriv_right (((cw (k+1)).neg).smul cu)
    (fun t ht => ((primitive (x := x) k t).smul (du t ht)).hasDerivWithinAt)
    (show IntervalIntegrable (fun t => -weight x (k+1) t • v t + weight x k t • u t)
      MeasureTheory.volume a x by simp only [neg_smul]; exact i.neg.add j)
  simp only [Pi.neg_apply, neg_smul] at h
  rw [integral_add (f := fun t => -(weight x (k+1) t • v t))
    (g := fun t => weight x k t • u t) i.neg j, integral_neg] at h
  have zero : weight x (k+1) x = 0 := by simp [weight]
  change _ = -(weight x (k+1) x • u x) - -(weight x (k+1) a • u a) at h
  rw [zero,zero_smul,neg_zero,zero_sub,neg_neg] at h
  rw [← h]; abel

/-- ana.integral.taylor.proof. D k is the kth derivative, with D 0 the function. -/
theorem expansion (D : ℕ → ℝ → E) (n : ℕ)
    (c : ∀ k ≤ n+1, ContinuousOn (D k) (uIcc a x))
    (d : ∀ k ≤ n, ∀ t ∈ Ioo (min a x) (max a x), HasDerivAt (D k) (D (k+1) t) t) :
    D 0 x = (∑ k ∈ Finset.range (n+1), weight x k a • D k a) +
      ∫ t in a..x, weight x n t • D (n+1) t := by
  induction n with
  | zero =>
    have h := integral_eq_sub_of_hasDeriv_right (c 0 (by decide))
      (fun t ht => (d 0 le_rfl t ht).hasDerivWithinAt) (c 1 le_rfl).intervalIntegrable
    simp [weight,h]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc,
      ← advance k (c _ (by omega)) (c _ le_rfl) (d _ le_rfl)]
    exact ih (fun i hi => c i (by omega)) (fun i hi => d i (by omega))

/-- ana.integral.taylor.proof. Apply the real induction to each coordinate. -/
theorem taylor {K : Type*} [RCLike K] (D : ℕ → ℝ → K) (n : ℕ)
    (c : ∀ k ≤ n+1, ContinuousOn (D k) (uIcc a x))
    (d : ∀ k ≤ n, ∀ t ∈ Ioo (min a x) (max a x), HasDerivAt (D k) (D (k+1) t) t) :
    D 0 x = (∑ k ∈ Finset.range (n+1), weight x k a • D k a) +
      ∫ t in a..x, weight x n t • D (n+1) t := by
  have i : IntervalIntegrable (fun t => weight x n t • D (n+1) t)
      MeasureTheory.volume a x :=
    ((show ContinuousOn (weight x n) (uIcc a x) by unfold weight; fun_prop).smul
      (c _ le_rfl)).intervalIntegrable
  have coord (L : K →L[ℝ] ℝ) :
      L (D 0 x) = L ((∑ k ∈ Finset.range (n+1), weight x k a • D k a) +
        ∫ t in a..x, weight x n t • D (n+1) t) := by
    rw [map_add,map_sum,← L.intervalIntegral_comp_comm i]
    simp only [map_smul]
    exact expansion (a := a) (x := x) (fun k => L ∘ D k) n
      (fun k hk => L.continuous.comp_continuousOn (c k hk))
      (fun k hk t ht => L.hasFDerivAt.comp_hasDerivAt t (d k hk t ht))
  exact RCLike.ext (coord RCLike.reCLM) (coord RCLike.imCLM)
end
end Arche.Lessons.RiemannIntegral.Averages
