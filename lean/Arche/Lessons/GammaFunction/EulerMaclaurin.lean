import Mathlib
namespace Arche.Lessons.GammaFunction.EulerMaclaurin
open MeasureTheory Set intervalIntegral
open scoped Nat Interval
noncomputable section

-- F j records the continuous jth derivative, including its endpoint values.
structure Smooth (F : ℕ → ℝ → ℝ) (m : ℕ) (a b : ℝ) : Prop where
  cont : ∀ j ≤ m, ContinuousOn (F j) (Icc a b)
  diff : ∀ j < m, ∀ x ∈ Ioo a b, HasDerivAt (F j) (F (j+1) x) x

def coeff (j : ℕ) : ℝ := (-1:ℝ)^j / j !
def boundary (F : ℕ → ℝ → ℝ) (m : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range m, coeff (j+1) * bernoulli (j+1) * F j t

def rem (F : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) := bernoulliFun m (Int.fract x) * F m x
def piece (F : ℕ → ℝ → ℝ) (m : ℕ) (k x : ℝ) := bernoulliFun m (x-k) * F m x

variable {F : ℕ → ℝ → ℝ} {m : ℕ}

lemma replace (F : ℕ → ℝ → ℝ) (m : ℕ) (k : ℤ) :
    EqOn (piece F m k) (rem F m) (uIoo (k:ℝ) (k+1)) := by
  rw [uIoo_of_le (by linarith)]
  intro x hx
  simp only [piece, rem, Int.fract, Int.floor_eq_iff.mpr (show (k:ℝ) ≤ x ∧ x < k+1 from
    ⟨hx.1.le, hx.2⟩)]

lemma parts (k : ℝ) (h : Smooth F (m+1) k (k+1)) :
    (∫ x in k..k+1, piece F (m+1) k x) =
    bernoulliFun (m+1) 1 * F m (k+1) - bernoulliFun (m+1) 0 * F m k -
    ((m:ℝ)+1) * ∫ x in k..k+1, piece F m k x := by
  have le : k ≤ k+1 := by linarith
  have c (j : ℕ) : Continuous (fun x => bernoulliFun j (x-k)) := by fun_prop
  have d (x : ℝ) : HasDerivAt (fun y => bernoulliFun (m+1) (y-k))
      (((m:ℝ)+1)*bernoulliFun m (x-k)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_bernoulliFun (m+1) (x-k)).comp x ((hasDerivAt_id' x).sub_const k)
  have he := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := k) (b := k+1)
    (u := fun x => bernoulliFun (m+1) (x-k)) (v := F m)
    (u' := fun x => ((m:ℝ)+1)*bernoulliFun m (x-k)) (v' := F (m+1))
    (c _).continuousOn (by rw [uIcc_of_le le]; exact h.cont m (by omega))
    (fun x _ => d x) (by rw [min_eq_left le, max_eq_right le]; exact h.diff m (by omega))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (ContinuousOn.intervalIntegrable_of_Icc le (h.cont _ le_rfl))
  simp only [piece, add_sub_cancel_left, sub_self, mul_assoc, intervalIntegral.integral_const_mul] at he ⊢
  exact he

lemma cell (k : ℝ) (hm : 1 ≤ m) (h : Smooth F m k (k+1)) :
    F 0 (k+1) = (∫ x in k..k+1, F 0 x) + (boundary F m (k+1) - boundary F m k) -
      coeff m * ∫ x in k..k+1, piece F m k x := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [parts k h]
    simp [boundary, coeff, bernoulliFun_one, bernoulli_one, piece, bernoulliFun_zero]
    ring
  | succ m hm ih =>
    have prev : Smooth F m k (k+1) :=
      ⟨fun j hj => h.cont j (by omega), fun j hj => h.diff j (by omega)⟩
    have hc : coeff (m+1) * ((m:ℝ)+1) = -coeff m := by
      simp only [coeff, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
    have bd (t : ℝ) : boundary F (m+1) t =
        boundary F m t + coeff (m+1) * bernoulli (m+1) * F m t := Finset.sum_range_succ _ _
    rw [bd, bd, parts k h, bernoulliFun_endpoints_eq_of_ne_one (by omega : m+1 ≠ 1),
      bernoulliFun_eval_zero]
    linear_combination ih prev - (∫ x in k..k+1, piece F m k x) * hc

set_option maxHeartbeats 600000 in
/-- ana.gamma.euler-maclaurin.proof. Write the integer endpoints as a and a+N. -/
theorem summation (a : ℤ) (N : ℕ) (hm : 1 ≤ m) (h : Smooth F m a (a+N)) :
    ∑ i ∈ Finset.range N, F 0 ((a:ℝ)+i+1) =
    (∫ x in (a:ℝ)..a+N, F 0 x) + (boundary F m (a+N) - boundary F m a) -
    coeff m * ∫ x in (a:ℝ)..a+N, rem F m x := by
  let t (i : ℕ) : ℝ := a+i
  have ht (i : ℕ) : t (i+1) = t i+1 := by simp [t, add_assoc]
  have sub (i : ℕ) (hi : i < N) : Smooth F m (t i) (t i+1) := by
    have l : (a:ℝ) ≤ t i := by simp [t]
    have r : t i+1 ≤ t N := by
      rw [← ht]; exact add_le_add_right (by exact_mod_cast hi : ((i+1:ℕ):ℝ) ≤ N) _
    exact ⟨fun j hj => (h.cont j hj).mono (Icc_subset_Icc l r),
      fun j hj x hx => h.diff j hj x (Ioo_subset_Ioo l r hx)⟩
  have eq (i : ℕ) : EqOn (piece F m (t i)) (rem F m) (uIoo (t i) (t i+1)) := by
    simpa [t] using replace F m (a+i)
  have fInt (i : ℕ) (hi : i < N) : IntervalIntegrable (F 0) volume (t i) (t (i+1)) := by
    rw [ht]
    exact ContinuousOn.intervalIntegrable_of_Icc (by linarith) ((sub i hi).cont 0 (by omega))
  have rInt (i : ℕ) (hi : i < N) : IntervalIntegrable (rem F m) volume (t i) (t (i+1)) := by
    rw [ht]
    apply IntervalIntegrable.congr_uIoo _ (eq i)
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
    unfold piece
    exact (show Continuous (fun x => bernoulliFun m (x-t i)) by fun_prop).continuousOn.mul
      ((sub i hi).cont m le_rfl)
  have each (i : ℕ) (hi : i ∈ Finset.range N) : F 0 ((a:ℝ)+i+1) =
      (∫ x in t i..t (i+1), F 0 x) + (boundary F m (t (i+1)) - boundary F m (t i)) -
      coeff m * ∫ x in t i..t (i+1), rem F m x := by
    rw [ht, ← integral_congr_uIoo (eq i)]
    exact cell (t i) hm (sub i (Finset.mem_range.mp hi))
  rw [Finset.sum_congr rfl each, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_integral_adjacent_intervals fInt, sum_integral_adjacent_intervals rInt,
    Finset.sum_range_sub (fun i => boundary F m (t i))]
  simp [t]

end
end Arche.Lessons.GammaFunction.EulerMaclaurin
