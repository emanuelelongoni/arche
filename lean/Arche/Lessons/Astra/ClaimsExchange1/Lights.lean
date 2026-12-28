import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsExchange1.Lights

private def f (m n : ℕ) : ℝ := ((n:ℝ)+1-m)⁻¹

private lemma headSum (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ range (2*m), f m i = (m:ℝ)⁻¹ := by
  let d := 2*m-1
  have hd : d+1 = 2*m := by unfold d; omega
  have h : ∑ i ∈ range d, f m i = 0 := by
    have e : ∑ i ∈ range d, f m i = ∑ i ∈ range d, -f m i := by
      rw [← sum_range_reflect (f m) d]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have eq : ((d-1-i:ℕ):ℝ) + i + 2 = 2*(m:ℝ) := by
        exact_mod_cast (show d-1-i+i+2 = 2*m by omega)
      unfold f
      rw [← inv_neg]
      congr 1
      linarith
    rw [sum_neg_distrib] at e
    linarith
  rw [← hd, sum_range_succ, h, zero_add, f]
  have e : (d:ℝ)+1 = 2*(m:ℝ) := by exact_mod_cast hd
  congr 1
  linarith

private lemma shifted (m : ℕ) (hm : 0 < m) :
    HasSum (fun i => f m i - f m (2*m+i)) (m:ℝ)⁻¹ := by
  let g := fun i => f m i - f m (2*m+i)
  have finiteSum (n : ℕ) : ∑ i ∈ range n, g i =
      (m:ℝ)⁻¹ - ∑ i ∈ range (2*m), f m (n+i) := by
    simp only [g, sum_sub_distrib]
    have e := sum_range_add (f m) n (2*m)
    rw [add_comm n, sum_range_add, headSum m hm] at e
    linarith
  have h : Tendsto (fun n => ∑ i ∈ range n, g i) atTop (𝓝 (m:ℝ)⁻¹) := by
    have lim : Tendsto (fun n => ∑ i ∈ range (2*m), f m (n+i)) atTop (𝓝 0) := by
      convert tendsto_finsetSum (range (2*m)) (f := fun i n => f m (n+i))
        (a := fun _ => (0:ℝ)) ?_ using 2
      · simp
      intro i _
      simp only [f, Nat.cast_add, add_assoc, sub_eq_add_neg]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [finiteSum, sub_zero] using lim.const_sub (m:ℝ)⁻¹
  change HasSum g _
  rw [← hasSum_nat_add_iff' m, hasSum_iff_tendsto_nat_of_nonneg]
  · have l := (h.comp (show Tendsto (fun n : ℕ => m+n) atTop atTop from tendsto_atTop_mono (fun n => Nat.le_add_left n m) tendsto_id)).sub_const
      (∑ i ∈ range m, g i)
    simp only [Function.comp_def, sum_range_add, add_sub_cancel_left] at l
    simpa only [add_comm m] using l
  · intro i
    simp only [g, f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sub_nonneg]
    exact inv_anti₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
      (by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- Index zero denotes the first row or column. Division at a zero
denominator gives the required zero diagonal. -/
def entry (i j : ℕ) : ℝ := 1 / (((i:ℝ)+1)^2 - ((j:ℝ)+1)^2)

private lemma row (i : ℕ) :
    HasSum (entry i) (-3/4 * (1/((i:ℝ)+1)^2)) := by
  have h := ((shifted (i+1) (by omega)).add
    (hasSum_ite_eq i (1/(2*((i:ℝ)+1))))).mul_left (-1/(2*((i:ℝ)+1)))
  have hp : 0 < (i:ℝ)+1 := by positivity
  convert h using 1
  · funext j
    simp only [entry, f, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    by_cases e : j = i
    · subst j
      simp only [ite_true, sub_self, inv_zero, div_zero]
      rw [show (2:ℝ)*(i+1)+i+1-(i+1) = 2*(i+1) by ring]
      simp [one_div]
    · simp only [e, ite_false, add_zero]
      have a : (j:ℝ)+1 ≠ (i:ℝ)+1 := by exact_mod_cast (show j+1 ≠ i+1 by omega)
      rw [sq_sub_sq, show (2:ℝ)*(i+1)+j+1-(i+1) = (i+1)+(j+1) by ring,
        show (j:ℝ)+1-(i+1) = -((i+1)-(j+1)) by ring, inv_neg]
      have b := sub_ne_zero.mpr a.symm
      field_simp
      ring
  · push_cast
    field_simp
    ring

theorem certificate :
    (∀ i, HasSum (entry i) (-3/4 * (1/((i:ℝ)+1)^2))) ∧
    (∀ j, HasSum (fun i => entry i j) (3/4 * (1/((j:ℝ)+1)^2))) ∧
    HasSum (fun i => ∑' j, entry i j) (-(π^2)/8) ∧
    HasSum (fun j => ∑' i, entry i j) (π^2/8) := by
  have col (j : ℕ) : HasSum (fun i => entry i j) (3/4 * (1/((j:ℝ)+1)^2)) := by
    have h := (row j).neg
    rw [neg_div, neg_mul, neg_neg] at h
    apply h.congr_fun
    intro i
    unfold entry
    rw [← div_neg, neg_sub]
  have z : HasSum (fun i : ℕ => 1/((i:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  refine ⟨row, col, ?_, ?_⟩
  · simp_rw [fun i => (row i).tsum_eq]
    convert z.mul_left (-3/4) using 1
    ring
  · simp_rw [fun j => (col j).tsum_eq]
    convert z.mul_left (3/4) using 1
    ring

end Arche.Lessons.Astra.ClaimsExchange1.Lights
