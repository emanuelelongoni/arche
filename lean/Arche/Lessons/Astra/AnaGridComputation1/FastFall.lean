import Arche.Lessons.Astra.AnaGridComputation1.Aliasing

noncomputable section
open Complex Set Filter Topology
open scoped Real
namespace Arche.Lessons.Astra.AnaGridComputation1.FastFall
open Aliasing

def strip (a : ℝ) := {z : ℂ | |z.im| < a}

variable {a M : ℝ} {f : ℂ → ℂ}

lemma move (hf : DifferentiableOn ℂ f (strip a))
    (hm : ∀ z ∈ strip a, ‖f z‖ ≤ M) (hp : ∀ z ∈ strip a, f (z + 2 * π) = f z)
    (j : ℤ) (y : ℝ) (hy : |y| < a) :
    ‖∫ x : ℝ in 0..2*π, Complex.exp (-I * j * x) * f x‖ ≤ M * Real.exp (j * y) * |2*π-0| := by
  let g (z : ℂ) := Complex.exp (-I * j * z) * f z
  have hside : ∀ t ∈ uIcc 0 y, |t| < a := by
    intro t ht
    rw [mem_uIcc] at ht
    rw [abs_lt] at hy ⊢
    rcases ht with h | h <;> constructor <;> linarith
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    (⟨0,0⟩ : ℂ) ⟨2*π,y⟩ (by
      have dg : Differentiable ℂ (fun z : ℂ => Complex.exp (-I * j * z)) := by fun_prop
      apply (dg.differentiableOn.mul hf).mono
      intro z hz
      rw [mem_reProdIm] at hz
      exact hside _ hz.2)
  have hs : (∫ t : ℝ in 0..y, g (↑(2*π : ℝ) + t*I)) =
      ∫ t : ℝ in 0..y, g (↑(0:ℝ) + t*I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hft := hp (↑t*I) (by simpa [strip] using hside t ht)
    simp only [g, ofReal_mul, ofReal_ofNat, ofReal_zero, zero_add]
    rw [add_comm, hft, show -I * j * (t*I + 2*π) =
      -I * j * (t*I) + ↑(-j) * (2*π*I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  dsimp only at hrect
  rw [hs, add_sub_cancel_right, sub_eq_zero] at hrect
  simp only [ofReal_zero, zero_mul, add_zero] at hrect
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2*π) (f := fun x => g (x + y*I)) (C := M * Real.exp (j*y)) (by
      intro x _
      dsimp [g]
      rw [norm_mul, Complex.norm_exp, mul_comm]
      refine (mul_le_mul_of_nonneg_right (hm (x + y*I) (by simpa [strip] using hy)) (Real.exp_pos _).le).trans ?_
      simp [Complex.mul_re, Complex.mul_im])
  change ‖∫ x : ℝ in 0..2*π, g x‖ ≤ _
  rw [hrect]
  exact hnorm

lemma shift (hf : DifferentiableOn ℂ f (strip a))
    (hm : ∀ z ∈ strip a, ‖f z‖ ≤ M) (hp : ∀ z ∈ strip a, f (z + 2 * π) = f z)
    (j : ℤ) (y : ℝ) (hy : |y| < a) :
    ‖coeff (fun x : ℝ => f x) j‖ ≤ M * Real.exp (j * y) := by
  let g (z : ℂ) := Complex.exp (-I * j * z) * f z
  have hnorm := move hf hm hp j y hy
  unfold coeff
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  have hw : ∀ x : ℝ, AddCircle.fourier (-j) (x : AddCircle (2*π)) • f x = g x := by
    intro x
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    unfold g
    push_cast
    congr 2
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  simp_rw [hw]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
    inv_mul_le_iff₀ (by positivity), mul_comm (2 * π) (M * _)]
  simpa [abs_of_pos Real.pi_pos, g] using hnorm

lemma decay (ha : 0 < a) (hf : DifferentiableOn ℂ f (strip a))
    (hm : ∀ z ∈ strip a, ‖f z‖ ≤ M) (hp : ∀ z ∈ strip a, f (z + 2 * π) = f z)
    (j : ℤ) :
    ‖coeff (fun x : ℝ => f x) j‖ ≤ M * Real.exp (-a * |(j : ℝ)|) := by
  have ht : Tendsto (fun b : ℝ => M * Real.exp (-b * |(j : ℝ)|)) (𝓝[<] a)
      (𝓝 (M * Real.exp (-a * |(j : ℝ)|))) :=
    (show Continuous (fun b : ℝ => M * Real.exp (-b * |(j : ℝ)|)) by fun_prop).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with b hb hb0
  change b < a at hb
  change 0 < b at hb0
  rcases le_total 0 (j : ℝ) with hj | hj
  · rw [abs_of_nonneg hj, mul_comm (-b)]
    exact shift hf hm hp j (-b) (by rwa [abs_neg, abs_of_pos hb0])
  · rw [abs_of_nonpos hj, neg_mul_neg, mul_comm b]
    exact shift hf hm hp j b (by rwa [abs_of_pos hb0])

lemma tail {c : ℤ → ℂ} (ha : 0 < a)
    (hc : ∀ j, ‖c j‖ ≤ M * Real.exp (-a * |(j : ℝ)|)) (n : ℕ) :
    Summable (fun j => ‖c j‖) ∧
    2 * (∑' j : ℤ, if (n : ℤ) < |j| then ‖c j‖ else 0) ≤
      4 * M / (Real.exp a - 1) * Real.exp (-a * n) := by
  let q := Real.exp (-a)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 ≤ q := (Real.exp_pos _).le
  let g (j : ℤ) := M * Real.exp (-a * |(j : ℝ)|)
  have gnat (i : ℕ) : g i = M * q ^ i := by
    simp [g, q, ← Real.exp_natCast_mul, mul_comm (-a)]
  have gneg (i : ℕ) : g (-i) = g i := by simp [g]
  have sg : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    simp_rw [gneg, gnat]
    exact ⟨(summable_geometric_of_lt_one hpos hq).mul_left M,
      (summable_geometric_of_lt_one hpos hq).mul_left M⟩
  have sc := Summable.of_nonneg_of_le (fun j => norm_nonneg (c j)) hc sg
  refine ⟨sc, ?_⟩
  let G (j : ℤ) := if (n : ℤ) < |j| then g j else 0
  have sG : Summable G := by
    exact (sg.indicator {j | (n : ℤ) < |j|}).congr (fun j => by simp [Set.indicator, G])
  have hu : (∑' j : ℤ, if (n : ℤ) < |j| then ‖c j‖ else 0) ≤ ∑' j, G j := by
    refine Summable.tsum_le_tsum (fun j => ?_) ((sc.indicator {j | (n : ℤ) < |j|}).congr (fun j => by simp [Set.indicator])) sG
    unfold G
    split
    · exact hc j
    · exact le_rfl
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  obtain ⟨sp, sm⟩ := summable_int_iff_summable_nat_and_neg.mp sG
  have Gneg (i : ℕ) : G (-i) = G i := by simp [G, gneg]
  have Gzero : G 0 = 0 := by simp [G]
  rw [sp.tsum_of_nat_of_neg sm, Gzero]
  simp_rw [Gneg]
  have first : ∑ i ∈ Finset.range (n+1), G i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    simp [G, show ¬ n < i by omega]
  rw [← sp.sum_add_tsum_nat_add (n+1), first]
  have later (i : ℕ) : G (↑(i+(n+1)) : ℤ) = (M * q^(n+1)) * q^i := by
    unfold G
    rw [ite_eq_left (by rw [abs_of_nonneg (by positivity)]; omega), gnat, pow_add]
    ring
  simp_rw [later]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hpos hq, pow_succ,
    mul_comm (-a), Real.exp_natCast_mul]
  have hea := Real.one_lt_exp_iff.mpr ha
  dsimp [q]
  rw [Real.exp_neg]
  have hn : Real.exp a - 1 ≠ 0 := by linarith
  have he : 1 - (Real.exp a)⁻¹ ≠ 0 := by rw [← Real.exp_neg]; exact sub_ne_zero.mpr hq.ne'
  field_simp
  ring

theorem certificate (ha : 0 < a) (hf : DifferentiableOn ℂ f (strip a))
    (hm : ∀ z ∈ strip a, ‖f z‖ ≤ M) (hp : ∀ z ∈ strip a, f (z + 2 * π) = f z) :
    (∀ j, ‖coeff (fun x : ℝ => f x) j‖ ≤ M * Real.exp (-a * |(j : ℝ)|)) ∧
    ∀ (n : ℕ) (x : ℝ), ‖f x - F n (fun t : ℝ => f t) x‖ ≤
      4 * M / (Real.exp a - 1) * Real.exp (-a * n) := by
  have hc := decay ha hf hm hp
  refine ⟨hc, fun n x => ?_⟩
  have hcont : Continuous (fun x : ℝ => f x) :=
    hf.continuousOn.comp_continuous continuous_ofReal (fun x => by simpa [strip] using ha)
  have hper : Function.Periodic (fun x : ℝ => f x) (2*π) := by
    intro x
    simpa using hp x (by simpa [strip] using ha)
  obtain ⟨hs, hu⟩ := tail ha hc n
  exact (Aliasing.error n _ hcont hper hs x).trans hu

end Arche.Lessons.Astra.AnaGridComputation1.FastFall

