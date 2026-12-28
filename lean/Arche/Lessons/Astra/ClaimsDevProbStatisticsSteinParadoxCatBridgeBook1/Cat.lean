import Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.Scalar

open MeasureTheory ProbabilityTheory Arche.Lessons.Statistics.SteinParadox
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.Cat

abbrev V := Fin 3 → ℝ
def θ : V := ![3,0,0]
abbrev μ := law θ 1
def u (n : ℕ) (x : V) := x 0 ^ n
def w (n : ℕ) (x : V) := u n x / nsq x
def M (n : ℕ) := ∫ x, w n x ∂μ
def L (n : ℕ) (i : Fin 3) (x : V) := (x i - θ i) * h x i * u n x
def R (n : ℕ) (i : Fin 3) (x : V) :=
  dh x i * u n x + if i = 0 then (n : ℝ) * w n x else 0

lemma um (n : ℕ) : Measurable (u n) :=
  (measurable_pi_apply (0 : Fin 3)).pow_const n

lemma up (n : ℕ) : MemLp (u n) 2 μ := by
  apply (memLp_two_iff_integrable_sq (um n).aestronglyMeasurable).mpr
  have hh := MeasurePreserving.integrable_comp_of_integrable
    (show MeasurePreserving (fun x : V => x 0) μ (normal 3 1) from
      measurePreserving_eval (fun i => normal (θ i) 1) 0) (Scalar.power (n*2))
  simpa only [u, Function.comp_def, pow_mul] using hh

lemma wi (n : ℕ) : Integrable (w n) μ := by
  cases n with
  | zero =>
    change Integrable (fun x : V => x 0 ^ 0 / nsq x) μ
    simpa using finite one_pos (by decide : 3 ≤ 3) θ
  | succ n =>
    have e : w (n+1) = fun x => h x 0 * u n x := by
      ext x
      simp only [w,u,h,pow_succ]
      ring
    rw [e]
    exact (h_memLp one_pos (by decide) θ 0).integrable_mul (up n)

lemma Li (n : ℕ) (i : Fin 3) : Integrable (L n i) μ := by
  have e : L n i = fun x => x i ^ 2 / nsq x * u n x - θ i * (h x i * u n x) := by
    ext x; unfold L h; ring
  have hi : Integrable (fun x : V => x i ^ 2 / nsq x * u n x) μ := by
    refine ((up n).integrable one_le_two).norm.mono'
      (((((measurable_pi_apply i).pow_const 2).div nsq_measurable).mul (um n)).aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (nsq_nonneg x))]
    exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (sq_le_nsq x i) (nsq_nonneg x))
  rw [e]
  exact hi.sub (((h_memLp one_pos (by decide) θ i).integrable_mul (up n)).const_mul _)

lemma Ri (n : ℕ) (i : Fin 3) : Integrable (R n i) μ := by
  have hi : Integrable (fun x : V => dh x i * u n x) μ := by
    refine ((wi n).norm.const_mul 3).mono' ((dh_measurable i).mul (um n)).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [norm_mul, w, norm_div, Real.norm_of_nonneg (nsq_nonneg x)]
    have b : ‖dh x i‖ ≤ 3 * (1 / nsq x) := three (sq_nonneg _) (sq_le_nsq x i)
    exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans (by apply le_of_eq; ring)
  have he : Integrable (fun x => if i = 0 then (n : ℝ) * w n x else 0) μ := by
    by_cases hz : i = 0
    · simpa [hz] using (wi n).const_mul (n : ℝ)
    · simp [hz]
  exact hi.add he


lemma ibp (n : ℕ) (i : Fin 3) : (∫ x, L n i x ∂μ) = ∫ x, R n i x ∂μ := by
  rw [fubini i (Li n i), fubini i (Ri n i)]
  have z := zero_null one_pos (by decide : 1 ≤ 2) (fun j => θ (i.succAbove j))
  rw [measure_eq_zero_iff_ae_notMem] at z
  apply integral_congr_ae
  filter_upwards [z] with y hy
  have hp := lt_of_le_of_ne (nsq_nonneg y) (fun e => hy (nsq_eq_zero.1 e.symm))
  by_cases h0 : i = 0
  · subst i
    have e : θ 0 = 3 := rfl
    simpa only [L,R,u,w,h,dh,nsq_insert,Fin.insertNth_apply_same,e,ite_true,mul_div_assoc] using Scalar.scalar n hp
  · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Ne.symm h0)
    have c (t : ℝ) : u n (i.insertNth t y) = y j ^ n := by
      unfold u
      rw [← hj, Fin.insertNth_apply_succAbove]
    simp only [L,R,h,dh,h0,ite_false,add_zero,c,nsq_insert,Fin.insertNth_apply_same,
      integral_mul_const]
    rw [oneVariable one_pos (θ i) hp, one_pow, one_mul]

lemma wn (n : ℕ) :
    (∫ x, u n x ∂μ) - 3 * M (n+1) = ((n:ℝ)+1) * M n := by
  have e : (∫ x, ∑ i, L n i x ∂μ) = ∫ x, ∑ i, R n i x ∂μ := by
    rw [integral_finsetSum _ (fun i _ => Li n i), integral_finsetSum _ (fun i _ => Ri n i)]
    simp_rw [ibp]
  have z := zero_null one_pos (by decide : 1 ≤ 3) θ
  rw [measure_eq_zero_iff_ae_notMem] at z
  have a : (fun x => ∑ i, L n i x) =ᵐ[μ] fun x => u n x - 3 * w (n+1) x := by
    filter_upwards [z] with x hx
    have ne : nsq x ≠ 0 := mt nsq_eq_zero.mp hx
    simp [Fin.sum_univ_three, L, θ, h, w, u, pow_succ]
    field_simp
    unfold nsq
    simp only [Fin.sum_univ_three]
    ring
  have b : (fun x => ∑ i, R n i x) = fun x => ((n:ℝ)+1) * w n x := by
    funext x
    simp only [R, Finset.sum_add_distrib, ← Finset.sum_mul, divergence, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, w]
    norm_num
    ring
  rw [integral_congr_ae a,b,integral_sub ((up n).integrable one_le_two) ((wi _).const_mul _),
    integral_const_mul, integral_const_mul] at e
  exact e


lemma moments :
    (∫ x, u 1 x ∂μ) = 3 ∧ (∫ x, u 2 x ∂μ) = 10 ∧ (∫ x, u 3 x ∂μ) = 36 := by
  have a (n : ℕ) : (∫ x, u n x ∂μ) = ∫ t, t^n ∂normal 3 1 :=
    integral_comp_eval (μ := fun i => normal (θ i) 1) (i := 0)
      (f := fun t => t^n) (by fun_prop)
  rw [a,a,a]
  simpa only [pow_one] using Scalar.moments

lemma plain0 : (∫ x : V, (x 0 - 3)^2 ∂μ) = 1 := by
  refine (integral_comp_eval (μ := fun i => normal (θ i) 1) (i := 0)
      (f := fun t => (t - 3)^2) (by fun_prop)).trans ?_
  have h := variance_id_gaussianReal (μ := (3 : ℝ)) (v := ((1 : ℝ)^2).toNNReal)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa [θ,normal] using h

/-- The nonnegative slack (1−X₁²/|X|²)(X₁−3)² controls the inverse moment. -/
lemma upper : M 4 - 6*M 3 + 9*M 2 ≤ 1 := by
  have ed : Integrable (fun x : V => (x 0 - 3)^2) μ := (dev_memLp θ 1 0).integrable_sq
  have e : ∀ x : V, w 4 x - 6 * w 3 x + 9 * w 2 x ≤ (x 0 - 3)^2 := by
    intro x
    calc
      _ = (x 0 - 3)^2 * (x 0^2 / nsq x) := by unfold w u; ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _)
        (div_le_one_of_le₀ (sq_le_nsq x 0) (nsq_nonneg x))
  have hi : Integrable (fun x => w 4 x - 6 * w 3 x) μ := (wi _).sub ((wi _).const_mul _)
  have he := integral_mono (hi.add ((wi 2).const_mul 9)) ed e
  rw [integral_add' hi ((wi 2).const_mul 9), integral_sub (wi 4) ((wi 3).const_mul 6),
    integral_const_mul, integral_const_mul, plain0] at he
  exact he

theorem cat :
    Integrable (fun x : V => (delta 1 x 0 - 3)^2) μ ∧
    1 < ∫ x : V, (delta 1 x 0 - 3)^2 ∂μ := by
  let A := ∫ x : V, h x 0 ^ 2 ∂μ
  have ih : Integrable (fun x : V => h x 0 ^ 2) μ :=
    (h_memLp one_pos (by decide) θ 0).integrable_sq
  have ed : Integrable (fun x : V => (x 0 - 3)^2) μ := (dev_memLp θ 1 0).integrable_sq
  have eq : M 2 - 3*M 1 = M 0 - 2*A := by
    have e := (mixed one_pos (by decide) θ 0).2
    have left : (fun x : V => (x 0 - θ 0) * h x 0) = fun x => w 2 x - 3 * w 1 x := by
      ext x; simp [w,u,h,θ]; ring
    have right : (fun x : V => dh x 0) = fun x => w 0 x - 2 * h x 0 ^ 2 := by
      ext x; simp [dh,w,u,h,div_pow]; ring
    rw [left,right,one_pow,one_mul,integral_sub (wi 2) ((wi 1).const_mul 3),
      integral_sub (wi 0) (ih.const_mul 2), integral_const_mul, integral_const_mul] at e
    exact e
  have cross := mixed one_pos (by decide) θ 0
  have ex : Integrable (fun x : V => (x 0 - 3) * h x 0) μ := cross.1
  have em : (∫ x : V, (x 0 - 3) * h x 0 ∂μ) = M 2 - 3*M 1 := by
    have e : (fun x : V => (x 0 - 3) * h x 0) = fun x => w 2 x - 3*w 1 x := by
      ext x; simp [h,w,u]; ring
    rw [e, integral_sub (wi 2) ((wi 1).const_mul 3), integral_const_mul]
    rfl
  have f : (fun x : V => (delta 1 x 0 - 3)^2) =
      fun x => ((x 0 - 3)^2 - 2 * ((x 0 - 3) * h x 0)) + h x 0 ^ 2 := by
    ext x
    have e := delta_sub (θ := θ) (σ := 1) x 0
    norm_num [θ] at e
    rw [e]; ring
  have ie : Integrable (fun x : V => (x 0 - 3)^2 - 2 * ((x 0 - 3) * h x 0)) μ :=
    ed.sub (ex.const_mul _)
  rw [f]
  refine ⟨ie.add ih, ?_⟩
  rw [integral_add ie ih, integral_sub ed (ex.const_mul 2), integral_const_mul, plain0, em]
  have z := wn 0
  have a := wn 1
  have b := wn 2
  have c := wn 3
  have e0 : (∫ x, u 0 x ∂μ) = 1 := by simp [u]
  rw [e0] at z
  rw [moments.1] at a
  rw [moments.2.1] at b
  rw [moments.2.2] at c
  norm_num at z a b c
  change 1 < 1 - 2 * (M 2 - 3 * M 1) + A
  linarith only [z,a,b,c,upper,eq]

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.Cat
