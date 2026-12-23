import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped Classical RealInnerProductSpace
namespace Arche.Lessons.Concentration.RandomMatrix

/-! ### A net on the sphere -/

variable {m n : ℕ}

/-- Points of the unit sphere with distances greater than `δ` from each other. -/
def Apart (δ : ℝ) (N : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x ∈ N, ‖x‖ = 1) ∧ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → δ < ‖x - y‖

/-- Compare the volumes of the balls with radius `δ/2` with the ball that contains them. -/
lemma Apart.card_le {δ : ℝ} (hδ : 0 < δ) {N : Finset (EuclideanSpace ℝ (Fin n))}
    (h : Apart δ N) : (N.card : ℝ) ≤ (1 + 2 / δ) ^ n := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have dis : (N : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
      fun x => Metric.ball x (δ / 2) := by
    intro x hx y hy hxy
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]; linarith [h.2 x hx y hy hxy]
  have sub : (⋃ x ∈ N, Metric.ball x (δ / 2)) ⊆ Metric.ball 0 (1 + δ / 2) := by
    refine iUnion₂_subset fun x hx => Metric.ball_subset_ball' ?_
    rw [dist_zero_right, h.1 x hx]; linarith
  have vol := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset dis fun x _ => measurableSet_ball] at vol
  simp only [μ.addHaar_ball_of_pos _ (by linarith : 0 < δ / 2),
    μ.addHaar_ball_of_pos _ (by linarith : 0 < 1 + δ / 2), Finset.sum_const, finrank_euclideanSpace,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at vol
  have V0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ _ one_pos).ne'
  rw [ENNReal.mul_le_mul_iff_left V0 measure_ball_lt_top.ne] at vol
  have real : (N.card : ℝ) * (δ / 2) ^ n ≤ (1 + δ / 2) ^ n := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity)]
    simpa using vol
  rw [← le_div_iff₀ (by positivity), ← div_pow] at real
  refine real.trans (le_of_eq ?_)
  congr 1; field_simp; ring

/-- prob.concentration.random-matrix.proof, step 1: part (a). -/
theorem net {δ : ℝ} (hδ : 0 < δ) : ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
    (∀ x ∈ N, ‖x‖ = 1) ∧ (N.card : ℝ) ≤ (1 + 2 / δ) ^ n ∧
      ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ∃ x ∈ N, ‖u - x‖ ≤ δ := by
  let S : Set ℕ := {c | ∃ N : Finset (EuclideanSpace ℝ (Fin n)), Apart δ N ∧ N.card = c}
  have ne : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have bdd : BddAbove S := by
    refine ⟨⌊(1 + 2 / δ) ^ n⌋₊, ?_⟩
    rintro _ ⟨N, hN, rfl⟩
    exact Nat.le_floor (hN.card_le hδ)
  obtain ⟨N, hN, hc⟩ := Nat.sSup_mem ne bdd
  refine ⟨N, hN.1, hN.card_le hδ, fun u hu => ?_⟩
  by_contra! far
  have hu' : u ∉ N := fun h => by have := far u h; simp at this; linarith
  have big : Apart δ (insert u N) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · exact hN.1 x hx
    · rcases Finset.mem_insert.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hy with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · rw [hx]; exact far y hy
      · rw [hy, norm_sub_rev]; exact far x hx
      · exact hN.2 x hx y hy hxy
  have := le_csSup bdd ⟨_, big, rfl⟩
  rw [Finset.card_insert_of_notMem hu', ← hc] at this
  omega

/-! ### The norm on nets -/

/-- The linear map that belongs to a matrix. -/
def op (a : Fin m → Fin n → ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => ∑ j, a i j * x j
      map_add' := fun x y => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }

lemma op_apply (a : Fin m → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    op a x i = ∑ j, a i j * x j := rfl

/-- The norm of `A` is the greatest value of `|Ax|` on the unit sphere. -/
lemma attained (hn : 1 ≤ n) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsGreatest {r | ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = r} ‖A‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, max⟩ := (isCompact_sphere _ _).exists_isMaxOn ne A.continuous.norm.continuousOn
  have hu : ‖u‖ = 1 := by simpa using hu
  have le (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) : ‖A x‖ ≤ ‖A‖ := by
    simpa [hx] using A.le_opNorm x
  refine ⟨⟨u, hu, le_antisymm (le u hu) ?_⟩, ?_⟩
  · refine A.opNorm_le_of_unit_norm (norm_nonneg _) fun x hx => max (by simpa using hx)
  · rintro _ ⟨x, hx, rfl⟩; exact le x hx

/-- Step 2: nets for `δ = 1/4` decide the norm up to the factor `2`. -/
lemma on_nets (hn : 1 ≤ n) (hm : 1 ≤ m)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {N : Finset (EuclideanSpace ℝ (Fin n))} {N' : Finset (EuclideanSpace ℝ (Fin m))}
    (h1 : ∀ x ∈ N, ‖x‖ = 1)
    (hN : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ∃ x ∈ N, ‖u - x‖ ≤ 1 / 4)
    (hN' : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 → ∃ y ∈ N', ‖v - y‖ ≤ 1 / 4) :
    ∃ x ∈ N, ∃ y ∈ N', ‖A‖ ≤ 2 * ⟪A x, y⟫ := by
  obtain ⟨u, hu, hAu⟩ := (attained hn A).1
  obtain ⟨v, hv, hAv⟩ : ∃ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 ∧ ⟪A u, v⟫ = ‖A‖ := by
    rcases eq_or_ne (A u) 0 with h | h
    · refine ⟨EuclideanSpace.single ⟨0, hm⟩ 1, by simp, ?_⟩
      rw [← hAu, h]; simp
    · have h0 : ‖A u‖ ≠ 0 := norm_ne_zero_iff.mpr h
      refine ⟨‖A u‖⁻¹ • A u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0], ?_⟩
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← hAu]
      field_simp
  obtain ⟨x, hx, hux⟩ := hN u hu
  obtain ⟨y, hy, hvy⟩ := hN' v hv
  refine ⟨x, hx, y, hy, ?_⟩
  have split : ⟪A u, v⟫ - ⟪A x, y⟫ = ⟪A (u - x), v⟫ + ⟪A x, v - y⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have b1 : ⟪A (u - x), v⟫ ≤ ‖A‖ * (1 / 4) := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [hv, mul_one]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hux (norm_nonneg _))
  have b2 : ⟪A x, v - y⟫ ≤ ‖A‖ * (1 / 4) := by
    refine (real_inner_le_norm _ _).trans ?_
    have := A.le_opNorm x
    rw [h1 x hx, mul_one] at this
    exact mul_le_mul this hvy (norm_nonneg _) (norm_nonneg _)
  linarith

/-! ### All directions together -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a : Fin m → Fin n → Ω → ℝ}

/-- The inequality of Hoeffding for one pair of directions. -/
lemma pair (ha : ∀ i j, Measurable (a i j))
    (ind : iIndepFun (fun p : Fin m × Fin n => a p.1 p.2) P)
    (mean : ∀ i j, ∫ ω, a i j ω ∂P = 0) (bound : ∀ i j ω, |a i j ω| ≤ 1)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ⟪op (fun i j => a i j ω) x, y⟫} ≤ exp (-(t ^ 2 / 2)) := by
  let c : Fin m × Fin n → ℝ := fun p => x p.2 * y p.1
  have ind' : iIndepFun (fun p ω => c p * a p.1 p.2 ω) P :=
    ind.comp (fun p z => c p * z) fun p => measurable_const_mul _
  have sub (p : Fin m × Fin n) : HasSubgaussianMGF (fun ω => c p * a p.1 p.2 ω)
      ((‖|c p| - -|c p|‖₊ / 2) ^ 2) P := by
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((ha _ _).const_mul _).aemeasurable (Filter.Eventually.of_forall fun ω => ?_) ?_
    · refine abs_le.mp ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (bound _ _ _)
    · rw [integral_const_mul, mean, mul_zero]
  have sq (p : Fin m × Fin n) : (((‖|c p| - -|c p|‖₊ / 2) ^ 2 : NNReal) : ℝ) = c p ^ 2 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, norm_eq_abs, NNReal.coe_ofNat]
    rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_abs, abs_two, mul_div_cancel_left₀ _ two_ne_zero,
      sq_abs]
  have one : ∑ p, c p ^ 2 = 1 := by
    have hx' := EuclideanSpace.norm_sq_eq x
    have hy' := EuclideanSpace.norm_sq_eq y
    simp only [hx, hy, norm_eq_abs, sq_abs, one_pow] at hx' hy'
    simp only [c, mul_pow, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul, ← hx', one_mul, ← hy']
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind' (s := Finset.univ)
    (fun p _ => sub p) ht
  simp only [NNReal.coe_sum, sq, one, mul_one] at this
  have e (ω) : ⟪op (fun i j => a i j ω) x, y⟫ = ∑ p : Fin m × Fin n, c p * a p.1 p.2 ω := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, op_apply, Fintype.sum_prod_type,
      Finset.mul_sum, c]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  refine this.trans (le_of_eq ?_)
  congr 1; ring

/-- prob.concentration.random-matrix.proof, step 3: part (b). -/
theorem norm_bound (hm : 1 ≤ m) (hn : 1 ≤ n) (ha : ∀ i j, Measurable (a i j))
    (ind : iIndepFun (fun p : Fin m × Fin n => a p.1 p.2) P)
    (mean : ∀ i j, ∫ ω, a i j ω ∂P = 0) (bound : ∀ i j ω, |a i j ω| ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | 2 * √(2 * (m + n) * log 9 + 2 * s) < ‖op fun i j => a i j ω‖} ≤ exp (-s) := by
  obtain ⟨N, u1, c1, net1⟩ := net (n := n) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨N', u2, c2, net2⟩ := net (n := m) (by norm_num : (0 : ℝ) < 1 / 4)
  rw [show (1 : ℝ) + 2 / (1 / 4) = 9 by norm_num] at c1 c2
  have l9 : 0 < log 9 := log_pos (by norm_num)
  set t := √(2 * (m + n) * log 9 + 2 * s) with ht
  have t2 : t ^ 2 = 2 * (m + n) * log 9 + 2 * s := sq_sqrt (by positivity)
  have cover : {ω | 2 * t < ‖op fun i j => a i j ω‖} ⊆
      ⋃ p ∈ N ×ˢ N', {ω | t ≤ ⟪op (fun i j => a i j ω) p.1, p.2⟫} := by
    intro ω hω
    obtain ⟨x, hx, y, hy, h⟩ := on_nets hn hm (op fun i j => a i j ω) u1 net1 net2
    simp only [mem_iUnion, mem_ofPred_eq] at hω ⊢
    exact ⟨(x, y), Finset.mk_mem_product hx hy, by simp only; linarith⟩
  refine (measureReal_mono cover (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun p hp => pair ha ind mean bound
    (u1 _ (Finset.mem_product.mp hp).1) (u2 _ (Finset.mem_product.mp hp).2) (sqrt_nonneg _)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
  calc (N.card : ℝ) * N'.card * exp (-(t ^ 2 / 2))
      ≤ 9 ^ n * 9 ^ m * exp (-(t ^ 2 / 2)) := by gcongr
    _ = exp (-s) := by
      rw [← exp_log (by norm_num : (0 : ℝ) < 9), ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add, ← exp_add,
        t2]
      congr 1; ring

/-- The matrix with all entries `1` has the norm `√(mn)`. -/
theorem all_ones (hn : 1 ≤ n) : ‖op fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)‖ = √(m * n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have sq (x : EuclideanSpace ℝ (Fin n)) :
      ‖op (fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)) x‖ = √m * |∑ j, x j| := by
    rw [EuclideanSpace.norm_eq]
    simp only [op_apply, one_mul, norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [sqrt_mul (Nat.cast_nonneg _), sqrt_sq_eq_abs]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _) fun x => ?_) ?_
  · rw [sq, sqrt_mul (Nat.cast_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq ?_ (by positivity)) (sqrt_nonneg _)
    rw [mul_pow, sq_sqrt n0.le, EuclideanSpace.norm_sq_eq]
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun j => x j)
  · let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ => 1
    have nx : ‖x‖ = √n := by simp [x, EuclideanSpace.norm_eq]
    have := (op fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)).le_opNorm x
    rw [sq, nx] at this
    have r : 0 < √(n : ℝ) := sqrt_pos.mpr n0
    simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.abs_cast] at this
    rw [sqrt_mul (Nat.cast_nonneg _)]
    refine le_of_mul_le_mul_right ?_ r
    rwa [mul_assoc, mul_self_sqrt n0.le]

/-- prob.concentration.random-matrix.proof: both parts and the closing sentence. -/
theorem randomMatrix :
    (∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 → ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ N, ‖x‖ = 1) ∧ (N.card : ℝ) ≤ (1 + 2 / δ) ^ n ∧
        ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 → ∃ x ∈ N, ‖u - x‖ ≤ δ) ∧
    (∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (a : Fin m → Fin n → Ω → ℝ), (∀ i j, Measurable (a i j)) →
      iIndepFun (fun p : Fin m × Fin n => a p.1 p.2) P → (∀ i j, ∫ ω, a i j ω ∂P = 0) →
      (∀ i j ω, |a i j ω| ≤ 1) →
      (∀ s : ℝ, 0 ≤ s → P.real {ω | 2 * √(2 * (m + n) * log 9 + 2 * s) <
        ‖op fun i j => a i j ω‖} ≤ exp (-s)) ∧
      P.real {ω | 2 * √(2 * log 9 + 2) * √(m + n) < ‖op fun i j => a i j ω‖} ≤ exp (-(m + n))) ∧
    ∀ (m n : ℕ), 1 ≤ n → ‖op fun (_ : Fin m) (_ : Fin n) => (1 : ℝ)‖ = √(m * n) := by
  refine ⟨fun n δ h _ => net h, fun m n hm hn Ω _ P _ a ha ind mean bound =>
    ⟨fun s hs => norm_bound hm hn ha ind mean bound hs, ?_⟩, fun m n hn => all_ones hn⟩
  have := norm_bound hm hn ha ind mean bound (s := m + n) (by positivity)
  rwa [show 2 * ((m : ℝ) + n) * log 9 + 2 * (m + n) = (2 * log 9 + 2) * (m + n) by ring,
    sqrt_mul (by have := log_nonneg (by norm_num : (1 : ℝ) ≤ 9); positivity), ← mul_assoc] at this

end Arche.Lessons.Concentration.RandomMatrix
