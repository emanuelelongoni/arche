import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

noncomputable section
namespace Arche.Lessons.LieGroups.Products
open NormedSpace Filter Asymptotics
open scoped Topology

section Algebra
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

omit [NormedAlgebra ℝ R] in
/-- The telescoping sum of step 1. -/
lemma telescope (X Y : R) (m : ℕ) :
    X ^ m - Y ^ m = ∑ j ∈ Finset.range m, X ^ j * (X - Y) * Y ^ (m - 1 - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ∑ j ∈ Finset.range m, X ^ j * (X - Y) * Y ^ (m + 1 - 1 - j) =
        (∑ j ∈ Finset.range m, X ^ j * (X - Y) * Y ^ (m - 1 - j)) * Y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [mul_assoc _ (Y ^ _) Y, ← pow_succ]
      congr 2
      omega
    rw [Finset.sum_range_succ, e, ← ih]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [pow_succ, pow_succ]
    noncomm_ring

omit [NormedAlgebra ℝ R] in
/-- Step 1. The number `c` is not negative, which the prose uses in the last estimate. -/
theorem powers [NormOneClass R] {X Y : R} {c : ℝ} (hc : 0 ≤ c) (m : ℕ)
    (hX : ‖X‖ ≤ Real.exp (c / m)) (hY : ‖Y‖ ≤ Real.exp (c / m)) :
    ‖X ^ m - Y ^ m‖ ≤ m * Real.exp c * ‖X - Y‖ := by
  rw [telescope]
  have term (j : ℕ) (hj : j ∈ Finset.range m) :
      ‖X ^ j * (X - Y) * Y ^ (m - 1 - j)‖ ≤ Real.exp c * ‖X - Y‖ := by
    have hj := Finset.mem_range.mp hj
    have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le j).trans_lt hj
    calc ‖X ^ j * (X - Y) * Y ^ (m - 1 - j)‖
        ≤ ‖X ^ j‖ * ‖X - Y‖ * ‖Y ^ (m - 1 - j)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (c / m) ^ j * ‖X - Y‖ * Real.exp (c / m) ^ (m - 1 - j) := by
          gcongr
          · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)
          · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hY _)
      _ = Real.exp (c / m) ^ (m - 1) * ‖X - Y‖ := by
          rw [mul_right_comm, ← pow_add]; congr 2; omega
      _ ≤ Real.exp c * ‖X - Y‖ := by
          gcongr
          rw [← Real.exp_natCast_mul]
          apply Real.exp_le_exp.mpr
          have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
          calc ((m - 1 : ℕ) : ℝ) * (c / m) ≤ m * (c / m) := by gcongr
            _ = c := by field_simp
  calc _ ≤ ∑ j ∈ Finset.range m, Real.exp c * ‖X - Y‖ := norm_sum_le_of_le _ term
    _ = _ := by simp [mul_assoc]

/-- The norm of an exponential, from the series. -/
lemma norm_exp_le [NormOneClass R] (x : R) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  rw [exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, exp_eq_tsum ℝ]
  refine tsum_of_norm_bounded (expSeries_summable' (𝕂 := ℝ) ‖x‖).hasSum fun n => ?_
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact norm_pow_le _ _

variable [CompleteSpace R]

lemma exp_add' {x y : R} (h : Commute x y) : exp (x + y) = exp x * exp y := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ R
  exact exp_add_of_commute h

lemma exp_pow' (n : ℕ) (x : R) : exp (n • x) = exp x ^ n := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ R
  exact exp_nsmul n x

/-- The power series: `e^{sA} = 1 + sA + O(s²)`. -/
lemma second (A : R) :
    (fun s : ℝ => exp (s • A) - 1 - s • A) =O[𝓝 0] fun s => s ^ 2 := by
  have h := (exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := R)).isBigO_sub_partialSum_pow 2
  have t : Tendsto (fun s : ℝ => s • A) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => s • A := by fun_prop
    simpa using this.tendsto 0
  have h := h.comp_tendsto t
  have e : (fun s : ℝ => ‖s • A‖ ^ 2) =O[𝓝 0] fun s => s ^ 2 := by
    simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact IsBigO.of_bound (‖A‖ ^ 2) (Eventually.of_forall fun s => by
      rw [norm_mul, mul_comm, norm_pow ‖A‖, norm_norm])
  refine (h.trans e).congr_left fun s => ?_
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq, sub_sub]

lemma first (A : R) : (fun s : ℝ => exp (s • A) - 1) =O[𝓝 0] fun s => s := by
  have a : (fun s : ℝ => s ^ 2) =O[𝓝 0] fun s => s := by
    simpa using (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)).isBigO
  have b : (fun s : ℝ => s • A) =O[𝓝 0] fun s => s :=
    IsBigO.of_bound ‖A‖ (Eventually.of_forall fun s => by rw [norm_smul, mul_comm])
  simpa using ((second A).trans a).add b

lemma bounded (A : R) : (fun s : ℝ => exp (s • A)) =O[𝓝 0] fun _ => (1 : ℝ) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ R
  have c : Continuous fun s : ℝ => exp (s • A) := exp_continuous.comp (by fun_prop)
  exact (c.tendsto 0).isBigO_one ℝ

/-- Two factors in step 2: `e^{sA} e^{sB} = 1 + s(A+B) + O(s²)`. -/
lemma sumStep (A B : R) :
    (fun s : ℝ => exp (s • A) * exp (s • B) - exp (s • (A + B))) =O[𝓝 0] fun s => s ^ 2 := by
  have p := (first A).mul (first B)
  have q := ((p.congr_right fun s => (sq s).symm).add
    ((second A).add (second B))).sub (second (A + B))
  refine q.congr_left fun s => ?_
  rw [smul_add]
  noncomm_ring

/-- Step 3: `e^{sA}e^{sB} - e^{sB}e^{sA} = s²[A,B] + O(s³)`. -/
lemma difference (A B : R) :
    (fun s : ℝ => exp (s • A) * exp (s • B) - exp (s • B) * exp (s • A)
      - s ^ 2 • (A * B - B * A)) =O[𝓝 0] fun s => s ^ 3 := by
  have lin (C : R) : (fun s : ℝ => s • C) =O[𝓝 0] fun s => s :=
    IsBigO.of_bound ‖C‖ (Eventually.of_forall fun s => by rw [norm_smul, mul_comm])
  have p (C D : R) : (fun s : ℝ => (exp (s • C) - 1) * (exp (s • D) - 1) - s ^ 2 • (C * D))
      =O[𝓝 0] fun s => s ^ 3 := by
    have a := ((second C).mul (first D)).congr_right fun s => (pow_succ s 2).symm
    have b := ((lin C).mul (second D)).congr_right fun s => (pow_succ' s 2).symm
    refine (a.add b).congr_left fun s => ?_
    rw [sq, ← smul_mul_smul_comm]
    noncomm_ring
  refine ((p A B).sub (p B A)).congr_left fun s => ?_
  rw [smul_sub]
  noncomm_ring

/-- Step 3: the small rectangle is `1 + s²[A,B] + O(s³)`, after multiplication by the inverse. -/
lemma rectangle (A B : R) :
    (fun s : ℝ => exp (s • A) * exp (s • B) * exp (s • -A) * exp (s • -B)
      - 1 - s ^ 2 • (A * B - B * A)) =O[𝓝 0] fun s => s ^ 3 := by
  have inv (C : R) (s : ℝ) : exp (s • C) * exp (s • -C) = 1 := by
    rw [← exp_add' (by rw [smul_neg]; exact (Commute.refl _).neg_right)]
    simp
  have w : (fun s : ℝ => exp (s • -A) * exp (s • -B) - 1) =O[𝓝 0] fun s => s := by
    have h := ((first (-A)).mul (bounded (-B))).congr_right fun s => mul_one s
    refine (h.add (first (-B))).congr_left fun s => ?_
    noncomm_ring
  have a := ((difference A B).mul ((bounded (-A)).mul (bounded (-B)))).congr_right
    fun s => by rw [mul_one, mul_one]
  have sq2 : (fun s : ℝ => s ^ 2 • (A * B - B * A)) =O[𝓝 0] fun s => s ^ 2 :=
    IsBigO.of_bound ‖A * B - B * A‖ (Eventually.of_forall fun s => by rw [norm_smul, mul_comm])
  have b := (sq2.mul w).congr_right fun s => (pow_succ s 2).symm
  refine (a.add b).congr_left fun s => ?_
  have one : exp (s • B) * exp (s • A) * (exp (s • -A) * exp (s • -B)) = 1 := by
    rw [mul_assoc, ← mul_assoc (exp (s • A)), inv, one_mul, inv]
  calc _ = exp (s • A) * exp (s • B) * exp (s • -A) * exp (s • -B)
      - exp (s • B) * exp (s • A) * (exp (s • -A) * exp (s • -B))
      - s ^ 2 • (A * B - B * A) := by noncomm_ring
    _ = _ := by rw [one]

lemma step_tendsto : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat

/-- Step 2, part (a), in a real Banach algebra. -/
theorem sum [NormOneClass R] (A B : R) :
    Tendsto (fun k : ℕ => (exp ((k : ℝ)⁻¹ • A) * exp ((k : ℝ)⁻¹ • B)) ^ k) atTop
      (𝓝 (exp (A + B))) := by
  obtain ⟨K, hK⟩ := ((sumStep A B).comp_tendsto step_tendsto).bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun k : ℕ => Real.exp (‖A‖ + ‖B‖) * K * (k : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using step_tendsto.const_mul (Real.exp (‖A‖ + ‖B‖) * K)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [hK, eventually_gt_atTop 0] with k hk pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast pos
  have Yk : exp ((k : ℝ)⁻¹ • (A + B)) ^ k = exp (A + B) := by
    rw [← exp_pow', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]
  have nrm (C : R) : ‖(k : ℝ)⁻¹ • C‖ = ‖C‖ / k := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have nX : ‖exp ((k : ℝ)⁻¹ • A) * exp ((k : ℝ)⁻¹ • B)‖ ≤ Real.exp ((‖A‖ + ‖B‖) / k) := by
    refine (norm_mul_le _ _).trans ?_
    rw [add_div, Real.exp_add, ← nrm A, ← nrm B]
    gcongr <;> exact norm_exp_le _
  have nY : ‖exp ((k : ℝ)⁻¹ • (A + B))‖ ≤ Real.exp ((‖A‖ + ‖B‖) / k) := by
    refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [nrm]
    gcongr
    exact norm_add_le _ _
  have main := powers (by positivity) k nX nY
  rw [Yk] at main
  simp only [Function.comp_apply, norm_pow, norm_inv, Real.norm_natCast] at hk
  calc _ ≤ k * Real.exp (‖A‖ + ‖B‖) * (K * ((k : ℝ)⁻¹) ^ 2) := main.trans (by gcongr)
    _ = _ := by field_simp

/-- Step 3, part (b), in a real Banach algebra. -/
theorem commutator [NormOneClass R] (A B : R) :
    Tendsto (fun k : ℕ => (exp ((k : ℝ)⁻¹ • A) * exp ((k : ℝ)⁻¹ • B) * exp ((k : ℝ)⁻¹ • -A) *
      exp ((k : ℝ)⁻¹ • -B)) ^ (k ^ 2)) atTop (𝓝 (exp (A * B - B * A))) := by
  set C := A * B - B * A with hC
  have sqlim : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).tendsto 0
  have small : (fun s : ℝ => s ^ 3) =O[𝓝 0] fun s => s ^ 2 :=
    (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 3)).isBigO
  have Y4 : (fun s : ℝ => exp (s ^ 2 • C) - 1 - s ^ 2 • C) =O[𝓝 0] fun s => s ^ 3 := by
    refine ((second C).comp_tendsto sqlim).trans ?_
    have : (fun s : ℝ => s ^ 4) =O[𝓝 0] fun s => s ^ 3 :=
      (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 3 < 4)).isBigO
    refine this.congr_left fun s => ?_
    simp only [Function.comp_apply]; ring
  have dist := ((rectangle A B).sub Y4)
  have one : (fun s : ℝ => exp (s • A) * exp (s • B) * exp (s • -A) * exp (s • -B) - 1)
      =O[𝓝 0] fun s => s ^ 2 := by
    have sq2 : (fun s : ℝ => s ^ 2 • C) =O[𝓝 0] fun s => s ^ 2 :=
      IsBigO.of_bound ‖C‖ (Eventually.of_forall fun s => by rw [norm_smul, mul_comm])
    simpa [← hC] using ((rectangle A B).trans small).add sq2
  obtain ⟨K, hK⟩ := (dist.comp_tendsto step_tendsto).bound
  obtain ⟨c, c0, hc⟩ := (one.comp_tendsto step_tendsto).exists_nonneg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun k : ℕ => Real.exp (c + ‖C‖) * K * (k : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using step_tendsto.const_mul (Real.exp (c + ‖C‖) * K)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [hK, hc.bound, eventually_gt_atTop 0] with k hk hk1 pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast pos
  have cast : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; rfl
  simp only [Function.comp_apply, norm_pow, norm_inv, Real.norm_natCast] at hk hk1
  have Yk : exp (((k : ℝ)⁻¹) ^ 2 • C) ^ (k ^ 2) = exp C := by
    rw [← exp_pow', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, cast, ← mul_pow,
      mul_inv_cancel₀ hk0.ne', one_pow, one_smul]
  have nX : ‖exp ((k : ℝ)⁻¹ • A) * exp ((k : ℝ)⁻¹ • B) * exp ((k : ℝ)⁻¹ • -A) *
      exp ((k : ℝ)⁻¹ • -B)‖ ≤ Real.exp ((c + ‖C‖) / (k ^ 2 : ℕ)) := by
    set X := exp ((k : ℝ)⁻¹ • A) * exp ((k : ℝ)⁻¹ • B) * exp ((k : ℝ)⁻¹ • -A) *
      exp ((k : ℝ)⁻¹ • -B)
    have e : ‖X‖ ≤ 1 + ‖X - 1‖ := by
      calc ‖X‖ = ‖1 + (X - 1)‖ := by congr 1; abel
        _ ≤ ‖(1 : R)‖ + ‖X - 1‖ := norm_add_le _ _
        _ = _ := by rw [norm_one]
    have g : c * ((k : ℝ)⁻¹) ^ 2 ≤ (c + ‖C‖) / (k ^ 2 : ℕ) := by
      rw [cast, inv_pow, ← div_eq_mul_inv]
      gcongr
      linarith [norm_nonneg C]
    linarith [Real.add_one_le_exp ((c + ‖C‖) / (k ^ 2 : ℕ))]
  have nY : ‖exp (((k : ℝ)⁻¹) ^ 2 • C)‖ ≤ Real.exp ((c + ‖C‖) / (k ^ 2 : ℕ)) := by
    refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), cast, inv_pow, mul_comm,
      ← div_eq_mul_inv]
    gcongr
    linarith
  have main := powers (add_nonneg c0 (norm_nonneg C)) (k ^ 2) nX nY
  rw [Yk, cast] at main
  have hk' : ‖exp ((k : ℝ)⁻¹ • A) * exp ((k : ℝ)⁻¹ • B) * exp ((k : ℝ)⁻¹ • -A) *
      exp ((k : ℝ)⁻¹ • -B) - exp (((k : ℝ)⁻¹) ^ 2 • C)‖ ≤ K * ((k : ℝ)⁻¹) ^ 3 := by
    refine le_of_eq_of_le (congrArg norm ?_) hk
    abel
  calc _ ≤ (k : ℝ) ^ 2 * Real.exp (c + ‖C‖) * (K * ((k : ℝ)⁻¹) ^ 3) := main.trans (by gcongr)
    _ = _ := by field_simp

end Algebra

open scoped Matrix.Norms.Operator in
/-- grp.lie.products.proof. Both product formulas for complex matrices of every size. -/
theorem products {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun k : ℕ => (exp ((k : ℂ)⁻¹ • A) * exp ((k : ℂ)⁻¹ • B)) ^ k) atTop
      (𝓝 (exp (A + B))) ∧
    Tendsto (fun k : ℕ => (exp ((k : ℂ)⁻¹ • A) * exp ((k : ℂ)⁻¹ • B) * exp (-((k : ℂ)⁻¹ • A)) *
      exp (-((k : ℂ)⁻¹ • B))) ^ (k ^ 2)) atTop (𝓝 (exp (A * B - B * A))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor <;> exact tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have e (k : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) : (k : ℂ)⁻¹ • C = (k : ℝ)⁻¹ • C := by
    ext i j; simp
  constructor
  · simp only [e]; exact sum A B
  · simp only [e, ← smul_neg]; exact commutator A B

end Arche.Lessons.LieGroups.Products
