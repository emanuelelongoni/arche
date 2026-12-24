import Arche.Lessons.GeoBlowUps.Shared
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! The preparation theorem for holomorphic functions of two variables, which the resolution uses. -/

open Filter Topology Metric
namespace Arche.Lessons.GeoBlowUps.Preparation
noncomputable section

/-- Division by `y ^ m` with a remainder of degree less than `m`, with a bound on the circle. -/
lemma divide {r R : ℝ} (r0 : 0 < r) (rR : r < R) (m : ℕ) {h : ℂ → ℂ} {M : ℝ}
    (d : DifferentiableOn ℂ h (ball 0 R)) (b : ∀ z ∈ sphere (0 : ℂ) r, ‖h z‖ ≤ M) :
    ∃ (c : ℕ → ℂ) (k : ℂ → ℂ), DifferentiableOn ℂ k (ball 0 R) ∧
      (∀ z ∈ sphere (0 : ℂ) r, ‖k z‖ ≤ M * (2 / r) ^ m) ∧
      ∀ z, h z = ∑ j ∈ Finset.range m, c j * z ^ j + z ^ m * k z := by
  induction m with
  | zero => exact ⟨0, h, d, by simpa using b, by simp⟩
  | succ m ih =>
    obtain ⟨c, k, dk, bk, e⟩ := ih
    have sub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball rR
    have k0 : ‖k 0‖ ≤ M * (2 / r) ^ m :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        ((dk.mono sub).diffContOnCl_ball subset_rfl) (fun z hz => bk z (by
          rwa [frontier_ball _ r0.ne'] at hz)) (subset_closure (mem_ball_self r0))
    refine ⟨fun j => if j = m then k 0 else c j, dslope k 0,
      (Complex.differentiableOn_dslope (ball_mem_nhds _ (r0.trans rR))).mpr dk, fun z hz => ?_, fun z => ?_⟩
    · have z0 : z ≠ 0 := by rintro rfl; simp at hz; exact r0.ne hz
      rw [dslope_of_ne _ z0, slope_def_field, norm_div, sub_zero, mem_sphere_zero_iff_norm.mp hz,
        div_le_iff₀ r0]
      calc ‖k z - k 0‖ ≤ ‖k z‖ + ‖k 0‖ := norm_sub_le _ _
        _ ≤ M * (2 / r) ^ m + M * (2 / r) ^ m := add_le_add (bk z hz) k0
        _ = M * (2 / r) ^ (m + 1) * r := by rw [pow_succ]; field_simp; ring
    · have s := sub_smul_dslope k 0 z
      simp only [sub_zero, smul_eq_mul] at s
      have t : ∑ j ∈ Finset.range m, (if j = m then k 0 else c j) * z ^ j =
          ∑ j ∈ Finset.range m, c j * z ^ j := Finset.sum_congr rfl fun j hj => by
        simp [(Finset.mem_range.mp hj).ne]
      rw [Finset.sum_range_succ, t, e z, pow_succ, mul_assoc, s]
      simp only [ite_true]; ring

lemma cint {r : ℝ} (r0 : 0 < r) {f : ℂ → ℂ} (h : ContinuousOn f (sphere 0 r)) :
    CircleIntegrable f 0 r := h.circleIntegrable r0.le

/-- If the first `m` moments of `W / Φ` on the circle vanish, and `Φ` is close to `y ^ m e` there, then
`W / Φ` is orthogonal to all holomorphic functions. -/
lemma moments {r R B : ℝ} (r0 : 0 < r) (rR : r < R) {m : ℕ} {Φ W e : ℂ → ℂ}
    (dΦ : DifferentiableOn ℂ Φ (ball 0 R)) (dW : DifferentiableOn ℂ W (ball 0 R))
    (de : DifferentiableOn ℂ e (ball 0 R)) (e0 : ∀ z ∈ ball (0 : ℂ) R, e z ≠ 0)
    (Φ0 : ∀ z ∈ sphere (0 : ℂ) r, Φ z ≠ 0) (eB : ∀ z ∈ sphere (0 : ℂ) r, ‖(e z)⁻¹‖ ≤ B)
    (near : ∀ z ∈ sphere (0 : ℂ) r, ‖z ^ m * e z - Φ z‖ * ((2 / r) ^ m * B) ≤ 1 / 2)
    (mom : ∀ k < m, ∮ z in C(0, r), z ^ k * (W z / Φ z) = 0) {h : ℂ → ℂ}
    (dh : DifferentiableOn ℂ h (ball 0 R)) : ∮ z in C(0, r), h z * (W z / Φ z) = 0 := by
  have sub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball rR
  have sub' : sphere (0 : ℂ) r ⊆ ball 0 R := sphere_subset_closedBall.trans sub
  have cg : ContinuousOn (fun z => W z / Φ z) (sphere 0 r) :=
    (dW.continuousOn.mono sub').div (dΦ.continuousOn.mono sub') Φ0
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn cg
  have claim (n : ℕ) : ∀ (h : ℂ → ℂ) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ h (ball 0 R) →
      (∀ z ∈ sphere (0 : ℂ) r, ‖h z‖ ≤ M) →
      ‖∮ z in C(0, r), h z * (W z / Φ z)‖ ≤ 2 * Real.pi * r * (M * (1 / 2) ^ n * K) := by
    induction n with
    | zero =>
      intro h M M0 _ b
      refine circleIntegral.norm_integral_le_of_norm_le_const r0.le fun z hz => ?_
      rw [norm_mul, pow_zero, mul_one]
      exact mul_le_mul (b z hz) (hK z hz) (norm_nonneg _) M0
    | succ n ih =>
      intro h M M0 d b
      obtain ⟨c, k, dk, bk, eh⟩ := divide r0 rR m d b
      let h1 : ℂ → ℂ := fun z => (z ^ m * e z - Φ z) * (k z * (e z)⁻¹)
      have dq : DifferentiableOn ℂ (fun z => k z * (e z)⁻¹) (ball 0 R) := dk.mul (de.inv e0)
      have d1 : DifferentiableOn ℂ h1 (ball 0 R) := by
        have : DifferentiableOn ℂ (fun z : ℂ => z ^ m) (ball 0 R) := by fun_prop
        exact ((this.mul de).sub dΦ).mul dq
      have b1 : ∀ z ∈ sphere (0 : ℂ) r, ‖h1 z‖ ≤ M * (1 / 2) := fun z hz => by
        simp only [h1, norm_mul]
        calc ‖z ^ m * e z - Φ z‖ * (‖k z‖ * ‖(e z)⁻¹‖)
            ≤ ‖z ^ m * e z - Φ z‖ * (M * (2 / r) ^ m * B) := by
              gcongr
              · exact bk z hz
              · exact eB z hz
          _ = M * (‖z ^ m * e z - Φ z‖ * ((2 / r) ^ m * B)) := by ring
          _ ≤ M * (1 / 2) := by gcongr; exact near z hz
      have split : ∀ z ∈ sphere (0 : ℂ) r, h z * (W z / Φ z) =
          (∑ j ∈ Finset.range m, c j * (z ^ j * (W z / Φ z)) + W z * (k z * (e z)⁻¹)) +
            h1 z * (W z / Φ z) := fun z hz => by
        have := e0 z (sub' hz)
        have := Φ0 z hz
        simp_rw [← mul_assoc]
        rw [eh z, ← Finset.sum_mul]
        simp only [h1]; field_simp; ring
      have i1 : CircleIntegrable (fun z => ∑ j ∈ Finset.range m, c j * (z ^ j * (W z / Φ z))) 0 r :=
        cint r0 (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
          ((continuousOn_id.pow j).mul cg))
      have i2 : CircleIntegrable (fun z => W z * (k z * (e z)⁻¹)) 0 r :=
        cint r0 ((dW.mul dq).continuousOn.mono sub')
      have i3 : CircleIntegrable (fun z => h1 z * (W z / Φ z)) 0 r :=
        cint r0 ((d1.continuousOn.mono sub').mul cg)
      have z1 : ∮ z in C(0, r), ∑ j ∈ Finset.range m, c j * (z ^ j * (W z / Φ z)) = 0 := by
        rw [circleIntegral.integral_fun_sum (f := fun j z => c j * (z ^ j * (W z / Φ z)))
          fun j _ => cint r0 (continuousOn_const.mul ((continuousOn_id.pow j).mul cg))]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [circleIntegral.integral_const_mul, mom j (Finset.mem_range.mp hj), mul_zero]
      have z2 : ∮ z in C(0, r), W z * (k z * (e z)⁻¹) = 0 :=
        (((dW.mul dq).mono sub).diffContOnCl_ball subset_rfl).circleIntegral_eq_zero r0.le
      rw [circleIntegral.integral_congr r0.le split, circleIntegral.integral_add (i1.fun_add i2) i3,
        circleIntegral.integral_add i1 i2, z1, z2, add_zero, zero_add]
      refine (ih h1 _ (by positivity) d1 b1).trans (le_of_eq ?_)
      rw [pow_succ]; ring
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn (dh.continuousOn.mono sub')
  have lim : Tendsto (fun n : ℕ => 2 * Real.pi * r * (|M| * (1 / 2 : ℝ) ^ n * K)) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa using ((this.const_mul |M|).mul_const K).const_mul (2 * Real.pi * r)
  exact norm_le_zero_iff.mp (ge_of_tendsto' lim fun n =>
    claim n h |M| (abs_nonneg _) dh fun z hz => (hM z hz).trans (le_abs_self _))

/-- Then `W / Φ` extends to the disc by Cauchy's integral. -/
lemma quotient {r R : ℝ} (r0 : 0 < r) (rR : r < R) {Φ W : ℂ → ℂ}
    (dΦ : DifferentiableOn ℂ Φ (ball 0 R)) (dW : DifferentiableOn ℂ W (ball 0 R))
    (Φ0 : ∀ z ∈ sphere (0 : ℂ) r, Φ z ≠ 0)
    (o : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 R) → ∮ z in C(0, r), h z * (W z / Φ z) = 0)
    {y : ℂ} (hy : y ∈ ball (0 : ℂ) r) :
    Φ y * ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), (z - y)⁻¹ • (W z / Φ z)) = W y := by
  have sub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball rR
  have sub' : sphere (0 : ℂ) r ⊆ ball 0 R := sphere_subset_closedBall.trans sub
  have ne : ∀ z ∈ sphere (0 : ℂ) r, z - y ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h; subst h
    rw [mem_ball_zero_iff] at hy; rw [mem_sphere_zero_iff_norm] at hz; exact hy.ne hz
  have cg : ContinuousOn (fun z => W z / Φ z) (sphere 0 r) :=
    (dW.continuousOn.mono sub').div (dΦ.continuousOn.mono sub') Φ0
  have ci : ContinuousOn (fun z => (z - y)⁻¹) (sphere 0 r) := by
    refine ContinuousOn.inv₀ (by fun_prop) ne
  have C := ((dW.mono sub).diffContOnCl_ball subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hy
  have dd : DifferentiableOn ℂ (dslope Φ y) (ball 0 R) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (ball_subset_ball rR.le hy))).mpr dΦ
  have key := o _ dd
  have e : ∮ z in C(0, r), Φ y * ((z - y)⁻¹ • (W z / Φ z)) = ∮ z in C(0, r), (z - y)⁻¹ • W z := by
    have t : ∀ z ∈ sphere (0 : ℂ) r, dslope Φ y z * (W z / Φ z) =
        (z - y)⁻¹ • W z - Φ y * ((z - y)⁻¹ • (W z / Φ z)) := fun z hz => by
      have := ne z hz
      have := Φ0 z hz
      rw [dslope_of_ne _ (sub_ne_zero.mp (ne z hz)), slope_def_field]
      simp only [smul_eq_mul]; field_simp
    have i1 : CircleIntegrable (fun z => (z - y)⁻¹ • W z) 0 r :=
      cint r0 (ci.smul (dW.continuousOn.mono sub'))
    have i2 : CircleIntegrable (fun z => Φ y * ((z - y)⁻¹ • (W z / Φ z))) 0 r :=
      cint r0 (continuousOn_const.mul (ci.smul cg))
    rw [circleIntegral.integral_congr r0.le t, circleIntegral.integral_sub i1 i2, sub_eq_zero] at key
    exact key.symm
  rw [← C, ← e, circleIntegral.integral_const_mul]
  simp only [smul_eq_mul]; ring

/-- A determinant of holomorphic functions is holomorphic. -/
lemma det_analytic {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} (h : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0) :
    AnalyticAt ℂ (fun x => (M x).det) 0 := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

/-- The preparation theorem: if `F (0, y)` has a zero of order `m` at `y = 0`, then `F` is a unit times
a polynomial `y ^ m + ∑ c j (x) y ^ j` with holomorphic `c j`, `c j 0 = 0`. -/
theorem preparation {F : ℂ × ℂ → ℂ} (an : AnalyticAt ℂ F 0) {m : ℕ}
    (ho : analyticOrderAt (fun y => F (0, y)) 0 = m) :
    ∃ (c : Fin m → ℂ → ℂ) (U : ℂ × ℂ → ℂ), (∀ j, AnalyticAt ℂ (c j) 0 ∧ c j 0 = 0) ∧
      AnalyticAt ℂ U 0 ∧ U 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, F z = U z * (z.2 ^ m + ∑ j, c j z.1 * z.2 ^ (j : ℕ)) := by
  have an1 : AnalyticAt ℂ (fun y => F (0, y)) 0 :=
    an.comp_of_eq (f := fun y : ℂ => ((0 : ℂ), y)) (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨e, ae, e0, he⟩ := an1.analyticOrderAt_eq_natCast.mp ho
  simp only [sub_zero, smul_eq_mul] at he
  -- the radii
  have en : 0 < ‖e 0‖ := norm_pos_iff.mpr e0
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.eventually_nhds_iff.mp an.eventually_analyticAt
  obtain ⟨R', R'0, hR'⟩ := Metric.eventually_nhds_iff.mp (he.and (ae.eventually_analyticAt.and
    (ae.continuousAt.norm.eventually_const_lt (half_lt_self en))))
  obtain ⟨R, R0, Rρ, RR⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ ρ ∧ R ≤ R' :=
    ⟨min ρ R', lt_min ρ0 R'0, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨r, r0, rR⟩ := exists_between R0
  have loc {y : ℂ} (hy : y ∈ ball (0 : ℂ) R) := hR' (y := y) ((mem_ball.mp hy).trans_le RR)
  have aF {x y : ℂ} (hx : ‖x‖ < ρ) (hy : y ∈ ball (0 : ℂ) R) : AnalyticAt ℂ F (x, y) := by
    apply hρ
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hx, (mem_ball_zero_iff.mp hy).trans_le Rρ⟩
  have e0' : ∀ z ∈ ball (0 : ℂ) R, e z ≠ 0 := fun z hz h => by
    have := (loc hz).2.2; rw [h, norm_zero] at this; linarith
  have de : DifferentiableOn ℂ e (ball 0 R) := fun z hz =>
    (loc hz).2.1.differentiableAt.differentiableWithinAt
  have sub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball rR
  have sub' : sphere (0 : ℂ) r ⊆ ball 0 R := sphere_subset_closedBall.trans sub
  have sne {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) : z ≠ 0 := by
    rintro rfl; simp at hz; exact r0.ne hz
  have F0 : ∀ z ∈ sphere (0 : ℂ) r, F (0, z) ≠ 0 := fun z hz => by
    rw [(loc (sub' hz)).1]; exact mul_ne_zero (pow_ne_zero _ (sne hz)) (e0' z (sub' hz))
  set B := 2 / ‖e 0‖ with hB
  have eB : ∀ z ∈ sphere (0 : ℂ) r, ‖(e z)⁻¹‖ ≤ B := fun z hz => by
    rw [norm_inv, hB, ← inv_div]
    exact inv_anti₀ (by positivity) (loc (sub' hz)).2.2.le
  -- the linear system for the coefficients
  let I (k : ℕ) (x : ℂ) : ℂ := ∮ z in C(0, r), z ^ k / F (x, z)
  have aI (k : ℕ) : AnalyticAt ℂ (I k) 0 := by
    refine TauCeti.analyticAt_circleIntegral (f := fun p : ℂ × ℂ => p.2 ^ k / F (p.1, p.2)) fun z hz => ?_
    rw [abs_of_pos r0] at hz
    exact (analyticAt_snd.fun_pow k).fun_div (aF (by simpa using ρ0) (sub' hz)) (F0 z hz)
  have I0 (k : ℕ) (hk : m ≤ k) : I k 0 = 0 := by
    have : I k 0 = ∮ z in C(0, r), z ^ (k - m) * (e z)⁻¹ := by
      refine circleIntegral.integral_congr r0.le fun z hz => ?_
      have := sne hz
      have := e0' z (sub' hz)
      simp only [(loc (sub' hz)).1]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left, pow_add]; field_simp
    rw [this]
    have d : DifferentiableOn ℂ (fun z => z ^ (k - m) * (e z)⁻¹) (ball 0 R) :=
      DifferentiableOn.mul (by fun_prop) (de.inv e0')
    exact ((d.mono sub).diffContOnCl_ball subset_rfl).circleIntegral_eq_zero r0.le
  have I1 (k : ℕ) (hk : k + 1 = m) : I k 0 ≠ 0 := by
    have : I k 0 = ∮ z in C(0, r), (z - 0)⁻¹ • (e z)⁻¹ := by
      refine circleIntegral.integral_congr r0.le fun z hz => ?_
      have := sne hz
      have := e0' z (sub' hz)
      simp only [(loc (sub' hz)).1, sub_zero, smul_eq_mul, ← hk, pow_succ]; field_simp
    have d : DifferentiableOn ℂ (fun z => (e z)⁻¹) (ball 0 R) := de.inv e0'
    rw [this, ((d.mono sub).diffContOnCl_ball subset_rfl).circleIntegral_sub_inv_smul
      (mem_ball_self r0)]
    simp [e0]
  let M (x : ℂ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun k j => I (k + j) x
  let b (x : ℂ) : Fin m → ℂ := fun k => -I (k + m) x
  have aM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) 0 := fun i j => aI _
  have D0 : (M 0).det ≠ 0 := by
    intro h
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply v0
    funext i
    induction i using Fin.strong_induction_on with
    | _ i ih =>
      have hi := i.isLt
      have := congrFun hv ⟨m - 1 - i, by omega⟩
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)] at this
      · exact (mul_eq_zero.mp this).resolve_left (I1 _ (by omega))
      · rcases lt_or_gt_of_ne hj with h | h
        · rw [ih j h]; simp
        · have : (i : ℕ) < j := h
          rw [I0 _ (by omega), zero_mul]
  let c (j : Fin m) (x : ℂ) : ℂ := (M x).cramer (b x) j / (M x).det
  have ac (j : Fin m) : AnalyticAt ℂ (c j) 0 := by
    refine AnalyticAt.fun_div ?_ (det_analytic aM) D0
    simp only [Matrix.cramer_apply]
    refine det_analytic fun i k => ?_
    by_cases h : k = j
    · subst h; simpa using (aI _).fun_neg
    · simpa [Matrix.updateCol_apply, h] using aM i k
  have c0 (j : Fin m) : c j 0 = 0 := by
    have : b 0 = 0 := by funext k; simp [b, I0]
    simp [c, this]
  -- the unit
  let W (x z : ℂ) : ℂ := z ^ m + ∑ j, c j x * z ^ (j : ℕ)
  let q (p : ℂ × ℂ) : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r),
    (z - p.2)⁻¹ • (W p.1 z / F (p.1, z))
  have aq : AnalyticAt ℂ q 0 := by
    refine analyticAt_const.fun_smul (TauCeti.analyticAt_circleIntegral
      (f := fun p : (ℂ × ℂ) × ℂ => (p.2 - p.1.2)⁻¹ • (W p.1.1 p.2 / F (p.1.1, p.2))) fun z hz => ?_)
    rw [abs_of_pos r0] at hz
    have s1 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.1.1) (0, z) := analyticAt_fst.comp analyticAt_fst
    have s2 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.1.2) (0, z) := analyticAt_snd.comp analyticAt_fst
    have s3 : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.2) (0, z) := analyticAt_snd
    refine ((s3.fun_sub s2).fun_inv (by simpa using sne hz)).fun_smul (AnalyticAt.fun_div ?_ ?_ (F0 z hz))
    · refine (s3.fun_pow m).fun_add (Finset.analyticAt_fun_sum _ fun j _ => ?_)
      exact ((ac j).comp_of_eq s1 rfl).fun_mul (s3.fun_pow _)
    · exact (aF (by simpa using ρ0) (sub' hz)).comp_of_eq (s1.prod s3) rfl
  -- the properties that hold for small `x`
  have near : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ z ∈ sphere (0 : ℂ) r,
      F (x, z) ≠ 0 ∧ ‖z ^ m * e z - F (x, z)‖ * ((2 / r) ^ m * B) ≤ 1 / 2 := by
    refine (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually fun z hz => ?_
    have cF := (aF (x := 0) (by simpa using ρ0) (sub' hz)).continuousAt
    have ce : ContinuousAt (fun p : ℂ × ℂ => e p.2) (0, z) :=
      (loc (sub' hz)).2.1.continuousAt.comp_of_eq continuousAt_snd rfl
    have cc : ContinuousAt (fun p : ℂ × ℂ => ‖p.2 ^ m * e p.2 - F p‖ * ((2 / r) ^ m * B)) (0, z) :=
      ((((continuousAt_snd.pow m).mul ce).sub cF).norm).mul continuousAt_const
    refine (cF.eventually_ne (F0 z hz)).and ((cc.eventually_lt_const ?_).mono fun _ h => h.le)
    simp [(loc (sub' hz)).1]
  have good : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), F p * q p = W p.1 p.2 := by
    have t1 : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
    have t2 : Tendsto (fun p : ℂ × ℂ => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto 0
    filter_upwards [t1.eventually near, t1.eventually (ball_mem_nhds 0 ρ0),
      t1.eventually ((det_analytic aM).continuousAt.eventually_ne D0),
      t2.eventually (ball_mem_nhds 0 r0)] with ⟨x, y⟩ hn hx hD hy
    simp only at hn hx hD hy
    rw [dist_zero_right] at hx
    have dΦ : DifferentiableOn ℂ (fun z => F (x, z)) (ball 0 R) := fun z hz =>
      ((aF hx hz).differentiableAt.comp z (by fun_prop)).differentiableWithinAt
    have dW : DifferentiableOn ℂ (W x) (ball 0 R) := by
      have : Differentiable ℂ (W x) := by fun_prop
      exact this.differentiableOn
    refine quotient r0 rR dΦ dW (fun z hz => (hn z hz).1) (fun h dh => ?_) hy
    refine moments r0 rR dΦ dW de e0' (fun z hz => (hn z hz).1) eB
      (fun z hz => (hn z hz).2) (fun k hk => ?_) dh
    -- the first moments vanish by the choice of the coefficients
    have cont (i : ℕ) : ContinuousOn (fun z => z ^ i / F (x, z)) (sphere 0 r) :=
      (continuousOn_id.pow i).div (dΦ.continuousOn.mono sub') fun z hz => (hn z hz).1
    have s : ∮ z in C(0, r), z ^ k * (W x z / F (x, z)) = I (k + m) x + ∑ j : Fin m, c j x * I (k + j) x := by
      have : ∀ z, z ^ k * (W x z / F (x, z)) = z ^ (k + m) / F (x, z) +
          ∑ j : Fin m, c j x * (z ^ (k + j) / F (x, z)) := fun z => by
        simp only [W, pow_add, add_div, mul_add, Finset.sum_div, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      simp only [this]
      have i1 : CircleIntegrable (fun z => z ^ (k + m) / F (x, z)) 0 r := cint r0 (cont _)
      have i2 (j : Fin m) : CircleIntegrable (fun z => c j x * (z ^ (k + j) / F (x, z))) 0 r :=
        cint r0 (continuousOn_const.mul (cont _))
      have i3 : CircleIntegrable (fun z => ∑ j : Fin m, c j x * (z ^ (k + j) / F (x, z))) 0 r :=
        cint r0 (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (cont _))
      rw [circleIntegral.integral_add i1 i3, circleIntegral.integral_fun_sum fun j _ => i2 j]
      simp only [circleIntegral.integral_const_mul, I]
    have cr := congrFun (Matrix.mulVec_cramer (M x) (b x)) ⟨k, hk⟩
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, b] at cr
    rw [s]
    have : ∑ j : Fin m, c j x * I (k + j) x = -I (k + m) x := by
      apply mul_left_cancel₀ hD
      rw [← cr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c]; field_simp
      exact mul_comm _ _
    rw [this]; ring
  have q0 : q 0 ≠ 0 := by
    intro h
    have t : Tendsto (fun y : ℂ => ((0 : ℂ), y)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun y : ℂ => ((0 : ℂ), y) := by fun_prop
      exact this.tendsto 0
    have l : ∀ᶠ y in 𝓝[≠] (0 : ℂ), e y * q (0, y) = 1 := by
      filter_upwards [(t.eventually good).filter_mono nhdsWithin_le_nhds,
        he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h1 h2 y0
      simp only [h2, W, c0, zero_mul, Finset.sum_const_zero, add_zero] at h1
      exact mul_left_cancel₀ (pow_ne_zero m y0) (by rw [mul_one, ← mul_assoc]; exact h1)
    have c1 : Tendsto (fun y => e y * q (0, y)) (𝓝[≠] 0) (𝓝 (e 0 * q 0)) :=
      (ae.continuousAt.mul (aq.continuousAt.tendsto.comp t)).mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique_of_eventuallyEq c1 (tendsto_const_nhds (x := (1 : ℂ))) l
    rw [h, mul_zero] at this; exact zero_ne_one this
  refine ⟨c, fun p => (q p)⁻¹, fun j => ⟨ac j, c0 j⟩, aq.fun_inv q0, inv_ne_zero q0, ?_⟩
  filter_upwards [good, aq.continuousAt.eventually_ne q0] with p h1 h2
  change F p = (q p)⁻¹ * W p.1 p.2
  rw [← h1]; field_simp
end
end Arche.Lessons.GeoBlowUps.Preparation
