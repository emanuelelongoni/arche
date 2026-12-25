import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic

/-! # A term that keeps step

The plane is `ℝ × ℝ`. All norms of the plane are equivalent, so the choice of the norm plays no part
in the statements about small errors. -/

namespace Arche.Lessons.Next.N14Fixed.InStep

open Filter Topology

/-- The map `F(x, y) = (2x, 4y + x²)`. -/
def F (z : ℝ × ℝ) : ℝ × ℝ := (2 * z.1, 4 * z.2 + z.1 ^ 2)

/-- Its linear part `A(x, y) = (2x, 4y)`. -/
def A (z : ℝ × ℝ) : ℝ × ℝ := (2 * z.1, 4 * z.2)

/-- The change of coordinates in (a). In Lean `log 0 = 0`, so the term is `0` for `x = 0`. -/
noncomputable def key (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, z.2 - z.1 ^ 2 * Real.log |z.1| / (4 * Real.log 2))

/-- Step 1. -/
lemma step1 (z : ℝ × ℝ) : key (F z) = A (key z) := by
  obtain ⟨x, y⟩ := z
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine Prod.ext rfl ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp [key, F, A]
  · have hl : Real.log |2 * x| = Real.log |x| + Real.log 2 := by
      rw [abs_mul, abs_two, Real.log_mul two_ne_zero (abs_ne_zero.2 hx), add_comm]
    simp only [key, F, A, hl]
    field_simp
    ring

/-- Step 2: `x² ln|x|` has the derivative `2x ln|x| + x`, also at `0`. -/
lemma deriv_term (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 * Real.log |x|) (2 * (x * Real.log x) + x) x := by
  simp only [Real.log_abs]
  rcases eq_or_ne x 0 with rfl | hx
  · -- the quotient at `0` is `x ln|x|`, which tends to `0`
    rw [hasDerivAt_iff_tendsto_slope]
    have h : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[≠] 0) (𝓝 (2 * (0 * Real.log 0) + 0)) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : x ≠ 0 := hx
    simp only [slope_def_field]
    field_simp
    ring
  · refine ((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_log hx)).congr_deriv ?_
    field_simp
    ring

/-- Step 2: `key` is continuously differentiable, with the identity as its derivative at `0`. -/
lemma step2 : ContDiff ℝ 1 key ∧ HasFDerivAt key (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
  have hc : ContDiff ℝ 1 fun x : ℝ => x ^ 2 * Real.log |x| := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (deriv_term x).differentiableAt, ?_⟩
    rw [funext fun x => (deriv_term x).deriv]
    exact (continuous_const.mul Real.continuous_mul_log).add continuous_id
  refine ⟨contDiff_fst.prodMk (contDiff_snd.sub ((hc.comp contDiff_fst).div_const _)), ?_⟩
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
  have h3 := ((deriv_term 0).div_const (4 * Real.log 2)).comp_hasFDerivAt (0 : ℝ × ℝ) h1
  refine (h1.prodMk (h2.sub h3)).congr_fderiv ?_
  ext <;> simp

/-- Step 3. The linear part of a map as in (b) has a second row that is zero. -/
lemma step3 {h R : ℝ × ℝ → ℝ × ℝ} (hF : ∀ᶠ z in 𝓝 0, h (F z) = A (h z))
    (H : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (Q : QuadraticMap ℝ (ℝ × ℝ) (ℝ × ℝ))
    (hh : ∀ᶠ z in 𝓝 0, h z = H z + Q z + R z)
    (hR : Tendsto (fun z => ‖R z‖ / ‖z‖ ^ 2) (𝓝[≠] 0) (𝓝 0)) (z : ℝ × ℝ) : (H z).2 = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = (H (1, 0)).2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (H (0, 1)).2 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = (Q (1, 0)).2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (QuadraticMap.polar Q (1, 0) (0, 1)).2 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (Q (0, 1)).2 := ⟨_, rfl⟩
  have split (x y : ℝ) : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by ext <;> simp
  have eH (x y : ℝ) : (H (x, y)).2 = a * x + b * y := by
    rw [split, map_add, map_smul, map_smul, ha, hb]
    simp [mul_comm]
  have eQ (x y : ℝ) : (Q (x, y)).2 = α * x ^ 2 + β * (x * y) + γ * y ^ 2 := by
    rw [split, QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hα, hβ, hγ]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  -- the points `(x, 0)` and `F(x, 0) = (2x, x²)` for `x → 0`
  have c1 : Tendsto (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun x : ℝ => ((x, 0) : ℝ × ℝ)).tendsto' _ _ rfl
  have c2 : Tendsto (fun x : ℝ => ((2 * x, x ^ 2) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun x : ℝ => ((2 * x, x ^ 2) : ℝ × ℝ)).tendsto' _ _ (by simp)
  have p1 : Tendsto (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨c1.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with x hx h0
      exact hx (congrArg Prod.fst h0)⟩
  have p2 : Tendsto (fun x : ℝ => ((2 * x, x ^ 2) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨c2.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with x hx h0
      have : 2 * x = 0 := congrArg Prod.fst h0
      exact hx (by simpa using this)⟩
  have small : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 ∧ |x| < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with x hx h1
    exact ⟨hx, by simpa using h1⟩
  -- the errors at these points are small compared with `x²`
  have r1 : Tendsto (fun x : ℝ => (R (x, 0)).2 / x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hR.comp p1)
    filter_upwards [small] with x hx
    have n : ‖((x, 0) : ℝ × ℝ)‖ = |x| := by simp [Prod.norm_def]
    simp only [Function.comp_apply, n, sq_abs]
    rw [norm_div, Real.norm_of_nonneg (sq_nonneg x)]
    gcongr
    exact norm_snd_le _
  have r2 : Tendsto (fun x : ℝ => (R (2 * x, x ^ 2)).2 / x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h4 := (hR.comp p2).const_mul 4
    rw [mul_zero] at h4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [small] with x hx
    have hpos : 0 < x ^ 2 := by have := hx.1; positivity
    have n : ‖((2 * x, x ^ 2) : ℝ × ℝ)‖ = 2 * |x| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two, abs_pow]
      exact max_eq_left (by nlinarith [abs_nonneg x, hx.2])
    simp only [Function.comp_apply, n, mul_pow, sq_abs]
    rw [norm_div, Real.norm_of_nonneg hpos.le,
      show 4 * (‖R (2 * x, x ^ 2)‖ / (2 ^ 2 * x ^ 2)) = ‖R (2 * x, x ^ 2)‖ / x ^ 2 by
        field_simp; norm_num]
    gcongr
    exact norm_snd_le _
  let e (x : ℝ) : ℝ := (R (2 * x, x ^ 2)).2 / x ^ 2 - 4 * ((R (x, 0)).2 / x ^ 2)
  have he : Tendsto e (𝓝[≠] 0) (𝓝 0) := by simpa using r2.sub (r1.const_mul 4)
  -- compare the second components of `h(F(x,0)) = A h(x,0)`
  have comp : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 ∧
      2 * a * x = (b + 2 * β * x + γ * x ^ 2 + e x) * x ^ 2 := by
    filter_upwards [small, (c1.mono_left nhdsWithin_le_nhds).eventually hF,
      (c1.mono_left nhdsWithin_le_nhds).eventually hh,
      (c2.mono_left nhdsWithin_le_nhds).eventually hh] with x hx h1 h2 h3
    have hx0 := hx.1
    refine ⟨hx0, ?_⟩
    have h4 : (h (2 * x, x ^ 2)).2 = 4 * (h (x, 0)).2 := by
      simpa [F, A] using congrArg Prod.snd h1
    rw [h2, h3] at h4
    simp only [Prod.snd_add, eH, eQ] at h4
    have h5 : e x * x ^ 2 = (R (2 * x, x ^ 2)).2 - 4 * (R (x, 0)).2 := by
      simp only [e]; field_simp
    linear_combination -h4 - h5
  have id0 : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hT : Tendsto (fun x => b + 2 * β * x + γ * x ^ 2 + e x) (𝓝[≠] 0) (𝓝 b) := by
    simpa using (((id0.const_mul (2 * β)).const_add b).add ((id0.pow 2).const_mul γ)).add he
  -- divide by `x`
  have a0 : a = 0 := by
    have h1 : Tendsto (fun _ : ℝ => 2 * a) (𝓝[≠] 0) (𝓝 (b * 0)) := by
      refine (hT.mul id0).congr' ?_
      filter_upwards [comp] with x hx
      exact mul_right_cancel₀ hx.1 (by linear_combination -hx.2)
    have := tendsto_nhds_unique h1 tendsto_const_nhds
    linarith
  -- divide by `x²`
  have b0 : b = 0 := by
    refine tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_)
    filter_upwards [comp] with x hx
    have := hx.2
    rw [a0, mul_zero, zero_mul, eq_comm] at this
    exact ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hx.1)).symm
  rw [show z = (z.1, z.2) from rfl, eH, a0, b0]
  ring

/-- Step 4. The expansion of the second order at `0`, by the mean value inequality along the segment
from `0` to `z`. -/
lemma taylor {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {h : E → G} (hh : ContDiffAt ℝ 2 h 0) :
    Tendsto (fun z => ‖h z - h 0 - fderiv ℝ h 0 z - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ h) 0 z z‖ /
      ‖z‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have hD : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) 0) 0 :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℝ h z :=
    (hh.eventually (by simp)).mono fun z hz => hz.differentiableAt two_ne_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs := hD.isLittleO.def (half_pos hε)
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and hs)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)]
    with z hz hzr
  have hz : 0 < ‖z‖ := norm_pos_iff.2 hz
  have on (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • z ∈ Metric.ball (0 : E) r := by
    rw [mem_ball_zero_iff] at hzr ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left hz.le ht.2).trans_lt hzr
  let D := fderiv ℝ h 0
  let B := fderiv ℝ (fderiv ℝ h) 0
  let g (t : ℝ) : G := h (t • z) - t • D z - (t ^ 2 / 2) • B z z
  have dg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (fderiv ℝ h (t • z) z - D z - t • B z z) (Set.Icc 0 1) t := by
    have h1 : HasDerivAt (fun t : ℝ => t • z) z t := by
      simpa using (hasDerivAt_id t).smul_const z
    have h2 := (hB _ (on t ht)).1.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ => t • D z) (D z) t := by
      simpa using (hasDerivAt_id t).smul_const (D z)
    have h4 : HasDerivAt (fun t : ℝ => (t ^ 2 / 2) • B z z) (t • B z z) t := by
      refine (((hasDerivAt_pow 2 t).div_const 2).smul_const (B z z)).congr_deriv ?_
      congr 1
      simp
    exact ((h2.sub h3).sub h4).hasDerivWithinAt
  have bound (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ‖fderiv ℝ h (t • z) z - D z - t • B z z‖ ≤ ε / 2 * ‖z‖ ^ 2 := by
    have h1 := (hB _ (on t ⟨ht.1, ht.2.le⟩)).2
    rw [sub_zero] at h1
    have h2 : fderiv ℝ h (t • z) z - D z - t • B z z =
        (fderiv ℝ h (t • z) - fderiv ℝ h 0 - fderiv ℝ (fderiv ℝ h) 0 (t • z)) z := by
      simp [D, B]
    rw [h2]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ ε / 2 * ‖t • z‖ * ‖z‖ := by gcongr
      _ ≤ ε / 2 * ‖z‖ * ‖z‖ := by
        gcongr
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left hz.le ht.2.le
      _ = _ := by ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' dg bound
  have e : g 1 - g 0 = h z - h 0 - D z - (1 / 2 : ℝ) • B z z := by
    simp only [g, one_smul, zero_smul]
    norm_num
    abel
  rw [e] at key
  rw [dist_zero_right, norm_div, norm_norm, Real.norm_of_nonneg (by positivity),
    div_lt_iff₀ (by positivity)]
  exact key.trans_lt (by gcongr; linarith)

/-- Certifies `x.top.fixed.in-step.solution`. (a) `h(x,y) = (x, y - x² ln|x| / (4 ln 2))` satisfies
`h ∘ F = A ∘ h` in the whole plane, and it is continuously differentiable with the identity as its
derivative at `0`. (b) If `h ∘ F = A ∘ h` near `0`, `h(0) = 0` and `h = H + Q + R` near `0` with `H`
linear, `Q` quadratic and `R(z)/|z|² → 0`, then `H` is not invertible. (c) No `h` that is twice
continuously differentiable near `0` and has an invertible derivative there satisfies
`h ∘ F = A ∘ h` near `0`. -/
theorem in_step :
    ((∀ z, key (F z) = A (key z)) ∧ ContDiff ℝ 1 key ∧
      HasFDerivAt key (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0) ∧
    (∀ (h R : ℝ × ℝ → ℝ × ℝ) (H : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (Q : QuadraticMap ℝ (ℝ × ℝ) (ℝ × ℝ)),
      h 0 = 0 → (∀ᶠ z in 𝓝 0, h (F z) = A (h z)) → (∀ᶠ z in 𝓝 0, h z = H z + Q z + R z) →
      Tendsto (fun z => ‖R z‖ / ‖z‖ ^ 2) (𝓝[≠] 0) (𝓝 0) → ¬ Function.Bijective H) ∧
    ¬ ∃ h : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ 2 h 0 ∧ Function.Bijective (fderiv ℝ h 0) ∧
      ∀ᶠ z in 𝓝 0, h (F z) = A (h z) := by
  have b (h R : ℝ × ℝ → ℝ × ℝ) (H : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (Q : QuadraticMap ℝ (ℝ × ℝ) (ℝ × ℝ))
      (_ : h 0 = 0) (hF : ∀ᶠ z in 𝓝 0, h (F z) = A (h z))
      (hh : ∀ᶠ z in 𝓝 0, h z = H z + Q z + R z)
      (hR : Tendsto (fun z => ‖R z‖ / ‖z‖ ^ 2) (𝓝[≠] 0) (𝓝 0)) : ¬ Function.Bijective H := by
    intro hb
    obtain ⟨z, hz⟩ := hb.2 (0, 1)
    have := step3 hF H Q hh hR z
    rw [hz] at this
    exact one_ne_zero this
  refine ⟨⟨step1, step2⟩, b, ?_⟩
  rintro ⟨h, hh, hb, hF⟩
  -- the equation at `0` gives `h(0) = A h(0)`, so `h(0) = 0`
  have h0 : h 0 = 0 := by
    have h1 := hF.self_of_nhds
    rw [show F 0 = 0 by simp [F]] at h1
    have h2 : (h 0).1 = 2 * (h 0).1 := congrArg Prod.fst h1
    have h3 : (h 0).2 = 4 * (h 0).2 := congrArg Prod.snd h1
    exact Prod.ext (by simp only [Prod.fst_zero]; linarith) (by simp only [Prod.snd_zero]; linarith)
  let B : LinearMap.BilinMap ℝ (ℝ × ℝ) (ℝ × ℝ) :=
    (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (fderiv ℝ h) 0).toLinearMap
  let Q : QuadraticMap ℝ (ℝ × ℝ) (ℝ × ℝ) := (1 / 2 : ℝ) • B.toQuadraticMap
  refine b h (fun z => h z - h 0 - fderiv ℝ h 0 z - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ h) 0 z z)
    (fderiv ℝ h 0).toLinearMap Q h0 hF (.of_forall fun z => ?_) (taylor hh) hb
  have hQ : Q z = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ h) 0 z z := rfl
  rw [hQ, h0]
  simp only [ContinuousLinearMap.coe_coe]
  abel

end Arche.Lessons.Next.N14Fixed.InStep
