import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

open MeasureTheory Filter Topology SchwartzMap LineDeriv
open scoped ENNReal ContDiff

namespace Arche.Lessons.Unbounded.Hardy

/-- The space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The partial derivative in the variable `x_j`. -/
noncomputable def pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : Fin 3) (f : E3 → V) (x : E3) : V :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- `|∇u|² = |∂₁u|² + |∂₂u|² + |∂₃u|²`. -/
noncomputable def gradSq (u : E3 → ℂ) (x : E3) : ℝ := ∑ j, ‖pd j u x‖ ^ 2

theorem pd_schwartz (j : Fin 3) (u : 𝓢(E3, ℂ)) (x : E3) :
    pd j u x = (∂_{(EuclideanSpace.single j 1 : E3)} u : 𝓢(E3, ℂ)) x :=
  (lineDerivOp_apply_eq_fderiv _ _ _).symm

theorem integrable_sq (u : 𝓢(E3, ℂ)) : Integrable fun x => ‖u x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm u.continuous.aestronglyMeasurable).1
    (u.memLp 2 (by norm_num))

theorem integrable_pd_sq (j : Fin 3) (u : 𝓢(E3, ℂ)) :
    Integrable fun x => ‖pd j u x‖ ^ 2 := by
  simp only [pd_schwartz]
  exact integrable_sq _

theorem integrable_gradSq (u : 𝓢(E3, ℂ)) : Integrable (gradSq u) :=
  integrable_finsetSum _ fun j _ => integrable_pd_sq j u

/-- `∂_j |u|² = 2 Re(ū ∂_j u)`, written with the real inner product of `ℂ`. -/
theorem pd_normSq (j : Fin 3) (u : 𝓢(E3, ℂ)) (x : E3) :
    pd j (fun y => ‖u y‖ ^ 2) x = 2 * inner ℝ (u x) (pd j u x) := by
  have h := (u.hasFDerivAt x).norm_sq
  rw [pd, h.fderiv]
  simp [pd]
  ring

/-- Step 1, for one vector field with the components `F j`. -/
theorem vectorField (u : 𝓢(E3, ℂ)) (F : Fin 3 → E3 → ℝ) (hF : ∀ j, ContDiff ℝ 1 (F j))
    (M : ℝ) (hM : ∀ j x, |F j x| ≤ M) (hM' : ∀ j x, |pd j (F j) x| ≤ M) :
    Integrable (fun x => (∑ j, pd j (F j) x - ∑ j, F j x ^ 2) * ‖u x‖ ^ 2) ∧
    ∫ x, (∑ j, pd j (F j) x - ∑ j, F j x ^ 2) * ‖u x‖ ^ 2 ≤ ∫ x, gradSq u x := by
  have cu := u.continuous
  have cpd : ∀ j, Continuous fun x => pd j u x := fun j => by
    simp only [pd_schwartz]; exact SchwartzMap.continuous _
  have cF : ∀ j, Continuous (F j) := fun j => (hF j).continuous
  have cF' : ∀ j, Continuous fun x => pd j (F j) x := fun j =>
    ((hF j).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have iu := integrable_sq u
  have i1 : ∀ j, Integrable fun x => F j x * ‖u x‖ ^ 2 := fun j =>
    iu.bdd_mul (cF j).aestronglyMeasurable (ae_of_all _ fun x => hM j x)
  have i2 : ∀ j, Integrable fun x => pd j (F j) x * ‖u x‖ ^ 2 := fun j =>
    iu.bdd_mul (cF' j).aestronglyMeasurable (ae_of_all _ fun x => hM' j x)
  have i3 : ∀ j, Integrable fun x => F j x ^ 2 * ‖u x‖ ^ 2 := fun j =>
    iu.bdd_mul (c := M ^ 2) ((cF j).pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM j x) 2)
  have i4 : ∀ j, Integrable fun x => pd j (fun y => ‖u y‖ ^ 2) x := fun j => by
    refine (iu.add (integrable_pd_sq j u)).mono' ?_ (ae_of_all _ fun x => ?_)
    · simp only [pd_normSq]
      exact (continuous_const.mul (cu.inner (cpd j))).aestronglyMeasurable
    · rw [pd_normSq, Real.norm_eq_abs, abs_mul, abs_two]
      have h := abs_real_inner_le_norm (u x) (pd j u x)
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖u x‖ - ‖pd j u x‖)]
  have i5 : ∀ j, Integrable fun x => F j x * pd j (fun y => ‖u y‖ ^ 2) x := fun j =>
    (i4 j).bdd_mul (cF j).aestronglyMeasurable (ae_of_all _ fun x => hM j x)
  -- integration by parts in the variable `x_j`
  have parts : ∀ j, ∫ x, F j x * pd j (fun y => ‖u y‖ ^ 2) x =
      -∫ x, pd j (F j) x * ‖u x‖ ^ 2 := fun j =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 j) (i5 j) (i1 j)
      (fun x _ => ((hF j).differentiable (by norm_num)) x)
      (fun x _ => (u.hasFDerivAt x).norm_sq.differentiableAt)
  -- the square of one component
  have square : ∀ j, 0 ≤ (∫ x, ‖pd j u x‖ ^ 2) - (∫ x, pd j (F j) x * ‖u x‖ ^ 2) +
      ∫ x, F j x ^ 2 * ‖u x‖ ^ 2 := fun j => by
    have expand : ∀ x, ‖pd j u x + F j x • u x‖ ^ 2 =
        ‖pd j u x‖ ^ 2 + F j x * pd j (fun y => ‖u y‖ ^ 2) x + F j x ^ 2 * ‖u x‖ ^ 2 := by
      intro x
      rw [norm_add_sq_real, pd_normSq, inner_smul_right, norm_smul, real_inner_comm,
        mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h : 0 ≤ ∫ x, ‖pd j u x + F j x • u x‖ ^ 2 := integral_nonneg fun x => by positivity
    simp only [expand] at h
    have i45 : Integrable fun x => ‖pd j u x‖ ^ 2 + F j x * pd j (fun y => ‖u y‖ ^ 2) x :=
      (integrable_pd_sq j u).add (i5 j)
    rw [integral_add i45 (i3 j),
      integral_add (integrable_pd_sq j u) (i5 j), parts j] at h
    linarith
  have form : (fun x => (∑ j, pd j (F j) x - ∑ j, F j x ^ 2) * ‖u x‖ ^ 2) =
      fun x => ∑ j, (pd j (F j) x * ‖u x‖ ^ 2 - F j x ^ 2 * ‖u x‖ ^ 2) := by
    ext x; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have i6 : ∀ j ∈ Finset.univ, Integrable fun x =>
      pd j (F j) x * ‖u x‖ ^ 2 - F j x ^ 2 * ‖u x‖ ^ 2 := fun j _ => (i2 j).sub (i3 j)
  rw [form]
  refine ⟨integrable_finsetSum _ i6, ?_⟩
  unfold gradSq
  rw [integral_finsetSum _ i6, integral_finsetSum _ fun j _ => integrable_pd_sq j u]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_sub (i2 j) (i3 j)]
  linarith [square j]

/-- The divergence of a radial field `x p(|x|²)`, component by component. -/
theorem pd_radial (j : Fin 3) (p : ℝ → ℝ) (p' : ℝ) (x : E3) (h : HasDerivAt p p' (‖x‖ ^ 2)) :
    pd j (fun y : E3 => y j * p (‖y‖ ^ 2)) x = p (‖x‖ ^ 2) + 2 * x j ^ 2 * p' := by
  have h1 : HasFDerivAt (fun y : E3 => y j) (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt
  have h2 := h.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h3 := h1.mul h2
  rw [pd]
  erw [h3.fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

theorem sum_sq (x : E3) : ∑ j, x j ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

theorem coord_sq_le (x : E3) (j : Fin 3) : x j ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← sum_sq]; exact Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem contDiff_radial (j : Fin 3) (p : ℝ → ℝ) (hp : ∀ s, 0 ≤ s → ContDiffAt ℝ 1 p s) :
    ContDiff ℝ 1 fun y : E3 => y j * p (‖y‖ ^ 2) := by
  refine (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.mul (contDiff_iff_contDiffAt.2 fun x => ?_)
  exact (hp _ (by positivity)).comp x (contDiff_norm_sq ℝ).contDiffAt

/-- The passage to the limit by monotone convergence. -/
theorem limit {f : ℕ → E3 → ℝ} {g : E3 → ℝ} {C : ℝ} (hf : ∀ n, Integrable (f n))
    (h0 : ∀ n x, 0 ≤ f n x) (mono : ∀ x, Monotone fun n => f n x)
    (lim : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hC : ∀ n, ∫ x, f n x ≤ C) : Integrable g ∧ ∫ x, g x ≤ C := by
  have g0 : ∀ᵐ x, 0 ≤ g x := lim.mono fun x hx => ge_of_tendsto' hx fun n => h0 n x
  have gm : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) lim
  have C0 : 0 ≤ C := (integral_nonneg (h0 0)).trans (hC 0)
  have T := lintegral_tendsto_of_tendsto_of_monotone (μ := (volume : Measure E3))
    (f := fun n x => ENNReal.ofReal (f n x)) (F := fun x => ENNReal.ofReal (g x))
    (fun n => (hf n).aemeasurable.ennreal_ofReal)
    (ae_of_all _ fun x a b hab => ENNReal.ofReal_le_ofReal (mono x hab))
    (lim.mono fun x hx => (ENNReal.continuous_ofReal.tendsto _).comp hx)
  have B : ∫⁻ x, ENNReal.ofReal (g x) ≤ ENNReal.ofReal C := le_of_tendsto' T fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ (h0 n))]
    exact ENNReal.ofReal_le_ofReal (hC n)
  refine ⟨⟨gm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal g0]
    exact B.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae g0 gm]
    exact ENNReal.toReal_le_of_le_ofReal C0 B

/-- The numbers `ε = 1/(n+1)`. -/
noncomputable def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem eps_pos (n : ℕ) : 0 < eps n := Nat.one_div_pos_of_nat
theorem eps_anti : Antitone eps := fun _ _ h => Nat.one_div_le_one_div h
theorem eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem ae_ne : ∀ᵐ x : E3, x ≠ 0 := by
  simp [ae_iff]

/-- Step 2 for a fixed `ε`. -/
theorem hardyEps (u : 𝓢(E3, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => ‖x‖ ^ 2 * ‖u x‖ ^ 2 / (4 * (‖x‖ ^ 2 + ε) ^ 2)) ∧
    ∫ x, ‖x‖ ^ 2 * ‖u x‖ ^ 2 / (4 * (‖x‖ ^ 2 + ε) ^ 2) ≤ ∫ x, gradSq u x := by
  let p : ℝ → ℝ := fun s => 1 / (2 * (s + ε))
  have dp : ∀ s, 0 ≤ s → HasDerivAt p (-1 / (2 * (s + ε) ^ 2)) s := fun s hs => by
    have h : HasDerivAt (fun s => 2 * (s + ε)) 2 s := by
      simpa using ((hasDerivAt_id s).add_const ε).const_mul 2
    have h' := h.inv (by positivity)
    have e : p = fun s => (2 * (s + ε))⁻¹ := by ext; simp only [p, one_div]
    rw [e]
    convert! h' using 1
    field_simp
  have cp : ∀ s, 0 ≤ s → ContDiffAt ℝ 1 p s := fun s hs =>
    contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const))
      (by positivity)
  have deriv : ∀ j x, pd j (fun y : E3 => y j * p (‖y‖ ^ 2)) x =
      p (‖x‖ ^ 2) + 2 * x j ^ 2 * (-1 / (2 * (‖x‖ ^ 2 + ε) ^ 2)) := fun j x =>
    pd_radial j p _ x (dp _ (by positivity))
  obtain ⟨hi, hle⟩ := vectorField u (fun j y => y j * p (‖y‖ ^ 2))
    (fun j => contDiff_radial j p cp) (1 + 2 / ε)
    (fun j x => by
      have a : |x j| ≤ ‖x‖ := abs_le_of_sq_le_sq (coord_sq_le x j) (norm_nonneg _)
      have q : (0 : ℝ) < ‖x‖ ^ 2 + ε := by positivity
      rw [abs_mul, abs_of_nonneg (show 0 ≤ p (‖x‖ ^ 2) by positivity)]
      simp only [p]
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have : (1 + 2 / ε) * (2 * (‖x‖ ^ 2 + ε)) = 2 * ‖x‖ ^ 2 + 2 * ε + 4 * ‖x‖ ^ 2 / ε + 4 := by
        field_simp; ring
      rw [this]
      have : 0 ≤ 4 * ‖x‖ ^ 2 / ε := by positivity
      nlinarith [sq_nonneg (‖x‖ - 1)])
    (fun j x => by
      have q : (0 : ℝ) < ‖x‖ ^ 2 + ε := by positivity
      rw [deriv]
      have h1 : p (‖x‖ ^ 2) ≤ 1 / ε := one_div_le_one_div_of_le hε (by nlinarith [norm_nonneg x])
      have h1' : 0 ≤ p (‖x‖ ^ 2) := by positivity
      have h2 : 2 * x j ^ 2 * (-1 / (2 * (‖x‖ ^ 2 + ε) ^ 2)) =
          -(x j ^ 2 / (‖x‖ ^ 2 + ε) ^ 2) := by field_simp
      have h3 : x j ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 ≤ 1 / ε := by
        rw [div_le_div_iff₀ (by positivity) hε]
        nlinarith [coord_sq_le x j, sq_nonneg (x j), sq_nonneg ‖x‖]
      have h3' : 0 ≤ x j ^ 2 / (‖x‖ ^ 2 + ε) ^ 2 := by positivity
      have h4 : 2 / ε = 1 / ε + 1 / ε := by ring
      rw [h2, abs_le]; constructor <;> linarith)
  have key : ∀ x : E3, ‖x‖ ^ 2 * ‖u x‖ ^ 2 / (4 * (‖x‖ ^ 2 + ε) ^ 2) ≤
      (∑ j, pd j (fun y : E3 => y j * p (‖y‖ ^ 2)) x -
        ∑ j, (x j * p (‖x‖ ^ 2)) ^ 2) * ‖u x‖ ^ 2 := fun x => by
    have q : (0 : ℝ) < ‖x‖ ^ 2 + ε := by positivity
    have e : ∑ j, pd j (fun y : E3 => y j * p (‖y‖ ^ 2)) x - ∑ j, (x j * p (‖x‖ ^ 2)) ^ 2 =
        (‖x‖ ^ 2 + 6 * ε) / (4 * (‖x‖ ^ 2 + ε) ^ 2) := by
      simp only [deriv, mul_pow]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_sq]
      simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rw [e, div_mul_eq_mul_div]
    gcongr
    linarith
  have m : AEStronglyMeasurable
      (fun x : E3 => ‖x‖ ^ 2 * ‖u x‖ ^ 2 / (4 * (‖x‖ ^ 2 + ε) ^ 2)) volume :=
    (Continuous.div₀ (f := fun x : E3 => ‖x‖ ^ 2 * ‖u x‖ ^ 2)
      (g := fun x : E3 => 4 * (‖x‖ ^ 2 + ε) ^ 2) (by fun_prop) (by fun_prop)
      fun x => by positivity).aestronglyMeasurable
  have i := hi.mono' m (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (by positivity)]; exact key x)
  exact ⟨i, (integral_mono i hi key).trans hle⟩

/-- Step 2: part (a). -/
theorem partA (u : 𝓢(E3, ℂ)) :
    Integrable (fun x => ‖u x‖ ^ 2 / ‖x‖ ^ 2) ∧
    ∫ x, ‖u x‖ ^ 2 / ‖x‖ ^ 2 ≤ 4 * ∫ x, gradSq u x := by
  have L := limit (f := fun n x => ‖x‖ ^ 2 * ‖u x‖ ^ 2 / (4 * (‖x‖ ^ 2 + eps n) ^ 2))
    (g := fun x => ‖u x‖ ^ 2 / ‖x‖ ^ 2 / 4) (C := ∫ x, gradSq u x)
    (fun n => (hardyEps u (eps_pos n)).1) (fun n x => by positivity)
    (fun x a b hab => by
      have := eps_pos b
      have := eps_anti hab
      dsimp only
      gcongr)
    (ae_ne.mono fun x hx => by
      have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have t : Tendsto (fun n => ‖x‖ ^ 2 * ‖u x‖ ^ 2 / (4 * (‖x‖ ^ 2 + eps n) ^ 2)) atTop
          (𝓝 (‖x‖ ^ 2 * ‖u x‖ ^ 2 / (4 * (‖x‖ ^ 2 + 0) ^ 2))) :=
        tendsto_const_nhds.div (((tendsto_const_nhds.add eps_lim).pow 2).const_mul 4)
          (by positivity)
      convert t using 2
      field_simp
      ring)
    (fun n => (hardyEps u (eps_pos n)).2)
  have e : (fun x : E3 => ‖u x‖ ^ 2 / ‖x‖ ^ 2) = fun x => 4 * (‖u x‖ ^ 2 / ‖x‖ ^ 2 / 4) := by
    ext x; ring
  rw [e, integral_const_mul]
  exact ⟨L.1.const_mul 4, by linarith [L.2]⟩

/-- Step 3 for a fixed `ε`. -/
theorem coulombEps (u : 𝓢(E3, ℂ)) {Z ε : ℝ} (hZ : 0 < Z) (hε : 0 < ε) :
    Integrable (fun x => ‖u x‖ ^ 2 / √(‖x‖ ^ 2 + ε)) ∧
    Z * ∫ x, ‖u x‖ ^ 2 / √(‖x‖ ^ 2 + ε) ≤
      (∫ x, gradSq u x) + Z ^ 2 / 4 * ∫ x, ‖u x‖ ^ 2 := by
  let p : ℝ → ℝ := fun s => Z / 2 * (√(s + ε))⁻¹
  have dp : ∀ s, 0 ≤ s → HasDerivAt p (-(Z / 4) / √(s + ε) ^ 3) s := fun s hs => by
    have q : 0 < s + ε := by positivity
    have w := Real.sqrt_pos.2 q
    have h := (((hasDerivAt_id s).add_const ε).sqrt q.ne').inv w.ne'
    convert! h.const_mul (Z / 2) using 1
    simp only [id]
    field_simp
    ring
  have cp : ∀ s, 0 ≤ s → ContDiffAt ℝ 1 p s := fun s hs => by
    have q : s + ε ≠ 0 := by positivity
    exact contDiffAt_const.mul (((contDiffAt_id.add contDiffAt_const).sqrt q).inv
      (Real.sqrt_pos.2 (by simp only [id]; positivity)).ne')
  have deriv : ∀ j x, pd j (fun y : E3 => y j * p (‖y‖ ^ 2)) x =
      p (‖x‖ ^ 2) + 2 * x j ^ 2 * (-(Z / 4) / √(‖x‖ ^ 2 + ε) ^ 3) := fun j x =>
    pd_radial j p _ x (dp _ (by positivity))
  have w0 : ∀ x : E3, 0 < √(‖x‖ ^ 2 + ε) := fun x => Real.sqrt_pos.2 (by positivity)
  have w2 : ∀ x : E3, √(‖x‖ ^ 2 + ε) ^ 2 = ‖x‖ ^ 2 + ε := fun x => Real.sq_sqrt (by positivity)
  obtain ⟨hi, hle⟩ := vectorField u (fun j y => y j * p (‖y‖ ^ 2))
    (fun j => contDiff_radial j p cp) (Z / 2 + Z * (√ε)⁻¹)
    (fun j x => by
      have a : |x j| ≤ √(‖x‖ ^ 2 + ε) := by
        refine abs_le_of_sq_le_sq ?_ (w0 x).le
        rw [w2]; linarith [coord_sq_le x j]
      have h0 : 0 ≤ p (‖x‖ ^ 2) := by positivity
      rw [abs_mul, abs_of_nonneg h0]
      calc |x j| * p (‖x‖ ^ 2) ≤ √(‖x‖ ^ 2 + ε) * p (‖x‖ ^ 2) := by gcongr
        _ = Z / 2 := by have := w0 x; simp only [p]; field_simp
        _ ≤ _ := by have : 0 ≤ Z * (√ε)⁻¹ := by positivity
                    linarith)
    (fun j x => by
      have w := w0 x
      rw [deriv]
      have h0 : (√(‖x‖ ^ 2 + ε))⁻¹ ≤ (√ε)⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 hε) (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x]))
      have h1 : p (‖x‖ ^ 2) ≤ Z / 2 * (√ε)⁻¹ := by simp only [p]; gcongr
      have h1' : 0 ≤ p (‖x‖ ^ 2) := by positivity
      have h2 : 2 * x j ^ 2 * (-(Z / 4) / √(‖x‖ ^ 2 + ε) ^ 3) =
          -(Z / 2 * (x j ^ 2 / √(‖x‖ ^ 2 + ε) ^ 3)) := by ring
      have h3 : x j ^ 2 / √(‖x‖ ^ 2 + ε) ^ 3 ≤ (√(‖x‖ ^ 2 + ε))⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have : (√(‖x‖ ^ 2 + ε))⁻¹ * √(‖x‖ ^ 2 + ε) ^ 3 = √(‖x‖ ^ 2 + ε) ^ 2 := by field_simp
        rw [this, w2]; linarith [coord_sq_le x j]
      have h4 : Z / 2 * (x j ^ 2 / √(‖x‖ ^ 2 + ε) ^ 3) ≤ Z / 2 * (√ε)⁻¹ := by
        gcongr; exact h3.trans h0
      have h4' : 0 ≤ Z / 2 * (x j ^ 2 / √(‖x‖ ^ 2 + ε) ^ 3) := by positivity
      rw [h2, abs_le]; constructor <;> linarith)
  have key : ∀ x : E3, Z * (‖u x‖ ^ 2 / √(‖x‖ ^ 2 + ε)) - Z ^ 2 / 4 * ‖u x‖ ^ 2 ≤
      (∑ j, pd j (fun y : E3 => y j * p (‖y‖ ^ 2)) x -
        ∑ j, (x j * p (‖x‖ ^ 2)) ^ 2) * ‖u x‖ ^ 2 := fun x => by
    have w := w0 x
    have e1 : ∑ j, pd j (fun y : E3 => y j * p (‖y‖ ^ 2)) x =
        Z / 2 * ((2 * ‖x‖ ^ 2 + 3 * ε) / √(‖x‖ ^ 2 + ε) ^ 3) := by
      simp only [deriv]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul Finset.univ (fun i => 2 * x i ^ 2),
        ← Finset.mul_sum Finset.univ (fun i => x i ^ 2), sum_sq]
      simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      rw [w2]; push_cast; ring
    have e1' : Z / √(‖x‖ ^ 2 + ε) ≤ Z / 2 * ((2 * ‖x‖ ^ 2 + 3 * ε) / √(‖x‖ ^ 2 + ε) ^ 3) := by
      have : Z / √(‖x‖ ^ 2 + ε) =
          Z / 2 * ((2 * √(‖x‖ ^ 2 + ε) ^ 2) / √(‖x‖ ^ 2 + ε) ^ 3) := by field_simp
      rw [this, w2]
      gcongr
      linarith
    have e2 : ∑ j, (x j * p (‖x‖ ^ 2)) ^ 2 ≤ Z ^ 2 / 4 := by
      simp only [mul_pow]
      rw [← Finset.sum_mul, sum_sq]
      have : ‖x‖ ^ 2 * p (‖x‖ ^ 2) ^ 2 = Z ^ 2 / 4 * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε)) := by
        simp only [p, mul_pow, inv_pow, w2]; ring
      rw [this]
      have : ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      nlinarith [sq_nonneg Z]
    rw [e1]
    have : Z * (‖u x‖ ^ 2 / √(‖x‖ ^ 2 + ε)) - Z ^ 2 / 4 * ‖u x‖ ^ 2 =
        (Z / √(‖x‖ ^ 2 + ε) - Z ^ 2 / 4) * ‖u x‖ ^ 2 := by ring
    rw [this]
    gcongr
  have i : Integrable fun x : E3 => ‖u x‖ ^ 2 / √(‖x‖ ^ 2 + ε) := by
    refine ((integrable_sq u).mul_const (√ε)⁻¹).mono'
      (Continuous.div (by fun_prop) (by fun_prop) fun x => (w0 x).ne').aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    gcongr
    nlinarith [norm_nonneg x]
  refine ⟨i, ?_⟩
  have h := (integral_mono ((i.const_mul Z).sub ((integrable_sq u).const_mul (Z ^ 2 / 4)))
    hi key).trans hle
  simp only [Pi.sub_apply] at h
  rw [integral_sub (i.const_mul Z) ((integrable_sq u).const_mul _), integral_const_mul,
    integral_const_mul] at h
  linarith

/-- Step 3: part (b). -/
theorem partB (u : 𝓢(E3, ℂ)) {Z : ℝ} (hZ : 0 < Z) :
    Integrable (fun x => ‖u x‖ ^ 2 / ‖x‖) ∧
    -(Z ^ 2 / 4) * ∫ x, ‖u x‖ ^ 2 ≤ (∫ x, gradSq u x) - Z * ∫ x, ‖u x‖ ^ 2 / ‖x‖ := by
  have L := limit (f := fun n x => ‖u x‖ ^ 2 / √(‖x‖ ^ 2 + eps n))
    (g := fun x => ‖u x‖ ^ 2 / ‖x‖)
    (C := ((∫ x, gradSq u x) + Z ^ 2 / 4 * ∫ x, ‖u x‖ ^ 2) / Z)
    (fun n => (coulombEps u hZ (eps_pos n)).1) (fun n x => by positivity)
    (fun x a b hab => by
      have := eps_pos b
      have := eps_anti hab
      have : 0 < √(‖x‖ ^ 2 + eps b) := Real.sqrt_pos.2 (by positivity)
      dsimp only
      gcongr)
    (ae_ne.mono fun x hx => by
      have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have t : Tendsto (fun n => ‖u x‖ ^ 2 / √(‖x‖ ^ 2 + eps n)) atTop
          (𝓝 (‖u x‖ ^ 2 / √(‖x‖ ^ 2 + 0))) :=
        tendsto_const_nhds.div ((tendsto_const_nhds.add eps_lim).sqrt)
          (by rw [add_zero, Real.sqrt_sq (norm_nonneg x)]; exact hx')
      rwa [add_zero, Real.sqrt_sq (norm_nonneg x)] at t)
    (fun n => by
      rw [le_div_iff₀ hZ, mul_comm]
      exact (coulombEps u hZ (eps_pos n)).2)
  refine ⟨L.1, ?_⟩
  have h := L.2
  rw [le_div_iff₀ hZ] at h
  linarith

/-- ana.unbounded.hardy.proof. Hardy's inequality (a) and the bound (b), for every Schwartz function
on `ℝ³`. All integrals that occur are finite. -/
theorem hardy (u : 𝓢(E3, ℂ)) :
    (Integrable (gradSq u) ∧ Integrable (fun x => ‖u x‖ ^ 2 / ‖x‖ ^ 2) ∧
      ∫ x, ‖u x‖ ^ 2 / ‖x‖ ^ 2 ≤ 4 * ∫ x, gradSq u x) ∧
    ∀ Z : ℝ, 0 < Z → Integrable (fun x => ‖u x‖ ^ 2) ∧ Integrable (fun x => ‖u x‖ ^ 2 / ‖x‖) ∧
      -(Z ^ 2 / 4) * ∫ x, ‖u x‖ ^ 2 ≤ (∫ x, gradSq u x) - Z * ∫ x, ‖u x‖ ^ 2 / ‖x‖ :=
  ⟨⟨integrable_gradSq u, partA u⟩, fun _ hZ => ⟨integrable_sq u, partB u hZ⟩⟩

end Arche.Lessons.Unbounded.Hardy
