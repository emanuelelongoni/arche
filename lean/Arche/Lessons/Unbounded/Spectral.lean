import Arche.Lessons.Unbounded.Cayley
import Arche.Lessons.Unbounded.Multiplication
import Arche.Lessons.Unbounded.UnitaryModel
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The spectral theorem for self-adjoint operators

Certificate for `ana.unbounded.spectral.proof`: back from the circle to the line.
-/

namespace Arche.Lessons.Unbounded.Spectral

open MeasureTheory Filter Topology Basics Cayley Multiplication Complex
open scoped ENNReal

/-! ### Step 1: multiplication by the variable is self-adjoint -/

section Line

variable {ι : Type*} (μ : ι → Measure ℝ)

/-- The operator `T` of the atom, `(T f)_i(t) = t f_i(t)`. -/
noncomputable def T : K μ →ₗ.[ℂ] K μ := mult (fun t : ℝ => (t : ℂ)) μ

theorem measurable_var : Measurable fun t : ℝ => (t : ℂ) := by fun_prop

/-- The domain of `T` is the one of the atom: `∑_i ∫ t² |f_i(t)|² dμ_i(t) < ∞`. -/
theorem mem_T (f : K μ) :
    f ∈ (T μ).domain ↔ ∑' i, ∫⁻ t, ENNReal.ofReal (t ^ 2 * ‖f i t‖ ^ 2) ∂μ i < ⊤ := by
  refine (exists_rel_iff measurable_var f).trans (iff_of_eq ?_)
  congr 2
  funext i
  refine lintegral_congr fun t => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_real, mul_pow,
    Real.norm_eq_abs, sq_abs]

/-- The function `f⁽ⁿ⁾`, equal to `f` for `|t| ≤ n` and `0` otherwise, as a multiplication. -/
noncomputable def cut (n : ℕ) (t : ℝ) : ℂ := Set.indicator {t : ℝ | |t| ≤ n} (fun _ => 1) t

theorem measurable_cut (n : ℕ) : Measurable (cut n) :=
  measurable_const.indicator (measurableSet_le continuous_abs.measurable measurable_const)

theorem cut_le (n : ℕ) (t : ℝ) : ‖cut n t‖ ≤ 1 := by
  unfold cut; by_cases h : t ∈ {t : ℝ | |t| ≤ n} <;> simp [h]

theorem cut_eq {n : ℕ} {t : ℝ} (h : |t| ≤ n) : cut n t = 1 :=
  Set.indicator_of_mem (s := {t : ℝ | |t| ≤ n}) h _

theorem var_cut_le (n : ℕ) (t : ℝ) : ‖(t : ℂ) * cut n t‖ ≤ n := by
  by_cases h : |t| ≤ n
  · rw [cut_eq h, mul_one, norm_real]; exact h
  · have : cut n t = 0 := Set.indicator_of_notMem (s := {t : ℝ | |t| ≤ n}) h _
    rw [this, mul_zero, norm_zero]; positivity

theorem dense_T : Dense ((T μ).domain : Set (K μ)) := by
  intro f
  choose F hF using fun n : ℕ => exists_rel_of_bounded (measurable_cut n) (cut_le n) f
  -- `f⁽ⁿ⁾` is in the domain
  have dom : ∀ n, F n ∈ (T μ).domain := fun n => by
    obtain ⟨g, hg⟩ := exists_rel_of_bounded (measurable_var.mul (measurable_cut n)) (var_cut_le n) f
    refine ⟨g, fun i => ?_⟩
    filter_upwards [hg i, hF n i] with t a b
    rw [a, b]; simp only [Pi.mul_apply]; ring
  -- `f⁽ⁿ⁾ → f` in each member
  have each : ∀ i, Tendsto (fun n => ‖(F n - f) i‖ ^ 2) atTop (𝓝 0) := fun i => by
    have e : ∀ n, ‖(F n - f) i‖ ^ 2 =
        (∫⁻ t, ‖(cut n t - 1) * f i t‖ₑ ^ 2 ∂μ i).toReal := fun n => by
      rw [norm_sq_eq]
      congr 1
      refine lintegral_congr_ae ?_
      have := Lp.coeFn_sub (F n i) (f i)
      filter_upwards [hF n i, this] with t a b
      rw [FunLike.coe_sub, Pi.sub_apply, b, Pi.sub_apply, a]; congr 2; ring
    simp only [e]
    rw [← ENNReal.toReal_zero]
    refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ?_
    rw [← lintegral_zero (μ := μ i)]
    refine tendsto_lintegral_of_dominated_convergence' (fun t => ‖f i t‖ₑ ^ 2)
      (fun n => ?_) (fun n => ae_of_all _ fun t => ?_) (lintegral_lt_top (f i)).ne
      (ae_of_all _ fun t => ?_)
    · exact (((measurable_cut n).sub measurable_const).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (f i))).eNorm.pow_const 2
    · simp only [eNorm_mul]
      have : ‖cut n t - 1‖ₑ ≤ 1 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold cut; by_cases h : t ∈ {t : ℝ | |t| ≤ n} <;> simp [h]
      calc _ ≤ (1 * ‖f i t‖ₑ) ^ 2 := by gcongr
        _ = _ := by rw [one_mul]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with n hn
      rw [cut_eq (Nat.ceil_le.1 hn)]; simp
  have lim : Tendsto F atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have s : Tendsto (fun n => ‖F n - f‖ ^ 2) atTop (𝓝 0) := by
      simp only [norm_sq]
      rw [← tsum_zero (α := ℝ) (β := ι)]
      refine tendsto_tsum_of_dominated_convergence (bound := fun i => ‖f i‖ ^ 2) (summable_sq f)
        each (Eventually.of_forall fun n i => ?_)
      rw [norm_pow, norm_norm]
      gcongr
      refine Lp.norm_le_norm_of_ae_le ?_
      have := Lp.coeFn_sub (F n i) (f i)
      filter_upwards [hF n i, this] with t a b
      rw [FunLike.coe_sub, Pi.sub_apply, b, Pi.sub_apply, a]
      unfold cut; by_cases h : t ∈ {t : ℝ | |t| ≤ n} <;> simp [h]
    have := s.sqrt
    simpa using this
  exact mem_closure_of_tendsto lim (Eventually.of_forall dom)

theorem symmetric_T : Symmetric (T μ) := by
  refine ⟨dense_T μ, fun f g => ?_⟩
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mult_rel f i, mult_rel g i] with t a b
  have a' : (T μ f : K μ) i t = t * (f : K μ) i t := a
  have b' : (T μ g : K μ) i t = t * (g : K μ) i t := b
  simp only [a', b', RCLike.inner_apply, map_mul, conj_ofReal]
  ring

/-- `T + c` is onto for `c = ± i`: the solution of `(T + c) f = g` is `g / (t + c)`. -/
theorem image_T {c : ℂ} (hc : ∀ t : ℝ, 1 ≤ ‖(t : ℂ) + c‖ ∧ |t| ≤ ‖(t : ℂ) + c‖) :
    image (T μ) c = ⊤ := by
  refine image_eq_top.2 fun g => ?_
  have ne : ∀ t : ℝ, (t : ℂ) + c ≠ 0 := fun t h => by
    have := (hc t).1; rw [h, norm_zero] at this; linarith
  have m : Measurable fun t : ℝ => ((t : ℂ) + c)⁻¹ := (measurable_var.add_const c).inv
  obtain ⟨f, hf⟩ := exists_rel_of_bounded m (C := 1) (fun t => by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hc t).1) g
  obtain ⟨f', hf'⟩ := exists_rel_of_bounded (measurable_var.mul m) (C := 1) (fun t => by
    rw [Pi.mul_apply, norm_mul, norm_inv, norm_real, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (hc t).2 (norm_nonneg _)) g
  have r : Rel (fun t : ℝ => (t : ℂ)) f f' := fun i => by
    filter_upwards [hf i, hf' i] with t a b
    rw [b, a]; simp only [Pi.mul_apply]; ring
  obtain ⟨hd, e⟩ := mult_eq r
  refine ⟨⟨f, hd⟩, ?_⟩
  change mult (fun t : ℝ => (t : ℂ)) μ ⟨f, hd⟩ + c • f = g
  rw [e]
  refine lp.ext (funext fun i => Lp.ext ?_)
  rw [FunLike.coe_add, FunLike.coe_smul]
  filter_upwards [Lp.coeFn_add (f' i) (c • f i), Lp.coeFn_smul c (f i), hf i, hf' i] with t a b d e
  rw [Pi.add_apply, Pi.smul_apply, a, Pi.add_apply, b, Pi.smul_apply, d, e, smul_eq_mul]
  simp only [Pi.mul_apply]
  have := ne t
  field_simp

/-- Step 1: part (a). -/
theorem selfAdjoint_T : IsSelfAdjoint (T μ) := by
  have b : ∀ t : ℝ, ∀ c : ℂ, c.re = 0 → |c.im| = 1 →
      1 ≤ ‖(t : ℂ) + c‖ ∧ |t| ≤ ‖(t : ℂ) + c‖ := fun t c h0 h1 => by
    have r := abs_re_le_norm ((t : ℂ) + c)
    have i := abs_im_le_norm ((t : ℂ) + c)
    simp only [add_re, ofReal_re, h0, add_zero, add_im, ofReal_im, zero_add, h1] at r i
    exact ⟨i, r⟩
  exact (isSelfAdjoint_iff_top (symmetric_T μ)).2
    ⟨image_T μ fun t => b t I (by simp) (by simp), image_T μ fun t => b t (-I) (by simp) (by simp)⟩

end Line

/-! ### The operator on the circle -/

section Circle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The function `h(z) = i (1 + z) / (1 - z)`. -/
noncomputable def h (z : Circle) : ℂ := I * (1 + z) / (1 - z)

theorem h_real (z : Circle) : ((h z).re : ℂ) = h z := by
  rw [← conj_eq_iff_re]
  have hz : (z : ℂ) ≠ 0 := z.coe_ne_zero
  simp only [h, map_div₀, map_mul, map_add, map_sub, map_one, conj_I, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv]
  by_cases h1 : (z : ℂ) = 1
  · simp [h1]
  · have a : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have b : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.2 h1
    have c : (1 : ℂ) - (z : ℂ)⁻¹ ≠ 0 := by
      rw [show (1 : ℂ) - (z : ℂ)⁻¹ = (z - 1) / z by field_simp]; exact div_ne_zero b hz
    field_simp
    ring

variable {I' : Type*} {ν : I' → Measure Circle}

/-- `Φ` turns `U` into the multiplication by `z`. -/
def Turns (U : H ≃ₗᵢ[ℂ] H) (Ψ : H ≃ₗᵢ[ℂ] K ν) : Prop :=
  ∀ x, Rel (fun z : Circle => (z : ℂ)) (Ψ x) (Ψ (U x))

variable {A : H →ₗ.[ℂ] H} {U : H ≃ₗᵢ[ℂ] H} {Ψ : H ≃ₗᵢ[ℂ] K ν}

/-- Step 2: the point `1` has measure zero. Otherwise `V` has a fixed vector. -/
theorem one_null [∀ i, IsFiniteMeasure (ν i)] (hU : IsCayley A ⊤ ⊤ (onTop U)) (hΨ : Turns U Ψ)
    (i : I') : ν i {1} = 0 := by
  classical
  by_contra hne
  let u : Lp ℂ 2 (ν i) := indicatorConstLp 2 (measurableSet_singleton (1 : Circle))
    (measure_ne_top _ _) (1 : ℂ)
  let f : K ν := lp.single 2 i u
  have r : Rel (fun z : Circle => (z : ℂ)) f f := fun j => by
    by_cases hj : j = i
    · subst hj
      rw [show f j = u from lp.single_apply_self (E := fun i => Lp ℂ 2 (ν i)) 2 j u]
      filter_upwards [indicatorConstLp_coeFn (p := 2)
        (hs := measurableSet_singleton (1 : Circle)) (hμs := measure_ne_top (ν j) _)
        (c := (1 : ℂ))] with z hz
      rw [show u z = _ from hz]
      by_cases h1 : z = 1 <;> simp [h1]
    · rw [show f j = 0 from lp.single_apply_ne (E := fun i => Lp ℂ 2 (ν i)) 2 i u hj]
      filter_upwards [Lp.coeFn_zero ℂ 2 (ν j)] with z hz
      rw [hz]; simp
  -- the vector is fixed by `U`
  have fix : U (Ψ.symm f) = Ψ.symm f := by
    apply Ψ.injective
    have h1 := hΨ (Ψ.symm f)
    rw [Ψ.apply_symm_apply] at h1
    rw [Ψ.apply_symm_apply]
    exact h1.unique r
  have zero : Ψ.symm f = 0 := by
    have := hU.injective (a₁ := ⟨Ψ.symm f, trivial⟩) (a₂ := 0) (by simp [fix])
    exact congrArg Subtype.val this
  have fz : f = 0 := by rw [← Ψ.apply_symm_apply f, zero, map_zero]
  have uz : u = 0 := by
    have := congrArg (fun k : K ν => k i) fz
    exact (lp.single_apply_self (E := fun i => Lp ℂ 2 (ν i)) 2 i u).symm.trans this
  have n : ‖u‖ = 0 := by rw [uz, norm_zero]
  have hreal : (ν i).real {1} ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 hne
  simp only [u] at n
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)] at n
  simp [hreal] at n

/-- Step 3: `y = A x` exactly if `Ψ y = h Ψ x`. -/
theorem graph_iff [∀ i, IsFiniteMeasure (ν i)] (hU : IsCayley A ⊤ ⊤ (onTop U)) (hΨ : Turns U Ψ)
    (x y : H) : (x, y) ∈ A.graph ↔ Rel h (Ψ x) (Ψ y) := by
  have ne1 : ∀ i, ∀ᵐ z : Circle ∂ν i, (1 : ℂ) - z ≠ 0 := fun i => by
    have : ∀ᵐ z : Circle ∂ν i, z ≠ 1 := by rw [ae_iff]; simpa using one_null hU hΨ i
    filter_upwards [this] with z hz e
    exact hz (Circle.ext (by rw [Circle.coe_one]; exact (sub_eq_zero.1 e).symm))
  -- the images of `v - U v` and of `i (v + U v)`
  have minus : ∀ v i, (Ψ (v - U v) i : Circle → ℂ) =ᵐ[ν i] fun z => (1 - z) * Ψ v i z := by
    intro v i
    rw [map_sub, FunLike.coe_sub]
    filter_upwards [Lp.coeFn_sub (Ψ v i) (Ψ (U v) i), hΨ v i] with z a b
    rw [Pi.sub_apply, a, Pi.sub_apply, b]; ring
  have plus : ∀ v i, (Ψ (I • (v + U v)) i : Circle → ℂ) =ᵐ[ν i]
      fun z => I * (1 + z) * Ψ v i z := by
    intro v i
    rw [map_smul, map_add, FunLike.coe_smul, FunLike.coe_add]
    filter_upwards [Lp.coeFn_add (Ψ v i) (Ψ (U v) i),
      Lp.coeFn_smul I (Ψ v i + Ψ (U v) i), hΨ v i] with z a b c
    rw [Pi.smul_apply, Pi.add_apply, b, Pi.smul_apply, a, Pi.add_apply, c, smul_eq_mul]; ring
  have rel : ∀ v, Rel h (Ψ (v - U v)) (Ψ (I • (v + U v))) := fun v i => by
    filter_upwards [minus v i, plus v i, ne1 i] with z a b c
    rw [a, b, h]; field_simp
  constructor
  · intro hxy
    obtain ⟨hx, rfl⟩ := mem_graph.1 hxy
    obtain ⟨⟨v, _⟩, hv⟩ : x ∈ Set.range fun y : (⊤ : Submodule ℂ H) => (y : H) - onTop U y :=
      hU.range ▸ hx
    obtain ⟨hd, e⟩ := hU.apply ⟨v, trivial⟩
    have hv : v - U v = x := hv
    subst hv
    have e : A ⟨v - U v, hx⟩ = I • (v + U v) := e
    rw [e]
    exact rel v
  · intro r
    -- `g = f / (1 - z) = (h f + i f) / (2 i)`
    let v : H := (2 * I)⁻¹ • (y + I • x)
    have hv : Ψ (v - U v) = Ψ x := by
      refine lp.ext (funext fun i => Lp.ext ?_)
      have e1 : (Ψ v i : Circle → ℂ) =ᵐ[ν i] fun z => (2 * I)⁻¹ * (h z + I) * Ψ x i z := by
        simp only [v]
        rw [map_smul, map_add, map_smul, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_smul]
        filter_upwards [Lp.coeFn_smul (2 * I)⁻¹ (Ψ y i + I • Ψ x i),
          Lp.coeFn_add (Ψ y i) (I • Ψ x i), Lp.coeFn_smul I (Ψ x i), r i] with z a b c d
        rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, a, Pi.smul_apply, b, Pi.add_apply, c,
          Pi.smul_apply, d, smul_eq_mul, smul_eq_mul]
        ring
      filter_upwards [minus v i, e1, ne1 i] with z a b c
      have e2 : h z + I = 2 * I / (1 - z) := by rw [h]; field_simp; ring
      rw [a, b, e2]
      have := I_ne_zero
      field_simp
    have hv' : v - U v = x := Ψ.injective hv
    have r2 := rel v
    rw [hv] at r2
    have hy : I • (v + U v) = y := Ψ.injective (r2.unique r)
    obtain ⟨hd, e⟩ := hU.apply ⟨v, trivial⟩
    have hd : v - U v ∈ A.domain := hd
    have e : A ⟨v - U v, hd⟩ = I • (v + U v) := e
    have g := mem_graph.2 ⟨hd, e⟩
    rwa [hv', hy] at g

end Circle

/-! ### Step 4: move the measures to the line -/

/-- `h` as a map to the line. -/
noncomputable def c (z : Circle) : ℝ := (h z).re

/-- The inverse `t ↦ (t - i) / (t + i)` of `h`. -/
noncomputable def k (t : ℝ) : Circle := ⟨(t - I) / (t + I), by
  change _ ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_div]
  have e : ‖(t : ℂ) - I‖ = ‖(t : ℂ) + I‖ := by
    rw [← norm_conj]; simp
  have ne : (t : ℂ) + I ≠ 0 := fun h => by simpa using congrArg im h
  rw [e, div_self (norm_ne_zero_iff.2 ne)]⟩

theorem add_I_ne (t : ℝ) : (t : ℂ) + I ≠ 0 := fun h => by simpa using congrArg im h

theorem h_k (t : ℝ) : h (k t) = t := by
  have ne := add_I_ne t
  have e : ((k t : Circle) : ℂ) = (t - I) / (t + I) := rfl
  have h1 : (1 : ℂ) - k t = 2 * I / (t + I) := by rw [e]; field_simp; ring
  have h2 : (1 : ℂ) + k t = 2 * t / (t + I) := by rw [e]; field_simp; ring
  rw [h, h1, h2]
  have := I_ne_zero
  field_simp

theorem c_k (t : ℝ) : c (k t) = t := by rw [c, h_k, ofReal_re]

theorem k_c {z : Circle} (hz : z ≠ 1) : k (c z) = z := by
  apply Circle.ext
  have ne : (1 : ℂ) - z ≠ 0 := fun e => hz (Circle.ext (by
    rw [Circle.coe_one]; exact (sub_eq_zero.1 e).symm))
  have e : ((k (c z) : Circle) : ℂ) = (c z - I) / (c z + I) := rfl
  have h1 : h z + I = 2 * I / (1 - z) := by rw [h]; field_simp; ring
  have h2 : h z - I = 2 * I * z / (1 - z) := by rw [h]; field_simp; ring
  rw [e, c, h_real, h1, h2]
  have := I_ne_zero
  field_simp

theorem measurable_c : Measurable c := by
  have hc : Measurable fun z : Circle => (z : ℂ) := by fun_prop
  exact measurable_re.comp ((measurable_const.mul (measurable_const.add hc)).div
    (measurable_const.sub hc))

theorem measurable_k : Measurable k := by
  refine Measurable.subtype_mk ?_
  exact (measurable_var.sub_const I).div (measurable_var.add_const I)

section Move

variable {I' : Type*} (ν : I' → Measure Circle)

/-- `μ_i(E) = ν_i(h⁻¹(E))`. -/
noncomputable def mu (i : I') : Measure ℝ := (ν i).map c

theorem k_preserving {i : I'} (h1 : ν i {1} = 0) : MeasurePreserving k (mu ν i) (ν i) := by
  refine ⟨measurable_k, ?_⟩
  rw [mu, Measure.map_map measurable_k measurable_c]
  have : k ∘ c =ᵐ[ν i] id := by
    have : ∀ᵐ z : Circle ∂ν i, z ≠ 1 := by rw [ae_iff]; simpa using h1
    exact this.mono fun z hz => k_c hz
  rw [Measure.map_congr this, Measure.map_id]

/-- `f ↦ f ∘ h⁻¹` as a unitary map `L²(ν_i) → L²(μ_i)`. -/
theorem exists_move {i : I'} (h1 : ν i {1} = 0) : ∃ W : Lp ℂ 2 (ν i) ≃ₗᵢ[ℂ] Lp ℂ 2 (mu ν i),
    ∀ f, (W f : ℝ → ℂ) =ᵐ[mu ν i] fun t => f (k t) := by
  have hk := k_preserving ν h1
  have hc : MeasurePreserving c (ν i) (mu ν i) := ⟨measurable_c, rfl⟩
  refine ⟨LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ k hk) fun g => ?_,
    fun f => Lp.coeFn_compMeasurePreserving f hk⟩
  refine ⟨Lp.compMeasurePreserving c hc g, Lp.ext ?_⟩
  refine (Lp.coeFn_compMeasurePreserving _ hk).trans ?_
  refine (hk.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g hc)).trans ?_
  exact ae_of_all _ fun t => by simp only [Function.comp_apply, c_k]

/-- The unitary maps of the members together. -/
theorem exists_move_all (h1 : ∀ i, ν i {1} = 0) : ∃ W : K ν ≃ₗᵢ[ℂ] K (mu ν),
    ∀ f i, (W f i : ℝ → ℂ) =ᵐ[mu ν i] fun t => f i (k t) := by
  choose W hW using fun i => exists_move ν (h1 i)
  let J : K ν →ₗᵢ[ℂ] K (mu ν) :=
    { toFun := fun f => ⟨fun i => W i (f i), memℓp_of_summable (by
        simpa only [LinearIsometryEquiv.norm_map] using summable_sq f)⟩
      map_add' := fun f g => lp.ext (funext fun i => (W i).map_add (f i) (g i))
      map_smul' := fun a f => lp.ext (funext fun i => (W i).map_smul a (f i))
      norm_map' := fun f => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [norm_sq, norm_sq]
        exact tsum_congr fun i => by simp }
  refine ⟨LinearIsometryEquiv.ofSurjective J fun g => ?_, fun f i => hW i (f i)⟩
  refine ⟨⟨fun i => (W i).symm (g i), memℓp_of_summable (by
    simpa only [LinearIsometryEquiv.norm_map] using summable_sq g)⟩, ?_⟩
  exact lp.ext (funext fun i => (W i).apply_symm_apply (g i))

/-- The maps turn the multiplication by `h` into the multiplication by `t`. -/
theorem rel_move (h1 : ∀ i, ν i {1} = 0) (W : K ν ≃ₗᵢ[ℂ] K (mu ν))
    (hW : ∀ f i, (W f i : ℝ → ℂ) =ᵐ[mu ν i] fun t => f i (k t)) (f g : K ν) :
    Rel h f g ↔ Rel (fun t : ℝ => (t : ℂ)) (W f) (W g) := by
  constructor
  · intro r i
    have := (k_preserving ν (h1 i)).quasiMeasurePreserving.ae_eq_comp (r i)
    filter_upwards [hW f i, hW g i, this] with t a b d
    rw [a, b]
    simpa only [Function.comp_apply, h_k] using d
  · intro r i
    have hc : MeasurePreserving c (ν i) (mu ν i) := ⟨measurable_c, rfl⟩
    have q := hc.quasiMeasurePreserving
    have n : ∀ᵐ z : Circle ∂ν i, z ≠ 1 := by rw [ae_iff]; simpa using h1 i
    filter_upwards [q.ae_eq_comp (hW f i), q.ae_eq_comp (hW g i), q.ae_eq_comp (r i), n]
      with z a b d hz
    simp only [Function.comp_apply, k_c hz] at a b d
    rw [a, b] at d
    rw [d, c, h_real]

end Move

/-- **ana.unbounded.spectral.proof.** Part (a) for every family of finite measures on `ℝ`, with the
domain of the atom, and part (b) for every self-adjoint operator of a complex Hilbert space. -/
theorem spectral :
    -- (a)
    (∀ (ι : Type*) (μ : ι → Measure ℝ), (∀ i, IsFiniteMeasure (μ i)) →
      (∀ f : K μ, f ∈ (T μ).domain ↔
        ∑' i, ∫⁻ t, ENNReal.ofReal (t ^ 2 * ‖f i t‖ ^ 2) ∂μ i < ⊤) ∧
      (∀ (f : (T μ).domain) (i : ι),
        (T μ f i : ℝ → ℂ) =ᵐ[μ i] fun t => (t : ℂ) * (f : K μ) i t) ∧
      IsSelfAdjoint (T μ)) ∧
    -- (b)
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →ₗ.[ℂ] H), IsSelfAdjoint A →
      ∃ (I' : Set H) (μ : I' → Measure ℝ), (∀ i, IsFiniteMeasure (μ i)) ∧
        ∃ Φ : H ≃ₗᵢ[ℂ] K μ, Φ '' A.domain = (T μ).domain ∧
          ∀ x : A.domain, ∃ hx : Φ x ∈ (T μ).domain, Φ (A x) = T μ ⟨Φ x, hx⟩) := by
  refine ⟨fun ι μ _ => ⟨mem_T μ, fun f i => mult_rel f i, selfAdjoint_T μ⟩, ?_⟩
  intro H _ _ _ A hA
  obtain ⟨U, hU⟩ := exists_unitary hA
  obtain ⟨I', ν, fin, Ψ, hΨ⟩ := UnitaryModel.unitaryModel U
  have h1 : ∀ i, ν i {1} = 0 := one_null (Ψ := Ψ) hU hΨ
  obtain ⟨W, hW⟩ := exists_move_all ν h1
  have key : ∀ x y, (x, y) ∈ A.graph ↔ Rel (fun t : ℝ => (t : ℂ)) (W (Ψ x)) (W (Ψ y)) :=
    fun x y => (graph_iff hU hΨ x y).trans (rel_move ν h1 W hW _ _)
  refine ⟨I', mu ν, fun i => by unfold mu; infer_instance, Ψ.trans W, ?_, fun x => ?_⟩
  · ext f
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨W (Ψ (A ⟨x, hx⟩)), (key _ _).1 (A.mem_graph ⟨x, hx⟩)⟩
    · rintro ⟨g, hg⟩
      have := (key ((Ψ.trans W).symm f) ((Ψ.trans W).symm g)).2 (by
        have e : ∀ f, W (Ψ ((Ψ.trans W).symm f)) = f := (Ψ.trans W).apply_symm_apply
        rwa [e, e])
      obtain ⟨hd, -⟩ := mem_graph.1 this
      exact ⟨_, hd, (Ψ.trans W).apply_symm_apply f⟩
  · obtain ⟨hd, e⟩ := mult_eq ((key _ _).1 (A.mem_graph x))
    exact ⟨hd, e.symm⟩

end Arche.Lessons.Unbounded.Spectral
