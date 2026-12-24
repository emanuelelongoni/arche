import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

open MeasureTheory Set Filter Real
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Interpolation.GaussianSigns

/-- `sgn t = 1` for `t ≥ 0` and `-1` for `t < 0`. -/
def sg (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

lemma sg_measurable : Measurable sg :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- The density `(2π)^(-N/2) exp(-|g|²/2)`. -/
def rho (N : ℕ) (g : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (2 * π) ^ (-(N : ℝ) / 2) * exp (-‖g‖ ^ 2 / 2)

/-- The normal measure `γ` on `ℝ^N`. -/
def gamma (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  volume.withDensity fun g => ENNReal.ofReal (rho N g)

lemma rho_nonneg (N : ℕ) (g : EuclideanSpace ℝ (Fin N)) : 0 ≤ rho N g := by
  unfold rho; positivity

lemma rho_continuous (N : ℕ) : Continuous (rho N) := by unfold rho; fun_prop

/-- The one-dimensional normal density. -/
def phi (t : ℝ) : ℝ := (2 * π) ^ (-(1 : ℝ) / 2) * exp (-t ^ 2 / 2)

lemma phi_eq (t : ℝ) : phi t = (2 * π) ^ (-(1 : ℝ) / 2) * exp (-(1 / 2) * t ^ 2) := by
  unfold phi; congr 2; ring

lemma integral_phi : ∫ t, phi t = 1 := by
  simp only [phi_eq]
  rw [integral_const_mul, integral_gaussian, show π / (1 / 2) = 2 * π by ring, sqrt_eq_rpow,
    ← rpow_add (by positivity)]
  norm_num

lemma integrable_phi : Integrable phi := by
  simp only [funext phi_eq]
  exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _

/-- The density is a product. -/
lemma rho_prod {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : rho N x = ∏ i, phi (x i) := by
  unfold rho phi
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← exp_sum, EuclideanSpace.norm_sq_eq,
    Finset.card_univ, Fintype.card_fin, ← rpow_natCast, ← rpow_mul (by positivity)]
  congr 2
  · ring
  · rw [← Finset.sum_div, Finset.sum_neg_distrib]; simp

lemma integral_gamma {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ g, F g ∂(gamma N) = ∫ g, rho N g * F g := by
  unfold gamma
  rw [integral_withDensity_eq_integral_toReal_smul (rho_continuous N).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (rho_nonneg N _), smul_eq_mul]

/-- The total mass of `γ` is `1`. -/
lemma gamma_mass (N : ℕ) : gamma N univ = 1 := by
  have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)
  have hi : Integrable fun x : Fin N → ℝ => ∏ i, phi (x i) :=
    Integrable.fintype_prod fun _ => integrable_phi
  have h1 : (fun g => rho N g) =
      (fun x : Fin N → ℝ => ∏ i, phi (x i)) ∘ (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm := by
    ext g; rw [rho_prod]; rfl
  have hint : Integrable (rho N) := by
    show Integrable fun g => rho N g
    rw [h1]
    exact (hv.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  have h2 : ∫ g, rho N g = 1 := by
    rw [h1]
    refine (hv.integral_comp (MeasurableEquiv.measurableEmbedding _)
      (fun x : Fin N → ℝ => ∏ i, phi (x i))).trans ?_
    rw [integral_fintype_prod_volume_eq_prod]
    simp [integral_phi]
  rw [gamma, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (rho_nonneg N)), h2, ENNReal.ofReal_one]

/-! ### Step 1: reduction to the plane -/

/-- `ℝ^(n+2)` as the product of the plane and `ℝ^n`. -/
lemma splitting (n : ℕ) : ∃ e : (Fin (n + 2) → ℝ) ≃ᵐ (ℝ × ℝ) × (Fin n → ℝ),
    MeasurePreserving e volume volume ∧ ∀ x, e x = ((x 0, x 1), fun i => x i.succ.succ) := by
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0
  let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have h₁ : MeasurePreserving e₁ volume volume := volume_preserving_piFinSuccAbove _ 0
  have h₂ : MeasurePreserving e₂ volume volume := volume_preserving_piFinSuccAbove _ 0
  exact ⟨(e₁.trans ((MeasurableEquiv.refl ℝ).prodCongr e₂)).trans MeasurableEquiv.prodAssoc.symm,
    (h₁.trans ((MeasurePreserving.id volume).prod h₂)).trans (volume_preserving_prodAssoc.symm),
    fun _ => rfl⟩

/-- The coordinates other than the first two are integrated out. -/
lemma two_coordinates (n : ℕ) (F : ℝ × ℝ → ℝ) :
    ∫ x : Fin (n + 2) → ℝ, (∏ i, phi (x i)) * F (x 0, x 1) =
      ∫ p : ℝ × ℝ, phi p.1 * phi p.2 * F p := by
  obtain ⟨e, he, hex⟩ := splitting n
  obtain ⟨G, hG⟩ : ∃ G : (ℝ × ℝ) × (Fin n → ℝ) → ℝ, ∀ z, G z =
    (phi z.1.1 * phi z.1.2 * F z.1) * ∏ i, phi (z.2 i) := ⟨_, fun _ => rfl⟩
  calc _ = ∫ x, G (e x) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hG, hex]
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.succ_zero_eq_one]
        ring
    _ = ∫ z, G z := he.integral_comp' G
    _ = (∫ p : ℝ × ℝ, phi p.1 * phi p.2 * F p) * ∫ y : Fin n → ℝ, ∏ i, phi (y i) := by
        simp only [hG]
        exact integral_prod_mul (μ := (volume : Measure (ℝ × ℝ)))
          (ν := (volume : Measure (Fin n → ℝ))) (fun p => phi p.1 * phi p.2 * F p)
          (fun y => ∏ i, phi (y i))
    _ = _ := by rw [integral_fintype_prod_volume_eq_prod]; simp [integral_phi]

/-- An orthonormal basis that begins with two given vectors. -/
lemma basis {n : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin (n + 2))} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin (n + 2)) ℝ (EuclideanSpace ℝ (Fin (n + 2))),
      b 0 = e₁ ∧ b 1 = e₂ := by
  let v : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 2)) := fun i => if i = 0 then e₁ else e₂
  have h₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h₁₂
  have hv0 : v 0 = e₁ := ite_eq_left rfl
  have hv1 : v 1 = e₂ := ite_eq_right (by simp)
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin (n + 2))).domRestrict v) := by
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_⟩
    · show ‖v i‖ = 1
      rcases hi with rfl | rfl
      · rw [hv0, h₁]
      · rw [hv1, h₂]
    · show ⟪v i, v j⟫ = 0
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · rw [hv0, hv1, h₁₂]
      · rw [hv0, hv1, h₂₁]
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, (hb 0 (Or.inl rfl)).trans hv0, (hb 1 (Or.inr rfl)).trans hv1⟩

/-- The change to the coordinates of an orthonormal basis preserves `γ`. -/
lemma rotate {n : ℕ} (b : OrthonormalBasis (Fin (n + 2)) ℝ (EuclideanSpace ℝ (Fin (n + 2))))
    (F : ℝ × ℝ → ℝ) :
    ∫ g, rho (n + 2) g * F (⟪g, b 0⟫, ⟪g, b 1⟫) =
      ∫ x : EuclideanSpace ℝ (Fin (n + 2)), rho (n + 2) x * F (x 0, x 1) := by
  have hr : MeasurePreserving b.repr volume volume := b.repr.measurePreserving
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun g => ?_))
    (hr.integral_comp b.repr.toHomeomorph.measurableEmbedding
      fun x => rho (n + 2) x * F (x 0, x 1))
  have h : ∀ i, (b.repr g) i = ⟪g, b i⟫ := fun i => by
    rw [b.repr_apply_apply, real_inner_comm]
  beta_reduce
  rw [h 0, h 1, rho, rho, b.repr.norm_map]

/-- The integral over `γ` of a function of the coordinates along two orthonormal vectors. -/
lemma plane {N : ℕ} {e₁ e₂ : EuclideanSpace ℝ (Fin N)} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) (F : ℝ × ℝ → ℝ) :
    ∫ g, F (⟪g, e₁⟫, ⟪g, e₂⟫) ∂(gamma N) = ∫ p : ℝ × ℝ, phi p.1 * phi p.2 * F p := by
  have ho : Orthonormal ℝ ![e₁, e₂] := by
    have h₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h₁₂
    refine ⟨fun i => by fin_cases i <;> simp [h₁, h₂], fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  -- so `N ≥ 2`
  have hN : 2 ≤ N := by
    have := ho.linearIndependent.fintype_card_le_finrank
    simpa using this
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl, rfl⟩ := basis h₁ h₂ h₁₂
  have hv := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 2))
  rw [integral_gamma, rotate b F, ← two_coordinates n F,
    ← hv.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  beta_reduce
  rw [rho_prod]; rfl

/-! ### Step 2: the sectors -/

lemma piece {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, f t = c) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = (b - a) * c := by
  have hae : ∀ᵐ t ∂volume.restrict (Ioc a b), f t = c := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono h
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrable_const c).congr (hae.mono fun t ht => ht.symm)
  · rw [intervalIntegral.integral_of_le hab, integral_congr_ae hae]
    simp [hab]

lemma sg_pos {t : ℝ} (h : 0 < t) : sg t = 1 := by simp [sg, h.le]
lemma sg_neg {t : ℝ} (h : t < 0) : sg t = -1 := by simp [sg, not_le.mpr h]

/-- The integral over the angle: the signs differ on two intervals of length `φ`. -/
lemma angle {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) :
    ∫ τ in (-π)..π, sg (cos τ) * sg (cos (τ - φ)) = (2 * π - 2 * φ) - 2 * φ := by
  set f : ℝ → ℝ := fun τ => sg (cos τ) * sg (cos (τ - φ)) with hf
  have hper : Function.Periodic f (2 * π) := by
    intro τ
    simp only [hf, cos_add_two_pi, show τ + 2 * π - φ = (τ - φ) + 2 * π by ring]
  have hshift : ∫ τ in (-π)..π, f τ = ∫ τ in (-(π / 2))..(3 * π / 2), f τ := by
    have := hper.intervalIntegral_add_eq (-π) (-(π / 2))
    rwa [show -π + 2 * π = π by ring, show -(π / 2) + 2 * π = 3 * π / 2 by ring] at this
  rw [hshift]
  have hpos : ∀ s, -(π / 2) < s → s < π / 2 → sg (cos s) = 1 := fun s h h' =>
    sg_pos (cos_pos_of_mem_Ioo ⟨h, h'⟩)
  have hneg : ∀ s, π / 2 < s → s < 3 * π / 2 → sg (cos s) = -1 := fun s h h' =>
    sg_neg (cos_neg_of_pi_div_two_lt_of_lt h (by linarith))
  have hneg' : ∀ s, -(3 * π / 2) < s → s < -(π / 2) → sg (cos s) = -1 := fun s h h' => by
    rw [← cos_neg]; exact hneg _ (by linarith) (by linarith)
  obtain ⟨i1, e1⟩ := piece (f := f) (a := -(π / 2)) (b := -(π / 2) + φ) (c := -1) (by linarith)
    fun t ht => by
      simp only [hf]
      rw [hpos t (by linarith [ht.1]) (by linarith [ht.2]),
        hneg' (t - φ) (by linarith [ht.1]) (by linarith [ht.2])]; ring
  obtain ⟨i2, e2⟩ := piece (f := f) (a := -(π / 2) + φ) (b := π / 2) (c := 1) (by linarith)
    fun t ht => by
      simp only [hf]
      rw [hpos t (by linarith [ht.1]) (by linarith [ht.2]),
        hpos (t - φ) (by linarith [ht.1]) (by linarith [ht.2])]; ring
  obtain ⟨i3, e3⟩ := piece (f := f) (a := π / 2) (b := π / 2 + φ) (c := -1) (by linarith)
    fun t ht => by
      simp only [hf]
      rw [hneg t (by linarith [ht.1]) (by linarith [ht.2]),
        hpos (t - φ) (by linarith [ht.1]) (by linarith [ht.2])]; ring
  obtain ⟨i4, e4⟩ := piece (f := f) (a := π / 2 + φ) (b := 3 * π / 2) (c := 1) (by linarith)
    fun t ht => by
      simp only [hf]
      rw [hneg t (by linarith [ht.1]) (by linarith [ht.2]),
        hneg (t - φ) (by linarith [ht.1]) (by linarith [ht.2])]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4,
    ← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, e3, e4]
  ring

/-- The integral over the radius. -/
lemma radius : ∫ r in Ioi (0 : ℝ), r * exp (-r ^ 2 / 2) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := 1 / 2) (by norm_num)
  have h2 : ∀ r : ℝ, (r : ℂ) * Complex.exp (-(1 / 2) * (r : ℂ) ^ 2) =
      ((r * exp (-r ^ 2 / 2) : ℝ) : ℂ) := by
    intro r; push_cast; congr 2; ring
  simp only [h2] at h
  have h3 : ((∫ r in Ioi (0 : ℝ), r * exp (-r ^ 2 / 2) : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal, h]; norm_num
  exact_mod_cast h3

/-- Step 2: polar coordinates. -/
lemma sectors {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) :
    ∫ p : ℝ × ℝ, phi p.1 * phi p.2 * (sg p.1 * sg (p.1 * cos φ + p.2 * sin φ)) =
      2 / π * arcsin (cos φ) := by
  have hc : (2 * π) ^ (-(1 : ℝ) / 2) * (2 * π) ^ (-(1 : ℝ) / 2) = (2 * π)⁻¹ := by
    rw [← rpow_add (by positivity), ← rpow_neg_one]; norm_num
  have hsg : ∀ r c : ℝ, 0 < r → sg (r * c) = sg c := by
    intro r c hr; simp only [sg, mul_nonneg_iff_of_pos_left hr]
  rw [← integral_comp_polarCoord_symm]
  calc _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (p.1 * exp (-p.1 ^ 2 / 2)) *
        ((2 * π)⁻¹ * (sg (cos p.2) * sg (cos (p.2 - φ)))) := by
        refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
        have hr : 0 < p.1 := hp.1
        simp only [polarCoord_symm_apply, smul_eq_mul, phi]
        rw [show p.1 * cos p.2 * cos φ + p.1 * sin p.2 * sin φ = p.1 * cos (p.2 - φ) by
          rw [cos_sub]; ring, hsg _ _ hr, hsg _ _ hr, ← hc]
        have he : exp (-p.1 ^ 2 / 2) =
            exp (-(p.1 * cos p.2) ^ 2 / 2) * exp (-(p.1 * sin p.2) ^ 2 / 2) := by
          rw [← exp_add]; congr 1
          linear_combination (p.1 ^ 2 / 2) * sin_sq_add_cos_sq p.2
        rw [he]; ring
    _ = (∫ r in Ioi (0 : ℝ), r * exp (-r ^ 2 / 2)) *
        ∫ τ in Ioo (-π) π, (2 * π)⁻¹ * (sg (cos τ) * sg (cos (τ - φ))) :=
        setIntegral_prod_mul (fun r : ℝ => r * exp (-r ^ 2 / 2))
          (fun τ : ℝ => (2 * π)⁻¹ * (sg (cos τ) * sg (cos (τ - φ)))) _ _
    _ = (2 * π)⁻¹ * ((2 * π - 2 * φ) - 2 * φ) := by
        rw [radius, one_mul, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [pi_pos]), angle h0 h1]
    _ = 2 / π * (π / 2 - φ) := by field_simp; ring
    _ = _ := by rw [arcsin_eq_pi_div_two_sub_arccos, arccos_cos h0.le h1.le]

/-- **ana.interpolation.gaussian-signs.proof** -/
theorem gaussianSigns (N : ℕ) (_hN : 1 ≤ N) :
    (∀ g, rho N g = (2 * π) ^ (-(N : ℝ) / 2) * exp (-‖g‖ ^ 2 / 2)) ∧ gamma N univ = 1 ∧
    ∀ u v : EuclideanSpace ℝ (Fin N), ‖u‖ = 1 → ‖v‖ = 1 →
      ∫ g, sg ⟪g, u⟫ * sg ⟪g, v⟫ ∂(gamma N) = 2 / π * arcsin ⟪u, v⟫ := by
  refine ⟨fun _ => rfl, gamma_mass N, fun u v hu hv => ?_⟩
  have hprob : IsProbabilityMeasure (gamma N) := ⟨gamma_mass N⟩
  -- `⟪u, v⟫ = cos φ` with `0 ≤ φ ≤ π`
  have hbound := abs_real_inner_le_norm u v
  rw [hu, hv, one_mul, abs_le] at hbound
  set φ := arccos ⟪u, v⟫ with hφ
  have hcos : cos φ = ⟪u, v⟫ := cos_arccos hbound.1 hbound.2
  rcases (arccos_nonneg ⟪u, v⟫).eq_or_lt with h0 | h0
  · -- `φ = 0`
    have huv : ⟪u, v⟫ = 1 := by rw [← hcos, hφ, ← h0, cos_zero]
    have : u = v := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hu hv).mp huv
    rw [huv, arcsin_one, ← this]
    have hs : ∀ t, sg t * sg t = 1 := fun t => by unfold sg; split_ifs <;> norm_num
    simp only [hs]
    rw [integral_const, probReal_univ]; field_simp; simp
  rcases (arccos_le_pi ⟪u, v⟫).eq_or_lt with h1 | h1
  · -- `φ = π`
    have huv : ⟪u, v⟫ = -1 := by rw [← hcos, hφ, h1, cos_pi]
    have : u = -v := by
      refine (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hu (by rwa [norm_neg])).mp ?_
      rw [inner_neg_right, huv]; norm_num
    have hvu : v = -u := by rw [this, neg_neg]
    rw [huv, arcsin_neg, arcsin_one, hvu]
    -- the hyperplane is a null set
    have hnull : ∀ᵐ g ∂(gamma N), ⟪g, u⟫ ≠ 0 := by
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.ker (innerₛₗ ℝ u)
      have hs : volume (S : Set (EuclideanSpace ℝ (Fin N))) = 0 := by
        refine Measure.addHaar_submodule _ S fun htop => ?_
        have : u ∈ S := htop ▸ Submodule.mem_top
        have h0 : ⟪u, u⟫ = 0 := LinearMap.mem_ker.mp this
        rw [inner_self_eq_zero] at h0
        simp [h0] at hu
      show volume {g | ⟪g, u⟫ ≠ 0}ᶜ = 0
      refine measure_mono_null (fun g hg => ?_) hs
      simp only [ne_eq, mem_compl_iff, not_not, mem_ofPred_eq] at hg
      exact LinearMap.mem_ker.mpr (by rw [← hg, real_inner_comm]; rfl)
    rw [integral_congr_ae (g := fun _ => (-1 : ℝ)) (hnull.mono fun g hg => ?_)]
    · rw [integral_const, probReal_univ]; field_simp; simp
    · simp only [inner_neg_right]
      rcases lt_or_gt_of_ne hg with h | h
      · rw [sg_neg h, sg_pos (by linarith)]; norm_num
      · rw [sg_pos h, sg_neg (by linarith)]; norm_num
  · -- the main case
    have hsin : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 h1
    set e₂ : EuclideanSpace ℝ (Fin N) := (sin φ)⁻¹ • (v - cos φ • u) with he₂
    have hv' : v = cos φ • u + sin φ • e₂ := by
      rw [he₂, smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]; abel
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    have hue : ⟪u, e₂⟫ = 0 := by
      rw [he₂, inner_smul_right, inner_sub_right, inner_smul_right, huu, hcos]; ring
    have hee : ‖e₂‖ = 1 := by
      have h2 : ⟪e₂, e₂⟫ = 1 := by
        have : ⟪v - cos φ • u, v - cos φ • u⟫ = sin φ ^ 2 := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, huu, hvv, real_inner_comm u v, ← hcos, sin_sq]
          simp; ring
        rw [he₂, inner_smul_left, inner_smul_right, this]
        simp; field_simp
      rw [real_inner_self_eq_norm_sq] at h2
      nlinarith [norm_nonneg e₂]
    have h := plane hu hee hue fun p => sg p.1 * sg (p.1 * cos φ + p.2 * sin φ)
    rw [sectors h0 h1, hcos] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    have : ⟪g, v⟫ = ⟪g, u⟫ * cos φ + ⟪g, e₂⟫ * sin φ := by
      conv_lhs => rw [hv']
      rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
    simp only [this]
    rw [hcos]

end Arche.Lessons.Interpolation.GaussianSigns
