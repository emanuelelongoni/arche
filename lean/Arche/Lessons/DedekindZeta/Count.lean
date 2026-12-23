import Arche.Lessons.DedekindZeta.LatticePoints
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic

/-! The number of ideals of bounded norm in one class and in all classes
(`nt.dedekind-zeta.count`). -/

namespace Arche.Lessons.DedekindZeta.Count

open MeasureTheory Filter Topology Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
  NumberField.Units.dirichletUnitTheorem Ideal

open scoped nonZeroDivisors Real

variable (K : Type*) [Field K] [NumberField K]

/-! ### Step 1. From a class to principal ideals -/

variable {K} in
/-- `I ↦ JI` is a bijection from the ideals of the class `C` with norm at most `x` to the
principal ideals inside of `J` with norm at most `x N(J)`. -/
theorem card_class {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰} (hJ : ClassGroup.mk0 J = C⁻¹)
    (x : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C ∧ (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} =
      Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧
        Submodule.IsPrincipal (I : Ideal (𝓞 K)) ∧
        (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x * absNorm (J : Ideal (𝓞 K))} := by
  have hN : (0 : ℝ) < absNorm (J : Ideal (𝓞 K)) := by
    exact_mod_cast absNorm_pos_of_nonZeroDivisors J
  have hnorm (I : (Ideal (𝓞 K))⁰) : (absNorm ((J * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℝ) ≤
      x * absNorm (J : Ideal (𝓞 K)) ↔ (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x := by
    rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_comm x, mul_le_mul_iff_right₀ hN]
  have hprin (I : (Ideal (𝓞 K))⁰) :
      Submodule.IsPrincipal ((J * I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ↔ ClassGroup.mk0 I = C := by
    rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
    change ClassGroup.mk0 (J * I) = 1 ↔ _
    rw [map_mul, hJ, inv_mul_eq_one, eq_comm]
  refine Nat.card_congr (Equiv.ofBijective
    (fun I ↦ ⟨J * I.1, ⟨I.1, rfl⟩, (hprin _).2 I.2.1, (hnorm _).2 I.2.2⟩) ⟨?_, ?_⟩)
  · intro I I' h
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  · rintro ⟨I, ⟨I', hI'⟩, h1, h2⟩
    have h0 : I' ∈ (Ideal (𝓞 K))⁰ := by
      refine mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.coe_ne_zero I ?_
      rw [hI', h, mul_zero]
    have e : I = J * ⟨I', h0⟩ := Subtype.ext hI'
    subst e
    exact ⟨⟨⟨I', h0⟩, (hprin _).1 h1, (hnorm _).1 h2⟩, rfl⟩

/-! ### Step 2. The cone `F` -/

variable {K} in
/-- Each principal ideal `(α) ≠ 0` has exactly `w` generators in the cone: the units `u` with
`u α ∈ F` form one coset of the group of the roots of unity. -/
theorem generators {α : K} (hα : α ≠ 0) :
    ∃ u₀ : (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, u • mixedEmbedding K α ∈ fundamentalCone K ↔
      u * u₀⁻¹ ∈ torsion K := by
  obtain ⟨u₀, h₀⟩ := exists_unit_smul_mem (x := mixedEmbedding K α) (by simpa using hα)
  refine ⟨u₀, fun u ↦ ?_⟩
  rw [← unit_smul_mem_iff_mem_torsion h₀, smul_smul, inv_mul_cancel_right]

/-! ### Step 3. The set `B` of the points of the cone with norm at most `1` -/

/-- `B` in the coordinates `t₀ ≤ 0`, `0 ≤ t_j < 1`. -/
theorem mem_box {y : mixedSpace K} : y ∈ normLeOne K ↔
    ∃ t ∈ paramSet K, expMapBasis t = normAtAllPlaces y := by
  rw [normLeOne_eq_preimage]; rfl

/-- `B` is bounded, because its logarithms are bounded from above. -/
theorem bounded : Bornology.IsBounded (normLeOne K) := by
  classical
  let D : InfinitePlace K → ℝ := fun w ↦
    Real.exp ((w.mult : ℝ)⁻¹ * ∑ i, |completeBasis K i w|)
  refine isBounded_iff_forall_norm_le.2 ⟨∑ w, D w, fun y hy ↦ ?_⟩
  obtain ⟨t, ht, hty⟩ := (mem_box K).1 hy
  rw [norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le _ _ fun w _ ↦ ?_
  refine le_trans ?_ (Finset.single_le_sum (f := D) (fun _ _ ↦ (Real.exp_pos _).le)
    (Finset.mem_univ w))
  have h1 : normAtPlace w y = expMapBasis t w := by rw [hty, normAtAllPlaces_apply]
  rw [h1, expMapBasis_apply, expMap_apply]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Basis.equivFun_symm_apply, Finset.sum_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : t i ∈ if i = w₀ then Set.Iic (0 : ℝ) else Set.Ico 0 1 := ht i (Set.mem_univ _)
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : i = w₀
  · subst h
    rw [ite_eq_left rfl] at hi
    refine le_trans ?_ (abs_nonneg _)
    refine mul_nonpos_of_nonpos_of_nonneg hi ?_
    rw [completeBasis_apply_of_eq]; positivity
  · rw [ite_eq_right h] at hi
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg hi.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hi.2.le

open scoped Classical in
/-- A null set of absolute values comes from a null set of points. -/
theorem null_preimage {S : Set (realSpace K)} (hS : MeasurableSet S) (h0 : volume S = 0) :
    volume ((normAtAllPlaces : mixedSpace K → realSpace K) ⁻¹' S) = 0 := by
  rw [volume_eq_two_pow_mul_two_pi_pow_mul_integral Set.preimage_image_preimage
    (hS.preimage (continuous_normAtAllPlaces K).measurable)]
  have : volume (normAtAllPlaces '' ((normAtAllPlaces : mixedSpace K → realSpace K) ⁻¹' S)) = 0 :=
    measure_mono_null (Set.image_preimage_subset _ _) h0
  rw [setLIntegral_measure_zero _ _ this, mul_zero]

/-- A boundary point of `B` has a coordinate `0`, or its parameter is a boundary point of the
box `t₀ ≤ 0`, `0 ≤ t_j < 1`. -/
theorem frontier_subset : frontier (normLeOne K) ⊆
    (⋃ w, normAtAllPlaces ⁻¹' {x : realSpace K | x w = 0}) ∪
      normAtAllPlaces ⁻¹' (expMapBasis '' frontier (paramSet K)) := by
  intro y hy
  by_cases h0 : ∃ w, normAtAllPlaces y w = 0
  · exact Or.inl (Set.mem_iUnion.2 h0)
  right
  push Not at h0
  have hpos (w) : 0 < normAtAllPlaces y w := (normAtAllPlaces_nonneg y w).lt_of_ne (h0 w).symm
  have htarget : (expMapBasis (K := K)).target = {x | ∀ w, 0 < x w} := by
    ext x; simp [expMapBasis, expMap_target]
  have hyt : normAtAllPlaces y ∈ (expMapBasis (K := K)).target := by rw [htarget]; exact hpos
  let T : mixedSpace K → realSpace K := fun z ↦ expMapBasis.symm (normAtAllPlaces z)
  have hT : ContinuousAt T y :=
    ContinuousAt.comp (f := normAtAllPlaces) (g := expMapBasis.symm)
      (expMapBasis.continuousAt_symm hyt) (continuous_normAtAllPlaces K).continuousAt
  have hev : ∀ᶠ z in 𝓝 y, (z ∈ normLeOne K ↔ T z ∈ paramSet K) := by
    have : ∀ᶠ z in 𝓝 y, normAtAllPlaces z ∈ (expMapBasis (K := K)).target :=
      (continuous_normAtAllPlaces K).continuousAt.eventually
        (expMapBasis.open_target.mem_nhds hyt)
    filter_upwards [this] with z hz
    rw [mem_box]
    constructor
    · rintro ⟨t, ht, h⟩
      have : T z = t := by
        change expMapBasis.symm (normAtAllPlaces z) = t
        rw [← h, expMapBasis.left_inv (by simp [expMapBasis_source])]
      rwa [this]
    · exact fun h ↦ ⟨T z, h, expMapBasis.right_inv hz⟩
  refine ⟨T y, ⟨?_, ?_⟩, expMapBasis.right_inv hyt⟩
  · by_contra h
    have h1 : ∀ᶠ z in 𝓝 y, T z ∈ (closure (paramSet K))ᶜ :=
      hT.eventually (isClosed_closure.isOpen_compl.mem_nhds h)
    have h2 : ∀ᶠ z in 𝓝 y, z ∉ normLeOne K := by
      filter_upwards [hev, h1] with z hz hz' hmem
      exact hz' (subset_closure (hz.1 hmem))
    exact (mem_closure_iff_frequently.1 hy.1) h2
  · intro h
    have h1 : ∀ᶠ z in 𝓝 y, T z ∈ interior (paramSet K) :=
      hT.eventually (isOpen_interior.mem_nhds h)
    refine hy.2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [hev, h1] with z hz hz'
    exact hz.2 (interior_subset hz')

open scoped Classical in
/-- The boundary of `B` has measure `0`. -/
theorem null_frontier : volume (frontier (normLeOne K)) = 0 := by
  refine measure_mono_null (frontier_subset K) (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun w ↦ null_preimage K ?_ ?_
    · exact measurableSet_eq_fun (measurable_pi_apply w) measurable_const
    · exact Measure.pi_hyperplane _ w 0
  · have h0 : volume (frontier (paramSet K)) = 0 :=
      (ae_eq_set.1 (closure_paramSet_ae_interior K)).1
    refine null_preimage K ?_ ?_
    · exact isClosed_frontier.measurableSet.image_of_continuousOn_injOn
        (continuous_expMapBasis K).continuousOn (injective_expMapBasis K).injOn
    · have h1 := setLIntegral_expMapBasis_image (K := K)
        (isClosed_frontier (s := paramSet K)).measurableSet (f := fun _ ↦ 1) measurable_const
      rwa [setLIntegral_one, setLIntegral_measure_zero _ _ h0, mul_zero] at h1

open scoped Classical in
/-- The volume of `B` is `2^{r₁} π^{r₂} R`. The first equation is the passage to absolute values
(two signs, one angle), the second the substitution `u = e ln ρ = A t` with
`|det A| = n R`, the last the integral of `e^{n t₀}`. -/
theorem volume_box : volume.real (normLeOne K) =
    2 ^ nrRealPlaces K * π ^ nrComplexPlaces K * regulator K := by
  have hsat : normAtAllPlaces ⁻¹' (normAtAllPlaces '' (normLeOne K)) = normLeOne K :=
    (normLeOne_eq_preimage_image K).symm
  have h1 : volume (normLeOne K) =
      2 ^ nrRealPlaces K * ENNReal.ofReal (2 * π) ^ nrComplexPlaces K *
        ∫⁻ ρ in expMapBasis '' paramSet K, ∏ w : {w // IsComplex w}, ENNReal.ofReal (ρ w.val) := by
    rw [volume_eq_two_pow_mul_two_pi_pow_mul_integral hsat (measurableSet_normLeOne K),
      normAtAllPlaces_normLeOne_eq_image]
  have h2 : ∫⁻ ρ in expMapBasis '' paramSet K,
      ∏ w : {w // IsComplex w}, ENNReal.ofReal (ρ w.val) =
      2⁻¹ ^ nrComplexPlaces K * ENNReal.ofReal (regulator K) * (finrank ℚ K) *
        ∫⁻ t in paramSet K, ENNReal.ofReal (Real.exp (t w₀ * finrank ℚ K)) := by
    rw [setLIntegral_expMapBasis_image (measurableSet_paramSet K) (by fun_prop)]
    congr 1
    refine lintegral_congr fun t ↦ ?_
    have hne : ∏ w : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (expMapBasis t w.val)
        ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ ↦
      (ENNReal.ofReal_pos.2 (expMapBasis_pos t w.val)).ne'
    have htop : ∏ w : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal (expMapBasis t w.val)
        ≠ ⊤ := ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
    exact ENNReal.inv_mul_cancel_right hne htop
  have hn : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [measureReal_def, h1, h2, setLIntegral_paramSet_exp K finrank_pos]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (regulator_pos K).le,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π)]
  rw [mul_pow, inv_pow]
  field_simp

/-! ### Step 4. The theorem -/

/-- `φ(J) ∩ tB` are the points of `φ(J)` in the cone with norm at most `tⁿ`. -/
theorem card_dilate (J : (Ideal (𝓞 K))⁰) {t : ℝ} (ht : 0 < t) :
    Nat.card {x : mixedSpace K | x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) ∧
      ∃ y ∈ normLeOne K, x = t • y} =
    Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ finrank ℚ K} := by
  have key (y : mixedSpace K) : (y ∈ fundamentalCone K ∧
      mixedEmbedding.norm y ≤ t ^ finrank ℚ K) ↔ ∃ z ∈ normLeOne K, y = t • z := by
    have hp : (0 : ℝ) < t ^ finrank ℚ K := pow_pos ht _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨t⁻¹ • y, ⟨smul_mem_of_mem h1 (inv_ne_zero ht.ne'), ?_⟩,
        (smul_inv_smul₀ ht.ne' y).symm⟩
      change mixedEmbedding.norm (t⁻¹ • y) ≤ 1
      rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.2 ht), inv_pow, inv_mul_le_iff₀ hp,
        mul_one]
      exact h2
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      refine ⟨smul_mem_of_mem h1 ht.ne', ?_⟩
      rw [mixedEmbedding.norm_smul, abs_of_pos ht]
      exact mul_le_of_le_one_right hp.le h2
  refine Nat.card_congr (Equiv.ofBijective
    (fun x ↦ ⟨⟨x.1, ((key _).2 x.2.2).1, x.2.1⟩, ((key _).2 x.2.2).2⟩) ⟨?_, ?_⟩)
  · intro x y h
    exact Subtype.ext (congrArg (fun a ↦ (a.1 : mixedSpace K)) h)
  · rintro ⟨⟨x, h1, h2⟩, h3⟩
    exact ⟨⟨x, h2, (key _).1 ⟨h1, h3⟩⟩, rfl⟩

open scoped Classical in
/-- The points of `φ(J)` in the cone. -/
theorem cone_points (J : (Ideal (𝓞 K))⁰) :
    Tendsto (fun t : ℝ ↦ (Nat.card {a : idealSet K J //
      mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ finrank ℚ K} : ℝ) / t ^ finrank ℚ K) atTop
      (𝓝 (2 ^ nrRealPlaces K * π ^ nrComplexPlaces K * regulator K /
        (absNorm (J : Ideal (𝓞 K)) * 2⁻¹ ^ nrComplexPlaces K * √|(discr K : ℝ)|))) := by
  have h := LatticePoints.latticePoints
    (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) volume (bounded K)
    (measurableSet_normLeOne K) (null_frontier K)
  rw [volume_box, covolume_idealLattice, mixedEmbedding.finrank] at h
  simp only [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast] at h
  refine (h.congr' ?_).trans_eq ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [card_dilate K J ht]
  · simp

/-- Part (a). -/
theorem one_class (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ ↦ (Nat.card {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) / x) atTop
      (𝓝 (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K /
        (torsionOrder K * √|(discr K : ℝ)|))) := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  have hN : (0 : ℝ) < absNorm (J : Ideal (𝓞 K)) := by
    exact_mod_cast absNorm_pos_of_nonZeroDivisors J
  have hw : (torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (torsionOrder_ne_zero K)
  have hn : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  -- `t = (x N(J))^{1/n}`
  have ht : Tendsto (fun x : ℝ ↦ (x * absNorm (J : Ideal (𝓞 K))) ^ ((finrank ℚ K : ℝ)⁻¹)) atTop
      atTop := (tendsto_rpow_atTop (by positivity)).comp (tendsto_id.atTop_mul_const hN)
  have h := ((cone_points K J).comp ht).mul_const
    ((absNorm (J : Ideal (𝓞 K)) : ℝ) / torsionOrder K)
  have hd : √|(discr K : ℝ)| ≠ 0 :=
    (Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K)))).ne'
  refine (h.congr' ?_).trans_eq ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hp : ((x * absNorm (J : Ideal (𝓞 K))) ^ ((finrank ℚ K : ℝ)⁻¹)) ^ finrank ℚ K =
        x * absNorm (J : Ideal (𝓞 K)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hn, Real.rpow_one]
    simp only [Function.comp_apply]
    rw [hp, ← card_isPrincipal_dvd_norm_le, ← card_class hJ, Nat.cast_mul]
    field_simp
  · congr 1
    rw [inv_pow, mul_pow]
    field_simp

/-- `nt.dedekind-zeta.count.proof`, both parts. The ideals are the nonzero ideals of `𝓞 K`. -/
theorem count :
    (∀ C : ClassGroup (𝓞 K),
      Tendsto (fun x : ℝ ↦ (Nat.card {I : (Ideal (𝓞 K))⁰ //
          ClassGroup.mk0 I = C ∧ (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) / x) atTop
        (𝓝 (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K /
          (torsionOrder K * √|(discr K : ℝ)|)))) ∧
    Tendsto (fun x : ℝ ↦ (Nat.card {I : (Ideal (𝓞 K))⁰ //
        (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) / x) atTop
      (𝓝 (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * classNumber K * regulator K /
        (torsionOrder K * √|(discr K : ℝ)|))) := by
  classical
  refine ⟨one_class K, ?_⟩
  refine ((tendsto_finsetSum Finset.univ fun C _ ↦ one_class K C).congr' ?_).trans_eq ?_
  · filter_upwards [eventually_ge_atTop 0] with x hx
    have hfin (C : ClassGroup (𝓞 K)) : Finite {I : (Ideal (𝓞 K))⁰ //
        ClassGroup.mk0 I = C ∧ (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := by
      have : Finite {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ ⌊x⌋₊} :=
        Ring.HasFiniteQuotients.finite_absNorm_le₀ ⌊x⌋₊
      exact Finite.of_injective (β := {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ ⌊x⌋₊})
        (fun I ↦ ⟨I.1, Nat.le_floor I.2.2⟩) fun I I' h ↦ Subtype.ext (congrArg (·.1) h)
    rw [← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum, ← Nat.card_sigma]
    congr 1
    exact Nat.card_congr ⟨fun s ↦ ⟨s.2.1, s.2.2.2⟩, fun I ↦ ⟨ClassGroup.mk0 I.1, I.1, rfl, I.2⟩,
      by rintro ⟨_, I, rfl, h⟩; rfl, fun _ ↦ rfl⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, classNumber]
    congr 1
    ring

end Arche.Lessons.DedekindZeta.Count
