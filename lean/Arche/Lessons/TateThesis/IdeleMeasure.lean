import Arche.Lessons.TateThesis.Transform
import Arche.Lessons.TateThesis.FiniteIdeles
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Normed.Ring.Units

/-!
# The measure on the ideles and on the ideles of absolute value one

Steps 1 and 2 of nt.tate.measure.proof. The idele group is the product of the groups `K_∞^×` and
`J_f`. The variable `t > 0` is written as `t = e^r`, so that `dt / t` is the measure `dr`.
-/

open Set Filter Topology MeasureTheory IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped Classical RestrictedProduct NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ClassNumber Arche.Lessons.TateThesis.Shared
open Arche.Lessons.TateThesis.Finite Arche.Lessons.TateThesis.Infinite
open Arche.Lessons.TateThesis.Transform Arche.Lessons.TateThesis.FiniteIdeles
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.IdeleMeasure

variable {K : Type*} [Field K] [NumberField K]

/-- The group `K_∞^×`. -/
abbrev Ei (K : Type*) [Field K] [NumberField K] := (mixedSpace K)ˣ

lemma isOpenEmbedding_val : IsOpenEmbedding (Units.val : Ei K → mixedSpace K) :=
  Units.isOpenEmbedding_val

instance : BorelSpace (Ei K) := ⟨by
  rw [Units.instMeasurableSpace, BorelSpace.measurable_eq (α := mixedSpace K)]
  exact borel_comap.symm.trans
    (congrArg (fun t => @borel (Ei K) t) isOpenEmbedding_val.eq_induced.symm)⟩

instance : SecondCountableTopology (Ei K) := isOpenEmbedding_val.isEmbedding.secondCountableTopology

instance : LocallyCompactSpace (Ei K) := isOpenEmbedding_val.locallyCompactSpace

/-- The absolute value on `K_∞^×`. -/
def nE : Ei K →* ℝ := (mixedEmbedding.norm : mixedSpace K →*₀ ℝ).toMonoidHom.comp (Units.coeHom _)

lemma nE_apply (c : Ei K) : nE c = mixedEmbedding.norm c.1 := rfl

lemma nE_pos (c : Ei K) : 0 < nE c := norm_unit_pos c

lemma continuous_nE : Continuous (nE : Ei K →* ℝ) :=
  (mixedEmbedding.continuous_norm K).comp Units.continuous_val

/-- The measure `d^× x`: the product of the measures `dx / |x|` for the real places and
`2 du dv / (u² + v²)` for the complex ones. -/
def muE (K : Type*) [Field K] [NumberField K] : Measure (Ei K) :=
  ((mu K).withDensity fun x => ENNReal.ofReal (mixedEmbedding.norm x)⁻¹).comap Units.val

lemma measurable_dens : Measurable fun x : mixedSpace K => ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ :=
  ((mixedEmbedding.continuous_norm K).measurable.inv).ennreal_ofReal

lemma measurable_val : MeasurableEmbedding (Units.val : Ei K → mixedSpace K) :=
  isOpenEmbedding_val.measurableEmbedding

lemma isUnit_of_norm_ne_zero {x : mixedSpace K} (h : mixedEmbedding.norm x ≠ 0) : IsUnit x := by
  have h' := (mixedEmbedding.norm_ne_zero_iff).1 h
  rw [Prod.isUnit_iff, Pi.isUnit_iff, Pi.isUnit_iff]
  refine ⟨fun v => isUnit_iff_ne_zero.2 fun h0 => h' v.1 ?_,
    fun v => isUnit_iff_ne_zero.2 fun h0 => h' v.1 ?_⟩
  · rw [normAtPlace_apply_of_isReal v.2, h0, norm_zero]
  · rw [normAtPlace_apply_of_isComplex v.2, h0, norm_zero]

/-- Integrals over `K_∞^×` as integrals over `K_∞`. -/
lemma lintegral_muE (F : mixedSpace K → ENNReal) (hF : Measurable F) :
    ∫⁻ c, F c.1 ∂muE K = ∫⁻ x, F x * ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ ∂mu K := by
  have h1 := measurable_val.lintegral_map (μ := muE K) F
  rw [← h1, muE, measurable_val.map_comap, ← lintegral_indicator measurable_val.measurableSet_range,
    lintegral_withDensity_eq_lintegral_mul _ measurable_dens
      (hF.indicator measurable_val.measurableSet_range)]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, mul_comm]
  by_cases hx : x ∈ range (Units.val : Ei K → mixedSpace K)
  · rw [indicator_of_mem hx]
  · have : mixedEmbedding.norm x = 0 := by
      by_contra h; exact hx (isUnit_of_norm_ne_zero h)
    rw [this]; simp

/-- Step 1. The measure `d^× x` is invariant, since multiplication by `c` multiplies `dx` by
`|c|`. -/
lemma map_muE (c : Ei K) : (muE K).map (c * ·) = muE K := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (measurable_const_mul c)]
  -- extend `F` to `K_∞`
  obtain ⟨F', hF', rfl⟩ : ∃ F' : mixedSpace K → ENNReal, Measurable F' ∧ F = fun c => F' c.1 := by
    refine ⟨Function.extend Units.val F 0, measurable_val.measurable_extend hF measurable_zero, ?_⟩
    funext x
    exact (measurable_val.injective.extend_apply _ _ _).symm
  have h1 : Measurable fun x => F' (c.1 * x) := hF'.comp (measurable_const_mul c.1)
  have h2 := lintegral_muE (fun x => F' (c.1 * x)) h1
  have h3 : ∫⁻ x, F' (c.1 * x) * ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ ∂mu K =
      ∫⁻ x, (fun y => F' y * (ENNReal.ofReal (nE c) *
        ENNReal.ofReal (mixedEmbedding.norm y)⁻¹)) (mulE c x) ∂mu K := by
    refine lintegral_congr fun x => ?_
    rw [mulE_apply]
    beta_reduce
    rw [map_mul, ← ENNReal.ofReal_mul (nE_pos c).le, mul_inv, ← mul_assoc (nE c),
      nE_apply, mul_inv_cancel₀ (norm_unit_pos c).ne', one_mul]
  have h4 : Measurable fun y => F' y * (ENNReal.ofReal (nE c) *
      ENNReal.ofReal (mixedEmbedding.norm y)⁻¹) := hF'.mul (measurable_const.mul measurable_dens)
  refine (h2.trans h3).trans ?_
  rw [← lintegral_map h4 (mulE c).continuous.measurable, map_mulE, lintegral_smul_measure,
    lintegral_muE F' hF']
  simp only [mul_left_comm _ (ENNReal.ofReal (nE c))]
  have h5 : Measurable fun y => F' y * ENNReal.ofReal (mixedEmbedding.norm y)⁻¹ :=
    hF'.mul measurable_dens
  rw [lintegral_const_mul _ h5, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (norm_unit_pos c).le), nE_apply,
    inv_mul_cancel₀ (norm_unit_pos c).ne', ENNReal.ofReal_one, one_mul]

instance : (muE K).IsMulLeftInvariant := ⟨map_muE⟩

lemma muE_apply (A : Set (Ei K)) (hA : MeasurableSet A) :
    muE K A = ∫⁻ x in Units.val '' A, ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ ∂mu K := by
  rw [muE, measurable_val.comap_apply, withDensity_apply _ (measurable_val.measurableSet_image.2 hA)]

instance : IsFiniteMeasureOnCompacts (muE K) := ⟨fun {C} hC => by
  have hC' := hC.image Units.continuous_val
  rw [muE_apply C hC.measurableSet]
  obtain ⟨M, hM⟩ := (hC.image_of_continuousOn
    ((continuous_nE.inv₀ fun c => (nE_pos c).ne').continuousOn (s := C))).bddAbove
  refine (setLIntegral_mono_ae' (g := fun _ => ENNReal.ofReal M) hC'.measurableSet
    (Eventually.of_forall ?_)).trans_lt ?_
  · rintro _ ⟨c, hc, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hM ⟨c, hc, rfl⟩)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC'.measure_lt_top⟩

instance : (muE K).IsHaarMeasure := by
  -- a compact neighbourhood of `1` has a positive measure
  obtain ⟨C, hC, h1⟩ := exists_compact_mem_nhds (1 : Ei K)
  have hC' := hC.image Units.continuous_val
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior _ C hC
    ⟨1, mem_interior_iff_mem_nhds.2 h1⟩ (fun h0 => ?_) hC.measure_lt_top.ne
  rw [muE_apply C hC.measurableSet, setLIntegral_eq_zero_iff hC'.measurableSet measurable_dens] at h0
  have h2 : mu K (Units.val '' C) = 0 := by
    refine measure_mono_null (fun x hx => ?_) h0
    obtain ⟨c, hc, rfl⟩ := hx
    exact fun h => (ENNReal.ofReal_pos.2 (inv_pos.2 (norm_unit_pos c))).ne' (h ⟨c, hc, rfl⟩)
  have h3 : Units.val '' C ∈ 𝓝 ((1 : Ei K).1) := isOpenEmbedding_val.image_mem_nhds.2 h1
  exact (Measure.measure_pos_of_mem_nhds (mu K) h3).ne' h2

/-! ### Step 1. The idele group as a product -/

instance : MeasurableSpace 𝔸[K]ˣ := borel _
instance : BorelSpace 𝔸[K]ˣ := ⟨rfl⟩

lemma continuous_inf_symm : Continuous (inf (K := K)).symm := by
  refine continuous_pi fun v => ?_
  by_cases h : v.IsReal
  · refine ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal h).isEmbedding
      |>.continuous_iff).2 ?_
    have : (InfinitePlace.Completion.extensionEmbeddingOfIsReal h) ∘
        (fun x => (inf (K := K)).symm x v) = fun x => x.1 ⟨v, h⟩ :=
      funext fun x => congrArg (fun y : mixedSpace K => y.1 ⟨v, h⟩) (inf.apply_symm_apply x)
    rw [this]
    exact (continuous_apply _).comp continuous_fst
  · have h' := InfinitePlace.not_isReal_iff_isComplex.1 h
    refine ((InfinitePlace.Completion.isometry_extensionEmbedding v).isEmbedding
      |>.continuous_iff).2 ?_
    have : (InfinitePlace.Completion.extensionEmbedding v) ∘
        (fun x => (inf (K := K)).symm x v) = fun x => x.2 ⟨v, h'⟩ :=
      funext fun x => congrArg (fun y : mixedSpace K => y.2 ⟨v, h'⟩) (inf.apply_symm_apply x)
    rw [this]
    exact (continuous_apply _).comp continuous_snd

/-- The finite part of an idele. -/
def finU (a : 𝔸[K]ˣ) : Jf K :=
  ⟨a.1.2, a⁻¹.1.2, congrArg Prod.snd a.mul_inv, congrArg Prod.snd a.inv_mul⟩

/-- The idele with the given infinite and finite part. -/
def join (c : Ei K) (b : Jf K) : 𝔸[K]ˣ where
  val := mk c.1 b.1
  inv := mk c⁻¹.1 b⁻¹.1
  val_inv := Prod.ext ((map_mul inf.symm _ _).symm.trans (by rw [c.mul_inv, map_one]; rfl)) b.mul_inv
  inv_val := Prod.ext ((map_mul inf.symm _ _).symm.trans (by rw [c.inv_mul, map_one]; rfl)) b.inv_mul

/-- `J = K_∞^× × J_f`. -/
def split (K : Type*) [Field K] [NumberField K] : 𝔸[K]ˣ ≃ₜ* Ei K × Jf K where
  toFun a := (infU a, finU a)
  invFun p := join p.1 p.2
  left_inv a := Units.ext (mk_eta a.1)
  right_inv p := Prod.ext (Units.ext (inf_mk' p.1.1 p.2.1)) (Units.ext rfl)
  map_mul' a b := Prod.ext (Units.ext (map_mul inf _ _)) (Units.ext rfl)
  continuous_toFun := by
    refine (Units.continuous_iff.2 ⟨?_, ?_⟩).prodMk (Units.continuous_iff.2 ⟨?_, ?_⟩)
    · exact continuous_inf'.comp (continuous_fst.comp Units.continuous_val)
    · exact continuous_inf'.comp (continuous_fst.comp Units.continuous_coe_inv)
    · exact continuous_snd.comp Units.continuous_val
    · exact continuous_snd.comp Units.continuous_coe_inv
  continuous_invFun := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (continuous_inf_symm.comp (Units.continuous_val.comp continuous_fst)).prodMk
        (Units.continuous_val.comp continuous_snd)
    · exact (continuous_inf_symm.comp (Units.continuous_coe_inv.comp continuous_fst)).prodMk
        (Units.continuous_coe_inv.comp continuous_snd)

/-- The absolute value on `J_f`. -/
def nF : Jf K →* ℝ := ideleAbs.comp ((split K).symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr _ _))

lemma nF_apply (b : Jf K) : nF b = ∏ᶠ v : FinPlace K, ‖b.1 v‖ := by
  change ideleAbs (join 1 b) = _
  rw [ideleAbs_eq]
  have : infU (join 1 b) = (1 : Ei K) := Units.ext (inf_mk' _ _)
  rw [this, Units.val_one, map_one, one_mul]
  rfl

lemma ideleAbs_split (a : 𝔸[K]ˣ) : ideleAbs a = nE (infU a) * nF (finU a) := by
  rw [ideleAbs_eq, nF_apply]; rfl

lemma ideleAbs_join (c : Ei K) (b : Jf K) : ideleAbs (join c b) = nE c * nF b := by
  rw [ideleAbs_split]
  congr 2
  · exact Units.ext (inf_mk' _ _)

lemma nF_pos (b : Jf K) : 0 < nF b := ideleAbs_pos _

lemma continuous_nF : Continuous (nF : Jf K →* ℝ) :=
  continuous_ideleAbs.comp ((split K).symm.continuous.comp (continuous_const.prodMk continuous_id))

instance : LocallyCompactSpace (Jf K) := by
  have h : (U K : Set (Jf K)) ∈ 𝓝 (1 : Jf K) := isOpen_U.mem_nhds (one_mem _)
  exact isCompact_U.locallyCompactSpace_of_mem_nhds_of_group h

instance : (muF K).IsHaarMeasure := by
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior _ (U K : Set (Jf K)) isCompact_U
    ⟨1, mem_interior_iff_mem_nhds.2 (isOpen_U.mem_nhds (one_mem _))⟩ ?_ ?_
  · rw [muF_U]; exact one_ne_zero
  · rw [muF_U]; exact ENNReal.one_ne_top

/-- Step 1. The invariant measure `d^× a` on `J`: the product measure. -/
def muJ (K : Type*) [Field K] [NumberField K] : Measure 𝔸[K]ˣ :=
  ((muE K).prod (muF K)).map (split K).symm

instance : (muJ K).IsHaarMeasure := (split K).symm.isHaarMeasure_map _

/-! ### Step 2. Splitting off the absolute value -/

/-- The degree of the field. -/
abbrev deg (K : Type*) [Field K] [NumberField K] : ℕ := Module.finrank ℚ K

/-- The element `ι(e^r)` of `K_∞^×`: all components are `e^{r/n}`. -/
def iE (r : ℝ) : Ei K where
  val := Real.exp (r / deg K) • 1
  inv := Real.exp (-(r / deg K)) • 1
  val_inv := by rw [smul_mul_smul_comm, ← Real.exp_add]; simp
  inv_val := by rw [smul_mul_smul_comm, ← Real.exp_add]; simp

lemma iE_add (r s : ℝ) : (iE (r + s) : Ei K) = iE r * iE s := by
  apply Units.ext
  simp only [iE, Units.val_mul]
  rw [smul_mul_smul_comm, ← Real.exp_add, one_mul, add_div]

lemma iE_zero : (iE 0 : Ei K) = 1 := Units.ext (by simp [iE])

lemma iE_neg (r : ℝ) : (iE (-r) : Ei K) = (iE r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← iE_add, neg_add_cancel, iE_zero])

/-- `|ι(t)| = t`. -/
lemma nE_iE (r : ℝ) : nE (iE r : Ei K) = Real.exp r := by
  have hn : (deg K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [nE_apply]
  change mixedEmbedding.norm (Real.exp (r / deg K) • 1) = _
  rw [mixedEmbedding.norm_smul, map_one, mul_one, abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul,
    mul_div_cancel₀ _ hn]

lemma continuous_iE : Continuous (iE : ℝ → Ei K) :=
  Units.continuous_iff.2 ⟨by
    change Continuous fun r : ℝ => Real.exp (r / deg K) • (1 : mixedSpace K); fun_prop, by
    change Continuous fun r : ℝ => Real.exp (-(r / deg K)) • (1 : mixedSpace K); fun_prop⟩

/-- The group `K_∞^1` of the elements of `K_∞^×` with `|x| = 1`. -/
def E1 (K : Type*) [Field K] [NumberField K] : Subgroup (Ei K) := (nE (K := K)).ker

lemma mem_E1 {c : Ei K} : c ∈ E1 K ↔ nE c = 1 := Iff.rfl

lemma isClosed_E1 : IsClosed (E1 K : Set (Ei K)) := isClosed_singleton.preimage continuous_nE

instance : LocallyCompactSpace (E1 K) := isClosed_E1.isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The part of `a` in `K_∞^1`. -/
def part (a : Ei K) : E1 K := ⟨a * iE (-Real.log (nE a)), by
  rw [mem_E1, map_mul, nE_iE, Real.exp_neg, Real.exp_log (nE_pos a), mul_inv_cancel₀ (nE_pos a).ne']⟩

lemma part_mul (a : Ei K) : (part a).1 * iE (Real.log (nE a)) = a := by
  rw [part, mul_assoc, ← iE_add, neg_add_cancel, iE_zero, mul_one]

lemma continuous_log_nE : Continuous fun a : Ei K => Real.log (nE a) :=
  continuous_nE.log fun a => (nE_pos a).ne'

/-- Every element of `K_∞^×` is `c ι(t)` with exactly one `c` with `|c| = 1` and one `t > 0`. -/
def splitE (K : Type*) [Field K] [NumberField K] : E1 K × Multiplicative ℝ ≃ₜ* Ei K where
  toFun p := p.1.1 * iE p.2.toAdd
  invFun a := (part a, Multiplicative.ofAdd (Real.log (nE a)))
  left_inv p := by
    have h : nE (p.1.1 * iE p.2.toAdd) = Real.exp p.2.toAdd := by
      rw [map_mul, mem_E1.1 p.1.2, one_mul, nE_iE]
    refine Prod.ext (Subtype.ext ?_) ?_
    · change p.1.1 * iE p.2.toAdd * iE (-Real.log (nE (p.1.1 * iE p.2.toAdd))) = p.1.1
      rw [h, Real.log_exp, mul_assoc, ← iE_add, add_neg_cancel, iE_zero, mul_one]
    · change Multiplicative.ofAdd (Real.log (nE (p.1.1 * iE p.2.toAdd))) = p.2
      rw [h, Real.log_exp]; rfl
  right_inv a := part_mul a
  map_mul' p q := by
    change p.1.1 * q.1.1 * iE (p.2.toAdd + q.2.toAdd) = _
    rw [iE_add, mul_mul_mul_comm]
  continuous_toFun := (continuous_subtypeVal.comp continuous_fst).mul
    (continuous_iE.comp (continuous_toAdd.comp continuous_snd))
  continuous_invFun := ((continuous_id.mul (continuous_iE.comp continuous_log_nE.neg)).subtype_mk _).prodMk
    (continuous_ofAdd.comp continuous_log_nE)

instance : SecondCountableTopology (E1 K) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance : SecondCountableTopology (Multiplicative ℝ) :=
  inferInstanceAs (SecondCountableTopology ℝ)

/-- The measure `dt / t = dr` on the group of the `t = e^r`. -/
def lam : Measure (Multiplicative ℝ) := (volume : Measure ℝ).map Multiplicative.ofAdd

instance : lam.IsMulLeftInvariant := ⟨fun g => by
  have h1 : Measurable (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) := measurable_ofAdd
  rw [lam, Measure.map_map (measurable_const_mul g) h1]
  conv_rhs => rw [← map_add_left_eq_self (volume : Measure ℝ) g.toAdd]
  rw [Measure.map_map h1 (measurable_const_add _)]
  rfl⟩

lemma lam_apply {A : Set (Multiplicative ℝ)} (hA : MeasurableSet A) :
    lam A = volume (Multiplicative.ofAdd ⁻¹' A) := Measure.map_apply measurable_ofAdd hA

instance : lam.IsHaarMeasure := by
  have c : IsCompact (Multiplicative.toAdd ⁻¹' Icc (0 : ℝ) 1) :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  have e : lam (Multiplicative.toAdd ⁻¹' Icc (0 : ℝ) 1) = 1 := by
    rw [lam_apply c.measurableSet]
    change volume (Icc (0 : ℝ) 1) = 1
    simp
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior _ _ c
    ⟨Multiplicative.ofAdd (1 / 2), ?_⟩ (by rw [e]; exact one_ne_zero)
    (by rw [e]; exact ENNReal.one_ne_top)
  refine mem_interior.2 ⟨Multiplicative.toAdd ⁻¹' Ioo (0 : ℝ) 1, preimage_mono Ioo_subset_Icc_self,
    isOpen_Ioo.preimage continuous_toAdd, ?_⟩
  change (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
  norm_num

/-- Step 2. There is an invariant measure `dc` on `K_∞^1` with `d^× x = dc du / u`. -/
theorem exists_dc (K : Type*) [Field K] [NumberField K] : ∃ dc : Measure (E1 K), dc.IsHaarMeasure ∧
    (dc.prod (volume : Measure ℝ)).map (fun p => p.1.1 * iE p.2) = muE K := by
  let η : Measure (E1 K) := Measure.haar
  let ν : Measure (E1 K × Multiplicative ℝ) := (muE K).map (splitE K).symm
  have hν : ν.IsHaarMeasure := (splitE K).symm.isHaarMeasure_map _
  let k := Measure.haarScalarFactor ν (η.prod lam)
  have h1 : ν = k • η.prod lam := Measure.isMulLeftInvariant_eq_smul _ _
  have hk : k ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  have hf : Measurable fun p : E1 K × ℝ => p.1.1 * iE p.2 :=
    ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_iE.comp continuous_snd)).measurable
  refine ⟨k • η, Measure.IsHaarMeasure.nnreal_smul η hk, ?_⟩
  have h2 : (k • η).prod lam = ν := by
    rw [h1]; exact Measure.prod_smul_left (μ := η) (ν := lam) (c := (k : ENNReal))
  have h3 : ((k • η).prod (volume : Measure ℝ)).map (Prod.map id Multiplicative.ofAdd) = ν := by
    rw [← h2, lam, ← Measure.map_prod_map _ _ measurable_id measurable_ofAdd, Measure.map_id]
  have e1 : Measurable fun p => splitE K p := (splitE K).continuous.measurable
  have e2 : Measurable fun p => (splitE K).symm p := (splitE K).symm.continuous.measurable
  have h4 : ν.map (fun p => splitE K p) = muE K := by
    refine (Measure.map_map e1 e2).trans ?_
    convert Measure.map_id
    ext1 x; exact (splitE K).apply_symm_apply x
  rw [← h4, ← h3, Measure.map_map e1 (measurable_id.prodMap measurable_ofAdd)]
  rfl

end Arche.Lessons.TateThesis.IdeleMeasure
