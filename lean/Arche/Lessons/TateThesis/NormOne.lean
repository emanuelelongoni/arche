import Arche.Lessons.TateThesis.IdeleMeasure
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The ideles of absolute value one

The end of step 2 of nt.tate.measure.proof: the group `J^1` is `K_∞^1 × J_f`, it has an invariant
measure `db` with `d^× a = db dt / t`, and `b ↦ b⁻¹` preserves `db`.
-/

open Set Filter Topology MeasureTheory IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped Classical RestrictedProduct NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.TateThesis.Shared
open Arche.Lessons.TateThesis.Finite Arche.Lessons.TateThesis.Infinite
open Arche.Lessons.TateThesis.Transform Arche.Lessons.TateThesis.FiniteIdeles
open Arche.Lessons.TateThesis.IdeleMeasure
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.NormOne

variable {K : Type*} [Field K] [NumberField K]

/-- The idele `ι(e^r)`: all infinite components are `e^{r/n}`, all finite ones are `1`. -/
def iJ (r : ℝ) : 𝔸[K]ˣ := join (iE r) 1

lemma join_mul (c c' : Ei K) (b b' : Jf K) : join (c * c') (b * b') = join c b * join c' b' :=
  map_mul (split K).symm (c, b) (c', b')

lemma iJ_add (r s : ℝ) : (iJ (r + s) : 𝔸[K]ˣ) = iJ r * iJ s := by
  rw [iJ, iE_add]
  conv_lhs => rw [← one_mul (1 : Jf K), join_mul]
  rfl

lemma iJ_zero : (iJ 0 : 𝔸[K]ˣ) = 1 := by
  rw [iJ, iE_zero]; exact map_one (split K).symm

lemma iJ_neg (r : ℝ) : (iJ (-r) : 𝔸[K]ˣ) = (iJ r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← iJ_add, neg_add_cancel, iJ_zero])

lemma ideleAbs_iJ (r : ℝ) : ideleAbs (iJ r : 𝔸[K]ˣ) = Real.exp r := by
  rw [iJ, ideleAbs_join, nE_iE, map_one, mul_one]

lemma continuous_iJ : Continuous (iJ : ℝ → 𝔸[K]ˣ) :=
  (split K).symm.continuous.comp (continuous_iE.prodMk continuous_const)

/-- The infinite components of `ι(t)` are `t^{1/n}`. -/
lemma iJ_log {t : ℝ} (ht : 0 < t) :
    inf (iJ (Real.log t) : 𝔸[K]ˣ).1.1 = t ^ (1 / (deg K : ℝ)) • (1 : mixedSpace K) := by
  refine (inf_mk' _ _).trans ?_
  change Real.exp _ • _ = _
  rw [Real.rpow_def_of_pos ht, mul_one_div]

/-- Step 2. Every idele is `b ι(t)` with exactly one `b ∈ J^1` and one `t = e^r`. -/
theorem existsUnique_split (a : 𝔸[K]ˣ) : ∃! p : J1 K × ℝ, a = p.1.1 * iJ p.2 := by
  have h : ∀ p : J1 K × ℝ, ideleAbs (p.1.1 * iJ p.2) = Real.exp p.2 := fun p => by
    rw [map_mul, mem_J1.1 p.1.2, one_mul, ideleAbs_iJ]
  refine ⟨(⟨a * iJ (-Real.log (ideleAbs a)), mem_J1.2 ?_⟩, Real.log (ideleAbs a)), ?_, ?_⟩
  · rw [map_mul, ideleAbs_iJ, Real.exp_neg, Real.exp_log (ideleAbs_pos a),
      mul_inv_cancel₀ (ideleAbs_pos a).ne']
  · change a = a * iJ _ * iJ _
    rw [mul_assoc, ← iJ_add, neg_add_cancel, iJ_zero, mul_one]
  · rintro ⟨b, r⟩ (hb : a = b.1 * iJ r)
    have h1 : Real.log (ideleAbs a) = r := by rw [hb, h (b, r), Real.log_exp]
    refine Prod.ext (Subtype.ext ?_) h1.symm
    change b.1 = a * iJ (-Real.log (ideleAbs a))
    rw [h1, hb, mul_assoc, ← iJ_add, add_neg_cancel, iJ_zero, mul_one]

lemma continuous_log_nF : Continuous fun b : Jf K => Real.log (nF b) :=
  continuous_nF.log fun b => (nF_pos b).ne'

/-- Step 2. The isomorphism of `K_∞^1 × J_f` with `J^1`. The infinite part of the image of
`(c, b)` is `c ι(|b|⁻¹)`. -/
def splitJ (K : Type*) [Field K] [NumberField K] : E1 K × Jf K ≃ₜ* J1 K where
  toFun p := ⟨join (p.1.1 * iE (-Real.log (nF p.2))) p.2, mem_J1.2 (by
    rw [ideleAbs_join, map_mul, mem_E1.1 p.1.2, one_mul, nE_iE, Real.exp_neg,
      Real.exp_log (nF_pos _), inv_mul_cancel₀ (nF_pos _).ne'])⟩
  invFun a := (⟨infU a.1 * iE (Real.log (nF (finU a.1))), by
    rw [mem_E1, map_mul, nE_iE, Real.exp_log (nF_pos _), ← ideleAbs_split]
    exact mem_J1.1 a.2⟩, finU a.1)
  left_inv p := by
    have h := (split K).apply_symm_apply (p.1.1 * iE (-Real.log (nF p.2)), p.2)
    have h1 : infU (join (p.1.1 * iE (-Real.log (nF p.2))) p.2) = _ := congrArg Prod.fst h
    have h2 : finU (join (p.1.1 * iE (-Real.log (nF p.2))) p.2) = p.2 := Units.ext rfl
    refine Prod.ext (Subtype.ext ?_) h2
    change infU (join _ _) * iE (Real.log (nF (finU (join _ _)))) = _
    rw [h2, h1, mul_assoc, ← iE_add, neg_add_cancel, iE_zero, mul_one]
  right_inv a := by
    refine Subtype.ext ?_
    change join (infU a.1 * iE (Real.log (nF (finU a.1))) * iE (-Real.log (nF (finU a.1))))
      (finU a.1) = a.1
    rw [mul_assoc, ← iE_add, add_neg_cancel, iE_zero, mul_one]
    exact (split K).symm_apply_apply a.1
  map_mul' p q := by
    refine Subtype.ext ?_
    change join (p.1.1 * q.1.1 * iE (-Real.log (nF (p.2 * q.2)))) (p.2 * q.2) = join _ _ * join _ _
    rw [← join_mul, map_mul, Real.log_mul (nF_pos _).ne' (nF_pos _).ne', neg_add, iE_add,
      mul_mul_mul_comm]
  continuous_toFun := by
    refine ((split K).symm.continuous.comp (Continuous.prodMk ?_ continuous_snd)).subtype_mk _
    exact (continuous_subtypeVal.comp continuous_fst).mul
      (continuous_iE.comp (continuous_log_nF.comp continuous_snd).neg)
  continuous_invFun := by
    have h := (split K).continuous.comp (continuous_subtypeVal (p := (· ∈ J1 K)))
    have h1 : Continuous fun a : J1 K => infU a.1 := continuous_fst.comp h
    have h2 : Continuous fun a : J1 K => finU a.1 := continuous_snd.comp h
    exact ((h1.mul (continuous_iE.comp (continuous_log_nF.comp h2))).subtype_mk _).prodMk h2

/-- The invariant measure `dc` on `K_∞^1`. -/
def dc (K : Type*) [Field K] [NumberField K] : Measure (E1 K) := (exists_dc K).choose

instance : (dc K).IsHaarMeasure := (exists_dc K).choose_spec.1

lemma map_dc : ((dc K).prod (volume : Measure ℝ)).map (fun p => p.1.1 * iE p.2) = muE K :=
  (exists_dc K).choose_spec.2

/-- The invariant measure `db` on `J^1`. -/
def db (K : Type*) [Field K] [NumberField K] : Measure (J1 K) :=
  ((dc K).prod (muF K)).map (splitJ K)

instance : (db K).IsHaarMeasure := (splitJ K).isHaarMeasure_map _

instance : SecondCountableTopology 𝔸[K]ˣ := (split K).toHomeomorph.secondCountableTopology

instance : SecondCountableTopology (J1 K) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance : LocallyCompactSpace (J1 K) :=
  (splitJ K).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace

instance : SFinite (db K) := inferInstance

lemma measurable_mulJ : Measurable fun p : J1 K × ℝ => p.1.1 * iJ p.2 :=
  ((continuous_subtypeVal.comp continuous_fst).mul (continuous_iJ.comp continuous_snd)).measurable

lemma lintegral_muE_split {F : Ei K → ENNReal} (hF : Measurable F) :
    ∫⁻ x, F x ∂muE K = ∫⁻ c, (∫⁻ r : ℝ, F (c.1 * iE r)) ∂dc K := by
  have h : Measurable fun p : E1 K × ℝ => p.1.1 * iE p.2 :=
    ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_iE.comp continuous_snd)).measurable
  rw [← map_dc, lintegral_map hF h]
  exact lintegral_prod (fun p : E1 K × ℝ => F (p.1.1 * iE p.2)) (hF.comp h).aemeasurable

/-- Step 2. `d^× a = db dr`, where `t = e^r`. -/
theorem lintegral_muJ {F : 𝔸[K]ˣ → ENNReal} (hF : Measurable F) :
    ∫⁻ a, F a ∂muJ K = ∫⁻ b, (∫⁻ r : ℝ, F (b.1 * iJ r)) ∂db K := by
  have m1 : Measurable fun p : Ei K × Jf K => join p.1 p.2 := (split K).symm.continuous.measurable
  have m2 : Measurable fun p : E1 K × Jf K => splitJ K p := (splitJ K).continuous.measurable
  have m3 : Measurable fun b : J1 K => ∫⁻ r : ℝ, F (b.1 * iJ r) :=
    (hF.comp measurable_mulJ).lintegral_prod_right'
  have e1 : ∫⁻ a, F a ∂muJ K = ∫⁻ p, F (join p.1 p.2) ∂(muE K).prod (muF K) := lintegral_map hF m1
  have e2 : ∫⁻ b, (∫⁻ r : ℝ, F (b.1 * iJ r)) ∂db K =
      ∫⁻ p, (∫⁻ r : ℝ, F ((splitJ K p).1 * iJ r)) ∂(dc K).prod (muF K) := lintegral_map m3 m2
  have e3 := lintegral_prod_symm (μ := muE K) (ν := muF K)
    (fun p : Ei K × Jf K => F (join p.1 p.2)) (hF.comp m1).aemeasurable
  have e4 := lintegral_prod_symm (μ := dc K) (ν := muF K)
    (fun p : E1 K × Jf K => ∫⁻ r : ℝ, F ((splitJ K p).1 * iJ r)) (m3.comp m2).aemeasurable
  rw [e1, e2, e3, e4]
  refine lintegral_congr fun b => ?_
  rw [lintegral_muE_split (F := fun x => F (join x b))
    (hF.comp (m1.comp (measurable_id.prodMk measurable_const)))]
  refine lintegral_congr fun c => ?_
  rw [← lintegral_add_left_eq_self _ (-Real.log (nF b))]
  refine lintegral_congr fun r => ?_
  change _ = F (join (c.1 * iE (-Real.log (nF b))) b * join (iE r) 1)
  rw [← join_mul, mul_one, mul_assoc, ← iE_add]

theorem map_db : ((db K).prod (volume : Measure ℝ)).map (fun p => p.1.1 * iJ p.2) = muJ K := by
  ext A hA
  have h := lintegral_muJ (K := K) (measurable_one.indicator hA)
  rw [lintegral_indicator_one hA] at h
  rw [h, ← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) measurable_mulJ]
  exact lintegral_prod (fun p : J1 K × ℝ => A.indicator 1 (p.1.1 * iJ p.2))
    ((measurable_one.indicator hA).comp measurable_mulJ).aemeasurable

/-- The measure `dt / t` on the positive numbers. -/
def dtt : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal t⁻¹

/-- With `t = e^r` the measure `dt / t` is `dr`. -/
lemma map_exp : (volume : Measure ℝ).map Real.exp = dtt := by
  ext A hA
  rw [dtt, withDensity_apply _ hA, Measure.restrict_restrict hA,
    Measure.map_apply Real.measurable_exp hA]
  have h : A ∩ Ioi 0 = Real.exp '' (Real.exp ⁻¹' A) := by
    rw [image_preimage_eq_inter_range, Real.range_exp]
  rw [h, lintegral_image_eq_lintegral_abs_deriv_mul (Real.measurable_exp hA)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [← setLIntegral_one]
  refine lintegral_congr fun x => ?_
  rw [abs_of_pos (Real.exp_pos x), ← ENNReal.ofReal_mul (Real.exp_pos x).le,
    mul_inv_cancel₀ (Real.exp_pos x).ne', ENNReal.ofReal_one]

lemma prod_map_right {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] {ν ν' : Measure ℝ}
    [SFinite ν] {f : ℝ → ℝ} (hf : Measurable f) (h : ν.map f = ν') :
    μ.prod ν' = (μ.prod ν).map (Prod.map id f) := by
  subst h
  rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]

/-- Step 2. `d^× a = db dt / t`. -/
theorem map_db' : ((db K).prod dtt).map (fun p => p.1.1 * iJ (Real.log p.2)) = muJ K := by
  have h : (db K).prod dtt = ((db K).prod (volume : Measure ℝ)).map (Prod.map id Real.exp) :=
    prod_map_right (db K) Real.measurable_exp map_exp
  have m : Measurable fun p : J1 K × ℝ => p.1.1 * iJ (Real.log p.2) :=
    (measurable_subtypeVal.comp measurable_fst).mul
      (continuous_iJ.measurable.comp (Real.measurable_log.comp measurable_snd))
  have e : (fun p : J1 K × ℝ => p.1.1 * iJ (Real.log p.2)) ∘ Prod.map id Real.exp =
      fun p => p.1.1 * iJ p.2 := funext fun p => by
    change p.1.1 * iJ (Real.log (Real.exp p.2)) = _
    rw [Real.log_exp]
  have m' : Measurable (Prod.map id Real.exp : J1 K × ℝ → J1 K × ℝ) :=
    measurable_id.prodMap Real.measurable_exp
  rw [h, Measure.map_map m m', e, map_db]

lemma inv_comm_map {G : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
    (μ : Measure G) (h0 : ∀ b : G, μ.map (b * ·) = μ) (b : G) :
    (μ.map (·⁻¹)).map (b * ·) = μ.map (·⁻¹) := by
  have h1 : (b * ·) ∘ (·⁻¹) = (·⁻¹) ∘ fun x : G => b⁻¹ * x := by
    funext x; simp [mul_comm]
  rw [Measure.map_map (measurable_const_mul b) measurable_inv, h1,
    ← Measure.map_map measurable_inv (measurable_const_mul _), h0]

/-- On `J_f` the inversion preserves the measure, because the measure is unique. -/
lemma inv_muF : (muF K).map (·⁻¹) = muF K := by
  have h0 : ∀ b : Jf K, (muF K).map (b * ·) = muF K := fun b => map_mul_left_eq_self (muF K) b
  have h1 := inv_comm_map (muF K) h0
  have h2 : (muF K).map (·⁻¹) (U K) = 1 := by
    rw [Measure.map_apply measurable_inv isOpen_U.measurableSet]
    have : (·⁻¹) ⁻¹' (U K : Set (Jf K)) = U K := Set.ext fun x => (U K).inv_mem_iff
    rw [this, muF_U]
  exact Cosets.muf_unique (U K) isOpen_U _ h1 h2

lemma inv_dc : (dc K).map (·⁻¹) = dc K := Measure.inv_eq_self (dc K)

/-- Step 2. The map `b ↦ b⁻¹` preserves `db`. -/
theorem inv_db : (db K).map (·⁻¹) = db K := by
  have m2 : Measurable fun p : E1 K × Jf K => splitJ K p := (splitJ K).continuous.measurable
  have h : ((dc K).prod (muF K)).map (Prod.map (·⁻¹) (·⁻¹)) = (dc K).prod (muF K) := by
    rw [← Measure.map_prod_map _ _ measurable_inv measurable_inv, inv_dc, inv_muF]
  have h' : db K = ((dc K).prod (muF K)).map fun p => splitJ K p := rfl
  rw [h', Measure.map_map measurable_inv m2]
  conv_rhs => rw [← h, Measure.map_map m2 (measurable_inv.prodMap measurable_inv)]
  congr 1
  funext p
  exact (map_inv (splitJ K) p).symm

instance : (db K).IsInvInvariant := ⟨inv_db⟩

end Arche.Lessons.TateThesis.NormOne
