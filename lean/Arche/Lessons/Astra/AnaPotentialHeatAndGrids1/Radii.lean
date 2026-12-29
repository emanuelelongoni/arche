import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Thick

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Radii
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal
open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1

/-- Uniform measure on an interval of radii. -/
def base (R : ℝ) : Measure ℝ :=
  (ENNReal.ofReal R)⁻¹ • volume.restrict (Icc 0 R)

lemma base_prob (p : 0 < R) : IsProbabilityMeasure (base R) := by
  constructor
  simp [base,Real.volume_Icc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr p).ne'
    ENNReal.ofReal_ne_top]

lemma base_on (R : ℝ) : ∀ᵐ t ∂base R, t ∈ Icc 0 R :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

lemma base_ne (p : 0 < R) : ∀ᵐ z ∂(base R).prod (base R), z.1 ≠ z.2 := by
  have := base_prob p
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact ae_of_all _ fun t => Measure.ae_smul_measure
    (ae_restrict_of_ae ((volume.ae_ne t).mono fun _ h => Ne.symm h)) _

def logBound (z : ℝ × ℝ) := Real.log 2 - Real.log (z.1 - z.2)

/-- The difference of two uniform radii has an integrable logarithm.
Use the shear (s,t) ↦ (s-t,t) on a bounded rectangle. -/
lemma log_integrable (p : 0 < R) : Integrable logBound ((base R).prod (base R)) := by
  have := base_prob p
  apply (integrable_const (Real.log 2)).sub
  have il : IntegrableOn Real.log (Icc (-R) R) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp intervalIntegral.intervalIntegrable_log'
  have i := il.integrable.comp_fst (volume.restrict (Icc 0 R))
  rw [Measure.prod_restrict] at i
  have j := ((measurePreserving_sub_prod volume volume).restrict_preimage
    (measurableSet_Icc.prod measurableSet_Icc)).integrable_comp_of_integrable i
  have e := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p).ne'
  rw [base,Measure.prod_smul_left,Measure.prod_smul_right,Measure.prod_restrict]
  refine ((j.mono_measure (Measure.restrict_mono ?_ le_rfl)).smul_measure e).smul_measure e
  rintro ⟨s,t⟩ ⟨⟨hs,hs'⟩,ht,ht'⟩
  exact ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,ht,ht'⟩

def grid (n : ℕ) (t : ℝ) := (⌊t / Thick.width n⌋₊ : ℝ) * Thick.width n

lemma grid_ok (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ grid n t ∧ grid n t ≤ t ∧ t < grid n t + Thick.width n := by
  have w := Thick.pos n
  have h := (div_lt_iff₀ w).mp (Nat.lt_floor_add_one (t / Thick.width n))
  unfold grid
  exact ⟨by positivity, (le_div_iff₀ w).mp (Nat.floor_le (by positivity)), by linarith⟩

lemma grid_meas (f : ℝ → ℂ) (n : ℕ) : Measurable (fun t => f (grid n t)) := by
  have h : Measurable (fun t : ℝ => ⌊t / Thick.width n⌋₊) := by fun_prop
  exact (measurable_of_countable (fun k : ℕ => f ((k:ℝ)*Thick.width n))).comp h

variable {f : ℝ → ℂ}

lemma mapped (p : 0 < R) (n : ℕ) (f : ℝ → ℂ) :
    IsProbabilityMeasure ((base R).map (fun t => f (grid n t))) := by
  have := base_prob p
  constructor
  rw [Measure.map_apply (grid_meas f n) MeasurableSet.univ,preimage_univ,measure_univ]

lemma supported (hK : IsCompact K) (h : ∀ t ∈ Icc 0 R, f t ∈ car K) (n : ℕ) :
    OnSet (car K) ((base R).map (fun t => f (grid n t))) := by
  rw [OnSet,Measure.map_apply (grid_meas f n) (car_comp hK).measurableSet.compl]
  refine measure_mono_null (t := (Icc 0 R)ᶜ) ?_ (ae_iff.mp (base_on R))
  intro t ht hs
  obtain ⟨l,u,_⟩ := grid_ok n hs.1
  exact ht (h _ ⟨l,u.trans hs.2⟩)

/-- Once the mesh is finer than the cutoff length, the truncated
energy is bounded by an integral independent of both parameters. -/
lemma on_grid (p : 0 < R) (hK : IsCompact K) (h : ∀ t ∈ Icc 0 R, f t ∈ car K)
    (d : ∀ t ∈ Icc 0 R, dist (f t) (C a) = t) {n : ℕ} (e : Thick.width n ≤ Real.exp (-M)) :
    let m := (base R).map (fun t => f (grid n t))
    mix M m m ≤ ∫ z, logBound z ∂(base R).prod (base R) := by
  have := mapped p n f
  have := base_prob p
  have i := int_mix (car_comp hK) (supported hK h n) (supported hK h n) M
  have g := grid_meas f n
  dsimp only [mix]
  rw [Measure.map_prod_map _ _ g g] at i ⊢
  have mg := (g.prodMap g).aemeasurable (μ := (base R).prod (base R))
  rw [integral_map mg i.aestronglyMeasurable]
  apply integral_mono_ae ((integrable_map_measure i.aestronglyMeasurable mg).mp i) (log_integrable p)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (base_on R),
    Measure.quasiMeasurePreserving_snd.ae (base_on R),base_ne p] with z h1 h2 hz
  obtain ⟨ls,us,ts⟩ := grid_ok n h1.1
  obtain ⟨lt,ut,tt⟩ := grid_ok n h2.1
  let Xs := f (grid n z.1)
  let Xt := f (grid n z.2)
  let b := max ‖Xs-Xt‖ (Real.exp (-M))
  have lb : ‖Xs-Xt‖ ≤ b := le_max_left _ _
  have eb : Real.exp (-M) ≤ b := le_max_right _ _
  have g1 : dist Xs (C a) = grid n z.1 := d _ ⟨ls,us.trans h1.2⟩
  have g2 : dist Xt (C a) = grid n z.2 := d _ ⟨lt,ut.trans h2.2⟩
  have le : |z.1-z.2| ≤ 2*b := by
    rw [← dist_eq_norm] at lb
    apply abs_le.mpr
    constructor <;> linarith [dist_triangle Xs Xt (C a),dist_triangle Xt Xs (C a),dist_comm Xt Xs]
  have pb := (Real.exp_pos _).trans_le eb
  have l := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hz)) le
  rw [Real.log_abs,Real.log_mul (by norm_num) pb.ne'] at l
  change -Real.log b ≤ Real.log 2 - Real.log (z.1-z.2)
  linarith

theorem blocked (p : 0 < R) (hK : IsCompact K) (ha : a ∈ K) (z : capacityOf K = 0)
    (h : ∀ t ∈ Icc 0 R, ∃ y ∈ K, dist y a = t) : False := by
  have e : ∀ t, ∃ y, t ∈ Icc 0 R → y ∈ car K ∧ dist y (C a) = t := by
    intro t
    by_cases ht : t ∈ Icc 0 R
    · obtain ⟨y,hy,d⟩ := h t ht
      exact ⟨C y,fun _ => ⟨mem_image_of_mem C hy,(C.dist_map _ _).trans d⟩⟩
    exact ⟨0,fun u => (ht u).elim⟩
  choose f hf using e
  have s (t) (ht : t ∈ Icc 0 R) := (hf t ht).1
  have d (t) (ht : t ∈ Icc 0 R) := (hf t ht).2
  have ck := car_comp hK
  have : CompactSpace (car K) := isCompact_iff_compactSpace.mp ck
  choose m e using fun n => (have := mapped p n f; lift ck.measurableSet _ (supported hK s n))
  obtain ⟨q,σ,ss,lim⟩ := CompactSpace.tendsto_subseq m
  obtain ⟨D,pD,hD⟩ := radius ck
  have lo : V (car K) ≤ I (out q) (out q) :=
    sInf_le ⟨out q,inferInstance,outOn ck.measurableSet q,rfl⟩
  rw [Thick.full hK ⟨_,ha⟩ z] at lo
  let B := ∫ z, logBound z ∂(base R).prod (base R)
  suffices I (out q) (out q) ≤ (B:EReal) from
    (EReal.coe_ne_top B) (top_le_iff.mp (lo.trans this))
  apply leOf (outOn ck.measurableSet q) pD hD
  intro j
  let M := (j:ℝ)-Real.log D
  apply le_of_tendsto (truncLimit M lim)
  have w : Tendsto Thick.width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [(w.comp ss.tendsto_atTop).eventually_le_const (Real.exp_pos (-M))] with i hi
  rw [Function.comp_apply,e]
  exact EReal.coe_le_coe_iff.mpr (on_grid p hK s d hi)

theorem circle (hK : IsCompact K) (ha : a ∈ K) (z : capacityOf K = 0) (p : 0 < R) :
    ∃ r, 0 < r ∧ r < R ∧ ∀ x ∈ sphere a r, x ∉ K := by
  by_contra! h
  apply blocked (half_pos p) hK ha z
  intro t ht
  rcases ht.1.eq_or_lt with l|l
  · exact ⟨a,ha,by rw [← l,dist_self]⟩
  obtain ⟨x,hx,hk⟩ := h t l (ht.2.trans_lt (half_lt_self p))
  exact ⟨x,hk,mem_sphere.mp hx⟩

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Radii
