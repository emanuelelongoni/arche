import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Extended

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Bounded
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal
open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
open Arche.Lessons.Pde.MeanValue
open Arche.Lessons.Potential.Subharmonic
variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1 Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Extended
variable {v B D : ℝ}

lemma nonempty (p : 0 < capacityOf K) : K.Nonempty := by
  by_contra h
  have e : energies (car K) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    obtain ⟨m,pm,hm,_⟩ := he
    simp [OnSet,car,not_nonempty_iff_eq_empty.mp h] at hm
  simp [capacityOf,cap,V,e] at p

lemma int_center [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hK : IsCompact K)
    (hμ : OnSet (car K) μ) (hν : OnSet (car K) ν) (M : ℝ) :
    Integrable (fun z => pot M μ (C.symm z)) ν :=
  int_car (car_comp hK) (lives hν) ((pot_cont hK hμ M).comp C.symm.continuous)

/-- The energy is the integral of the potential. The energy integrals
and the pointwise potentials are obtained by the same increasing cutoffs. -/
lemma self [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ) :
    eint μ (fun z => P μ (C.symm z)) = I μ μ := by
  have t := (up (fun n : ℕ => int_center hK hμ hμ n)
    (fun z _ _ h => pot_mono hK hμ (Nat.cast_le.mpr h) _)
    (fun z => lim_pot hK hμ (C.symm z))).1
  simp_rw [← mix_eq hK hμ hμ] at t
  obtain ⟨R,pR,hR⟩ := radius (car_comp hK)
  have mono {M N : ℝ} (e : M ≤ N) : (mix M μ μ : EReal) ≤ mix N μ μ :=
    EReal.coe_le_coe_iff.mpr (integral_mono (int_mix (car_comp hK) hμ hμ _)
      (int_mix (car_comp hK) hμ hμ _) fun _ => kMono e _ _)
  apply le_antisymm
  · apply le_of_tendsto t
    filter_upwards with n
    obtain ⟨j,hj⟩ := exists_nat_ge ((n:ℝ)+Real.log R)
    exact (mono (by linarith : (n:ℝ) ≤ (j:ℝ)-Real.log R)).trans (kLe hμ pR hR j)
  · apply leOf hμ pR hR
    intro j
    apply ge_of_tendsto t
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((j:ℝ)-Real.log R))] with i hi using mono hi

lemma sublevel [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ)
    (hv : I μ μ = v) :
    ∃ (A : Set X) (B : ℝ), IsCompact A ∧ A ⊆ K ∧ 0 < μ (car A) ∧
      ∀ x ∈ A, ∀ M, pot M μ x ≤ B := by
  let B := v+1
  let A := K ∩ ⋂ M : ℝ, {x | pot M μ x ≤ B}
  have c : IsCompact A := hK.inter_right
    (isClosed_iInter fun M => isClosed_le (pot_cont hK hμ M) continuous_const)
  refine ⟨A,B,c,inter_subset_left,?_,fun x hx M => mem_iInter.mp hx.2 M⟩
  by_contra! h
  have no : ∀ᵐ z ∂μ, z ∉ car A := by simpa [ae_iff] using nonpos_iff_eq_zero.mp h
  have ae : ∀ᵐ z ∂μ, (B:EReal) ≤ P μ (C.symm z) := by
    filter_upwards [carried hμ,no] with z hz hn
    by_contra! e
    apply hn
    refine mem_car.mpr ⟨hz,mem_iInter.mpr fun M => ?_⟩
    exact EReal.coe_le_coe_iff.mp ((below hK hμ M _).trans e.le)
  have l := eint_mono ae
  rw [self hK hμ,hv,eint_real (integrable_const B),integral_const,probReal_univ,one_smul,
    EReal.coe_le_coe_iff] at l
  exact not_lt.mpr l (lt_add_one _)

lemma nearest_tr {y : X} {z : ℂ} (h : dist y (C.symm z) ≤ 2*dist x (C.symm z)) (M : ℝ) :
    tr M x z ≤ Real.log 2 + tr M y z := by
  let b := max (dist x (C.symm z)) (Real.exp (-M))
  have p := Real.exp_pos (-M)
  have lb : Real.exp (-M) ≤ b := le_max_right _ _
  have db : dist x (C.symm z) ≤ b := le_max_left _ _
  have pb := p.trans_le lb
  have e := Real.log_le_log (p.trans_le (le_max_right (dist y (C.symm z)) _))
    (show max (dist y (C.symm z)) (Real.exp (-M)) ≤ 2*b from max_le (by linarith) (by linarith))
  rw [Real.log_mul (by norm_num) pb.ne'] at e
  rw [tr_eq,tr_eq]
  unfold b at e
  linarith

lemma bounded_tr [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (hK : IsCompact K) (hμ : OnSet (car K) μ) (hA : IsCompact A) (s : A ⊆ K) (ne : A.Nonempty)
    (hν : OnSet (car A) ν) (l : ν ≤ μ) (h : ∀ x ∈ A, ∀ M, pot M μ x ≤ B)
    (su : K ⊆ U) (dd : 1 ≤ D) (d : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D)
    (hx : x ∈ U) (b : -Real.log D ≤ M) :
    -Real.log D ≤ pot M ν x ∧ pot M ν x ≤ Real.log 2 + Real.log D + B := by
  have p := zero_lt_one.trans_le dd
  have pl := Real.log_nonneg dd
  have ge (y) (hy : y ∈ U) (z) (hz : C.symm z ∈ K) : -Real.log D ≤ tr M y z :=
    tr_lower p (d _ hy _ (su hz)) b
  constructor
  · have j := integral_mono_measure (f := fun _ => Real.log D) l
      (ae_of_all _ fun _ => pl) (integrable_const _)
    calc
      _ = -(∫ _ : ℂ, Real.log D ∂μ) := by simp
      _ ≤ -(∫ _ : ℂ, Real.log D ∂ν) := neg_le_neg j
      _ = ∫ _ : ℂ, -Real.log D ∂ν := (integral_neg _).symm
      _ ≤ _ := integral_mono_ae (integrable_const _) (int_tr hA hν _ _)
        ((carried hν).mono fun _ hz => ge x hx _ (s hz))
  obtain ⟨y,hy,least⟩ := hA.exists_isMinOn ne (show Continuous (fun z => dist x z) from continuous_const.dist continuous_id).continuousOn
  let g := fun z => Real.log 2 + Real.log D + tr M y z
  have ig : Integrable g μ := (integrable_const _).add (int_tr hK hμ M y)
  have nn : 0 ≤ᵐ[μ] g := by
    filter_upwards [carried hμ] with z hz
    change 0 ≤ Real.log 2 + Real.log D + tr M y z
    linarith [ge y (su (s hy)) z hz,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  calc
    _ ≤ ∫ z, g z ∂ν := by
      apply integral_mono_ae (int_tr hA hν _ _) (ig.mono_measure l)
      filter_upwards [carried hν] with z hz
      have u : dist x y ≤ dist x (C.symm z) := least hz
      have t : dist y (C.symm z) ≤ 2*dist x (C.symm z) := by
        linarith [dist_triangle y x (C.symm z),dist_comm y x]
      unfold g
      linarith [nearest_tr t M]
    _ ≤ ∫ z, g z ∂μ := integral_mono_measure l nn ig
    _ = Real.log 2 + Real.log D + pot M μ y := by
      rw [show g = (fun z => Real.log 2 + Real.log D + tr M y z) from rfl,
        integral_add (integrable_const _) (int_tr hK hμ _ _),integral_const,probReal_univ,one_smul]
      rfl
    _ ≤ _ := by linarith [h y hy M]

/-- Step 6. A nonzero restriction of the equilibrium measure has
bounded potential even at points of its support. -/
theorem exists_bounded (hK : IsCompact K) (p : 0 < capacityOf K) (su : K ⊆ U)
    (bd : Bornology.IsBounded U) :
    ∃ ν : Measure ℂ, IsFiniteMeasure ν ∧ 0 < ν.real univ ∧ OnSet (car K) ν ∧
      ∃ L : ℝ, ∀ x ∈ U, ((-L:ℝ) : EReal) ≤ P ν x ∧ P ν x ≤ (L:EReal) := by
  have ck := car_comp hK
  have nk := car_ne (nonempty p)
  obtain ⟨μ,pμ,hμ,e⟩ := attained ck nk
  have f := EReal.coe_toReal ((capPos ck nk).mp p) (VnotBot ck nk)
  obtain ⟨A,B,hA,s,pos,h⟩ := sublevel hK hμ (e.trans f.symm)
  let ν := μ.restrict (car A)
  have ne : A.Nonempty := by
    by_contra v
    simp [car,not_nonempty_iff_eq_empty.mp v] at pos
  have op : OnSet (car A) ν := by
    unfold OnSet ν
    rw [Measure.restrict_apply (car_comp hA).measurableSet.compl]
    simp
  have mass : 0 < ν.real univ := by
    rw [show ν = μ.restrict (car A) from rfl,measureReal_restrict_apply_univ]
    exact ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  let D := max 1 (diam U)
  have dd : 1 ≤ D := le_max_left _ _
  have distb : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D := fun _ hx _ hy =>
    (dist_le_diam_of_mem bd hx hy).trans (le_max_right _ _)
  have ok := on_mono op (car_mono s)
  let L := max (Real.log D) (Real.log 2 + Real.log D + B)
  refine ⟨ν,inferInstance,mass,ok,L,fun x hx => ?_⟩
  have t := lim_pot hK ok x
  have b : ∀ᶠ n : ℕ in atTop, -Real.log D ≤ pot n ν x ∧
      pot n ν x ≤ Real.log 2 + Real.log D + B := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-Real.log D))]
      with n hn using bounded_tr hK hμ hA s ne op Measure.restrict_le_self h su dd distb hx hn
  exact ⟨ge_of_tendsto t (b.mono fun _ hn => EReal.coe_le_coe_iff.mpr
      ((neg_le_neg (le_max_left _ _)).trans hn.1)),
    le_of_tendsto t (b.mono fun _ hn => EReal.coe_le_coe_iff.mpr
      (hn.2.trans (le_max_right _ _)))⟩

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Bounded
