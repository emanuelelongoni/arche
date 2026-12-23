import Arche.Lessons.NumberFieldUnits.SharedA

/-!
The volume of the body `∑ |x_i| + 2 ∑ |z_j| ≤ t` in `ℝ^{r₁} × ℂ^{r₂}`, by induction on the number of
coordinates: integrate over one real coordinate, or over one complex coordinate in polar coordinates.
This is Step 1 of nt.units.minkowski.proof.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Arche.Lessons.NumberFieldUnits.BodyVolume

/-- The volume function `c t^m / m!` for `t ≥ 0`, and `0` for `t < 0`. -/
noncomputable def φ (c : ℝ) (m : ℕ) (t : ℝ) : ℝ := if 0 ≤ t then c*t^m/m.factorial else 0

/-- `{f ≤ t}` has the volume `c t^m / m!` for all `t ≥ 0`. -/
def Law {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (c : ℝ) (m : ℕ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∀ t, μ {x | f x ≤ t} = ENNReal.ofReal (φ c m t)

/-! ### The two integrals -/

/-- `∫₀ᵗ c (t-y)^m/m! dy = c t^{m+1}/(m+1)!`. -/
lemma realIntegral (c t : ℝ) (m : ℕ) :
    ∫ y in (0:ℝ)..t, c*(t-y)^m/m.factorial = c*t^(m+1)/(m+1).factorial := by
  have F : ((m+1).factorial : ℝ) = (m+1)*m.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have m0 : (m.factorial : ℝ) ≠ 0 := by positivity
  have D (y : ℝ) : HasDerivAt (fun y => -(c*(t-y)^(m+1)/(m+1).factorial))
      (c*(t-y)^m/m.factorial) y := by
    have := ((((hasDerivAt_id' y).const_sub t).pow (m+1)).const_mul c).div_const
      ((m+1).factorial : ℝ)
    convert this.neg using 1
    rw [F]; push_cast; simp; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => D y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- `∫₀^{t/2} y c (t-2y)^m/m! dy = c t^{m+2}/(4 (m+2)!)`. -/
lemma complexIntegral (c t : ℝ) (m : ℕ) :
    ∫ y in (0:ℝ)..(t/2), y*(c*(t-2*y)^m/m.factorial) = c*t^(m+2)/(4*(m+2).factorial) := by
  have F : ((m+2).factorial : ℝ) = (m+2)*((m+1)*m.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have m0 : (m.factorial : ℝ) ≠ 0 := by positivity
  have D (y : ℝ) : HasDerivAt (fun y => -(c/m.factorial)*
      (y*(t-2*y)^(m+1)/(2*(m+1)) + (t-2*y)^(m+2)/(4*(m+1)*(m+2))))
      (y*(c*(t-2*y)^m/m.factorial)) y := by
    have L : HasDerivAt (fun y => t-2*y) (-2) y := by
      simpa using ((hasDerivAt_id' y).const_mul 2).const_sub t
    have A := ((hasDerivAt_id' y).mul (L.pow (m+1))).div_const (2*((m:ℝ)+1))
    have B := (L.pow (m+2)).div_const (4*((m:ℝ)+1)*(m+2))
    convert (A.add B).const_mul (-(c/m.factorial)) using 1
    have h1 : (m:ℝ)+1 ≠ 0 := by positivity
    have h2 : (m:ℝ)+2 ≠ 0 := by positivity
    simp only [Pi.pow_apply, Nat.add_sub_cancel, show m+2-1 = m+1 by omega, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => D y)
    (Continuous.intervalIntegrable (by fun_prop) _ _), F,
    show t - 2*(t/2) = 0 by ring]
  have h1 : (m:ℝ)+1 ≠ 0 := by positivity
  have h2 : (m:ℝ)+2 ≠ 0 := by positivity
  simp
  field_simp

/-! ### One more coordinate -/

section step

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- The integral over the new coordinate, which depends on its absolute value alone. -/
lemma radial (c : ℝ) (m D : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    IntegrableOn (fun y : ℝ => y^D • φ c m (t-a*y)) (Ioi 0) ∧
    ∫ y in Ioi (0:ℝ), y^D • φ c m (t-a*y) =
      ∫ y in (0:ℝ)..(t/a), y^D*(c*(t-a*y)^m/m.factorial) := by
  have E : (fun y : ℝ => y^D • φ c m (t-a*y)) =
      (Iic (t/a)).indicator fun y => y^D*(c*(t-a*y)^m/m.factorial) := by
    ext y
    have : 0 ≤ t-a*y ↔ y ∈ Iic (t/a) := by
      rw [mem_Iic, le_div_iff₀ ha, sub_nonneg, mul_comm]
    by_cases h : y ∈ Iic (t/a)
    · rw [indicator_of_mem h, φ, ite_eq_left (this.mpr h), smul_eq_mul]
    · rw [indicator_of_notMem h, φ, ite_eq_right (fun k => h (this.mp k)), smul_zero]
  constructor
  · rw [E, IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · rw [E, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      intervalIntegral.integral_of_le (by positivity)]

lemma φ_nonneg {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (t : ℝ) : 0 ≤ φ c m t := by
  unfold φ; split_ifs <;> positivity

/-- The volume with one more coordinate `z ∈ E` in the body `f + a |z| ≤ t`. -/
lemma addCoordinate {f : X → ℝ} {c : ℝ} {m : ℕ} (hc : 0 ≤ c) (L : Law μ f c m) {a : ℝ}
    (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    (μ.prod (volume : Measure E)) {w | f w.1 + a*‖w.2‖ ≤ t} =
      ENNReal.ofReal (Module.finrank ℝ E * (volume : Measure E).real (Metric.ball 0 1) *
        ∫ y in (0:ℝ)..(t/a), y^(Module.finrank ℝ E - 1)*(c*(t-a*y)^m/m.factorial)) := by
  obtain ⟨mf, nf, law⟩ := L
  have mS : MeasurableSet {w : X × E | f w.1 + a*‖w.2‖ ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  obtain ⟨int, val⟩ := radial c m (Module.finrank ℝ E - 1) ha ht
  rw [Measure.prod_apply_symm mS]
  calc _ = ∫⁻ z : E, ENNReal.ofReal (φ c m (t-a*‖z‖)) := by
        refine lintegral_congr fun z => ?_
        rw [← law]
        congr 1; ext x
        simp only [mem_preimage, mem_ofPred_eq]
        constructor <;> intro h <;> linarith
    _ = ENNReal.ofReal (∫ z : E, φ c m (t-a*‖z‖)) := by
        refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
        · exact (integrable_fun_norm_addHaar volume (f := fun y => φ c m (t-a*y))).mpr int
        · exact Filter.Eventually.of_forall fun z => φ_nonneg hc _ _
    _ = _ := by
        rw [integral_fun_norm_addHaar volume (fun y => φ c m (t-a*y)), val, nsmul_eq_mul,
          smul_eq_mul, mul_assoc]

omit [SFinite μ] in
lemma negative {f : X → ℝ} (nf : ∀ x, 0 ≤ f x) {c : ℝ} {m : ℕ} {t : ℝ} (ht : t < 0) :
    μ {x | f x ≤ t} = ENNReal.ofReal (φ c m t) := by
  rw [φ, ite_eq_right (not_le.mpr ht), ENNReal.ofReal_zero,
    eq_empty_of_forall_notMem (s := {x | f x ≤ t}) fun x hx => ?_, measure_empty]
  have : f x ≤ t := hx
  linarith [nf x]

/-- One more real coordinate: `V_{r,s}(t) = 2 ∫₀ᵗ V_{r-1,s}(t-x) dx`. -/
theorem addReal {f : X → ℝ} {c : ℝ} {m : ℕ} (hc : 0 ≤ c) (L : Law μ f c m) :
    Law (μ.prod (volume : Measure ℝ)) (fun w => f w.1 + 1*‖w.2‖) (2*c) (m+1) := by
  have nf : ∀ w : X × ℝ, 0 ≤ f w.1 + 1*‖w.2‖ := fun w => by have := L.2.1 w.1; positivity
  refine ⟨by have := L.1; fun_prop, nf, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · exact negative nf ht
  rw [addCoordinate hc L one_pos ht, φ, ite_eq_left ht]
  have B : (volume : Measure ℝ).real (Metric.ball 0 1) = 2 := by
    rw [measureReal_def, Real.volume_ball]; norm_num
  rw [B, Module.finrank_self]
  simp only [Nat.sub_self, pow_zero, one_mul, div_one, Nat.cast_one]
  rw [realIntegral]
  congr 1; ring

/-- One more complex coordinate: `V_{r,s}(t) = 2π ∫₀^{t/2} V_{r,s-1}(t-2ρ) ρ dρ`. -/
theorem addComplex {f : X → ℝ} {c : ℝ} {m : ℕ} (hc : 0 ≤ c) (L : Law μ f c m) :
    Law (μ.prod (volume : Measure ℂ)) (fun w => f w.1 + 2*‖w.2‖) (Real.pi/2*c) (m+2) := by
  have nf : ∀ w : X × ℂ, 0 ≤ f w.1 + 2*‖w.2‖ := fun w => by have := L.2.1 w.1; positivity
  refine ⟨by have := L.1; fun_prop, nf, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · exact negative nf ht
  rw [addCoordinate hc L two_pos ht, φ, ite_eq_left ht]
  have B : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]; simp
  rw [B, Complex.finrank_real_complex]
  simp only [Nat.add_one_sub_one, pow_one]
  rw [complexIntegral]
  congr 1; push_cast; field_simp; ring

end step

/-! ### All coordinates -/

lemma Law.preserving {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {f : X → ℝ} {g : Y → ℝ} {c : ℝ} {m : ℕ} (L : Law ν g c m) {e : X → Y}
    (h : MeasurePreserving e μ ν) (hf : ∀ x, f x = g (e x)) : Law μ f c m := by
  obtain rfl : f = g ∘ e := funext hf
  refine ⟨L.1.comp h.measurable, fun x => L.2.1 _, fun t => ?_⟩
  rw [← L.2.2 t]
  exact h.measure_preimage (measurableSet_le L.1 measurable_const).nullMeasurableSet

/-- Adding `n` coordinates of one kind, if adding one multiplies `c` by `κ` and raises `m` by `D`. -/
theorem addMany {E : Type} [MeasureSpace E] [SigmaFinite (volume : Measure E)] {g : E → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) {D : ℕ}
    (step : ∀ {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {f : X → ℝ} {c : ℝ}
      {m : ℕ}, 0 ≤ c → Law μ f c m → Law (μ.prod (volume : Measure E)) (fun w => f w.1 + g w.2)
        (κ*c) (m+D)) (n : ℕ) :
    ∀ {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {f : X → ℝ} {c : ℝ} {m : ℕ},
      0 ≤ c → Law μ f c m →
      Law (μ.prod (volume : Measure (Fin n → E))) (fun w => f w.1 + ∑ i, g (w.2 i))
        (κ^n*c) (m+D*n) := by
  induction n with
  | zero =>
    intro X _ μ _ f c m hc L
    have h : MeasurePreserving Prod.fst (μ.prod (volume : Measure (Fin 0 → E))) μ := by
      have : IsProbabilityMeasure (volume : Measure (Fin 0 → E)) :=
        ⟨by rw [volume_pi, Measure.pi_univ]; simp⟩
      exact measurePreserving_fst
    simpa using L.preserving h (f := fun w => f w.1) fun _ => rfl
  | succ n ih =>
    intro X _ μ _ f c m hc L
    have T := ih (mul_nonneg hκ hc) (step hc L)
    have e1 := (MeasurePreserving.id μ).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E) 0)
    have e2 := (measurePreserving_prodAssoc μ (volume : Measure E)
      (volume : Measure (Fin n → E))).symm
    have := T.preserving (e2.comp e1) (f := fun w => f w.1 + ∑ i, g (w.2 i)) fun w => by
      rw [Fin.sum_univ_succ, ← add_assoc]
      rfl
    convert this using 1 <;> ring

/-- The volume of the body for `r` real and `s` complex coordinates. -/
theorem volumeFin (r s : ℕ) : Law (volume : Measure ((Fin r → ℝ) × (Fin s → ℂ)))
    (fun w => ∑ i, 1*‖w.1 i‖ + ∑ j, 2*‖w.2 j‖) (2^r*(Real.pi/2)^s) (r+2*s) := by
  -- begin with a point
  have start : Law (Measure.dirac ()) (fun _ : Unit => (0:ℝ)) 1 0 := by
    refine ⟨measurable_const, fun _ => le_rfl, fun t => ?_⟩
    by_cases h : 0 ≤ t <;> simp [φ, h]
  have reals := addMany (g := fun x : ℝ => 1*‖x‖) zero_le_two
    (fun hc L => addReal hc L) r zero_le_one start
  have reals' : Law (volume : Measure (Fin r → ℝ)) (fun w => ∑ i, 1*‖w i‖) (2^r*1) (0+1*r) := by
    refine reals.preserving (e := Prod.mk ()) ⟨measurable_prodMk_left, ?_⟩ fun w => by simp
    exact (Measure.dirac_prod ()).symm
  have := addMany (g := fun z : ℂ => 2*‖z‖) (by positivity : (0:ℝ) ≤ Real.pi/2)
    (fun hc L => addComplex hc L) s (by positivity) reals'
  convert this using 1 <;> ring

/-- Step 1. The volume for arbitrary finite sets of real and of complex coordinates. -/
theorem volumeBody {R S : Type*} [Fintype R] [Fintype S] {t : ℝ} (ht : 0 ≤ t) :
    (volume : Measure ((R → ℝ) × (S → ℂ))) {w | ∑ i, |w.1 i| + 2*∑ j, ‖w.2 j‖ ≤ t} =
      ENNReal.ofReal (2^Fintype.card R*(Real.pi/2)^Fintype.card S*
        t^(Fintype.card R + 2*Fintype.card S)/(Fintype.card R + 2*Fintype.card S).factorial) := by
  obtain ⟨-, -, V⟩ := volumeFin (Fintype.card R) (Fintype.card S)
  have := V t
  rw [φ, ite_eq_left ht] at this
  rw [← this]
  let eR := Fintype.equivFin R
  let eS := Fintype.equivFin S
  have h := (volume_measurePreserving_piCongrLeft (fun _ : R => ℝ) eR.symm).prod
    (volume_measurePreserving_piCongrLeft (fun _ : S => ℂ) eS.symm)
  have mS : MeasurableSet {w : (R → ℝ) × (S → ℂ) | ∑ i, |w.1 i| + 2*∑ j, ‖w.2 j‖ ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.volume_eq_prod, ← h.measure_preimage mS.nullMeasurableSet]
  congr 1
  ext w
  simp only [mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd, one_mul, Finset.mul_sum]
  rw [← eR.symm.sum_comp, ← eS.symm.sum_comp]
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

end Arche.Lessons.NumberFieldUnits.BodyVolume
