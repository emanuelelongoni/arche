import Arche.Lessons.Surfaces.Shared

/-! The area on a sphere, in the sense of geo.surfaces.patch, for the patch of longitude and
colatitude. It is compared with the volume of cones. So it does not change under rotations. -/

namespace Arche.Lessons.Surfaces.Sphere
open Real Set Filter Topology MeasureTheory Shared
open scoped ENNReal
noncomputable section

/-- The parameters: longitude in `(-π,π)` and colatitude in `(0,π)`. -/
def Q : Set Par := Ioo (-π) π ×ˢ Ioo 0 π
/-- Longitude and colatitude on the sphere of radius `R`. -/
def S (R : ℝ) (p : Par) : Vec := (R*sin p.2*cos p.1, R*sin p.2*sin p.1, R*cos p.2)

lemma S_smooth (R : ℝ) : ContDiff ℝ 4 (S R) := by unfold S; fun_prop
lemma S_sq (R : ℝ) (p : Par) : dot (S R p) (S R p) = R^2 := by
  simp [dot,S]
  linear_combination R^2*sin p.2^2*sin_sq_add_cos_sq p.1 + R^2*sin_sq_add_cos_sq p.2

lemma S_du (R : ℝ) (p : Par) : du (S R) p = (R*sin p.2*-sin p.1, R*sin p.2*cos p.1, 0) :=
  (du_eq ((S_smooth R).differentiable (by norm_num) p)).unique
    (((hasDerivAt_cos _).const_mul (R*sin p.2)).prodMk
      (((hasDerivAt_sin _).const_mul (R*sin p.2)).prodMk (hasDerivAt_const _ (R*cos p.2))))
lemma S_dv (R : ℝ) (p : Par) :
    dv (S R) p = (R*cos p.2*cos p.1, R*cos p.2*sin p.1, R*-sin p.2) :=
  (dv_eq ((S_smooth R).differentiable (by norm_num) p)).unique
    ((((hasDerivAt_sin _).const_mul R).mul_const (cos p.1)).prodMk
      ((((hasDerivAt_sin _).const_mul R).mul_const (sin p.1)).prodMk
        ((hasDerivAt_cos _).const_mul R)))

lemma S_gram (R : ℝ) (p : Par) :
    E₁ (S R) p * G₁ (S R) p - F₁ (S R) p^2 = (R^2*sin p.2)^2 := by
  have a := sin_sq_add_cos_sq p.1
  have b := sin_sq_add_cos_sq p.2
  have e : E₁ (S R) p = R^2*sin p.2^2 := by
    unfold E₁; rw [S_du]; simp [dot]; linear_combination R^2*sin p.2^2*a
  have f : F₁ (S R) p = 0 := by unfold F₁; rw [S_du,S_dv]; simp [dot]; ring
  have g : G₁ (S R) p = R^2 := by
    unfold G₁; rw [S_dv]; simp [dot]; linear_combination R^2*cos p.2^2*a + R^2*b
  rw [e,f,g]; ring

lemma S_dens (R : ℝ) {p : Par} (hp : p ∈ Q) : dens (S R) p = R^2*sin p.2 := by
  unfold dens
  rw [S_gram,sqrt_sq (mul_nonneg (sq_nonneg _) (sin_pos_of_mem_Ioo hp.2).le)]

lemma Q_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo

lemma S_patch {R : ℝ} (hR : 0 < R) : Patch (S R) Q where
  smooth := ((S_smooth R).of_le (by norm_num)).contDiffOn
  regular p hp := (independent_iff _ _).mpr (by
    change 0 < dot (W (S R) p) (W (S R) p)
    have := sin_pos_of_mem_Ioo hp.2
    rw [W_sq,S_gram]; positivity)

/-- The patch is injective, and it covers the sphere without the half great circle
`y = 0, x ≤ 0`. -/
lemma S_bij {R : ℝ} (hR : 0 < R) :
    BijOn (S R) Q {x | dot x x = R^2 ∧ ¬(x.2.1 = 0 ∧ x.1 ≤ 0)} := by
  have key : ∀ p ∈ Q, R*cos p.2 = (S R p).2.2 ∧
      Complex.arg ⟨(S R p).1,(S R p).2.1⟩ = p.1 := by
    intro p hp
    refine ⟨rfl,?_⟩
    have := Complex.arg_mul_cos_add_sin_mul_I (r := R*sin p.2)
      (mul_pos hR (sin_pos_of_mem_Ioo hp.2)) (θ := p.1) ⟨hp.1.1,hp.1.2.le⟩
    rw [← this]
    congr 1
    apply Complex.ext <;> simp [S,← Complex.ofReal_cos,← Complex.ofReal_sin]
  refine ⟨fun p hp => ⟨S_sq R p,?_⟩,fun p hp q hq e => ?_,fun x hx => ?_⟩
  · rintro ⟨h1,h2⟩
    have s := mul_pos hR (sin_pos_of_mem_Ioo hp.2)
    change R*sin p.2*sin p.1 = 0 at h1
    change R*sin p.2*cos p.1 ≤ 0 at h2
    have z : sin p.1 = 0 := (mul_eq_zero.mp h1).resolve_left s.ne'
    have c : cos p.1 ≤ 0 := by by_contra! h; linarith [mul_pos s h]
    rcases lt_trichotomy p.1 0 with h | h | h
    · linarith [sin_neg_of_neg_of_neg_pi_lt h hp.1.1]
    · rw [h,cos_zero] at c; linarith
    · linarith [sin_pos_of_pos_of_lt_pi h hp.1.2]
  · obtain ⟨a,b⟩ := key p hp
    obtain ⟨a',b'⟩ := key q hq
    refine Prod.ext (b.symm.trans ((congrArg (fun x : Vec => Complex.arg ⟨x.1,x.2.1⟩) e).trans b')) ?_
    have c : cos p.2 = cos q.2 := mul_left_cancel₀ hR.ne' (by rw [a,a',e])
    exact injOn_cos ⟨hp.2.1.le,hp.2.2.le⟩ ⟨hq.2.1.le,hq.2.2.le⟩ c
  · obtain ⟨sq,off⟩ := hx
    unfold dot at sq
    let z : ℂ := ⟨x.1,x.2.1⟩
    have nz : ‖z‖^2 = R^2 - x.2.2^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      change x.1*x.1+x.2.1*x.2.1 = _; linarith
    have z0 : z ≠ 0 := by
      intro h
      exact off ⟨congrArg Complex.im h,(congrArg Complex.re h).le⟩
    have zp := norm_pos_iff.mpr z0
    have lt : x.2.2^2 < R^2 := by nlinarith
    have bd := abs_lt_of_sq_lt_sq' lt hR.le
    have h1 : -1 < x.2.2/R := by rw [lt_div_iff₀ hR]; linarith [bd.1]
    have h2 : x.2.2/R < 1 := by rw [div_lt_iff₀ hR]; linarith [bd.2]
    have sn : R*sin (arccos (x.2.2/R)) = ‖z‖ := by
      rw [sin_arccos,← sqrt_sq zp.le,nz]
      have : R^2-x.2.2^2 = R^2*(1-(x.2.2/R)^2) := by field_simp
      rw [this,sqrt_mul (sq_nonneg R),sqrt_sq hR.le]
    refine ⟨(Complex.arg z,arccos (x.2.2/R)),⟨⟨Complex.neg_pi_lt_arg z,?_⟩,?_,?_⟩,?_⟩
    · refine lt_of_le_of_ne (Complex.arg_le_pi z) fun h => ?_
      obtain ⟨a,b⟩ := Complex.arg_eq_pi_iff.mp h
      exact off ⟨b,le_of_lt a⟩
    · exact arccos_pos.mpr h2
    · refine lt_of_le_of_ne (arccos_le_pi _) fun h => ?_
      rw [arccos_eq_pi] at h; linarith
    · unfold S
      dsimp only
      rw [sn,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg,cos_arccos h1.le h2.le]
      ext <;> simp [z]
      field_simp

/-- The area of the part of the sphere in `A`, by the definition of geo.surfaces.patch. -/
def area (R : ℝ) (A : Set Vec) : ℝ := ∫ p in Q ∩ S R ⁻¹' A, dens (S R) p

/-! ### Spherical coordinates and cones -/

lemma spherical (f : Vec → ℝ≥0∞) (hf : Measurable f) : ∫⁻ x, f x =
    ∫⁻ φ in Ioo (-π) π, ∫⁻ t in Ioo 0 π, ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal (r^2*sin t) * f (S r (φ,t)) := by
  let g (φ : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
    if 0 < q.2 then ENNReal.ofReal q.2 * f (q.2*cos φ,q.2*sin φ,q.1) else 0
  have hg : Measurable (fun x : ℝ × ℝ × ℝ => g x.1 x.2) :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) (by fun_prop)
  have a : ∫⁻ x, f x = ∫⁻ z : ℝ, ∫⁻ q : ℝ × ℝ, f (q.1,q.2,z) := by
    rw [← (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).lintegral_comp hf]
    rw [Measure.volume_eq_prod,lintegral_prod_symm' _ (by fun_prop)]
    rfl
  have b : ∀ z : ℝ, ∫⁻ q : ℝ × ℝ, f (q.1,q.2,z) =
      ∫⁻ φ in Ioo (-π) π, ∫⁻ ρ, g φ (z,ρ) := by
    intro z
    rw [← lintegral_comp_polarCoord_symm]
    change ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, _ = _
    rw [Measure.volume_eq_prod,setLIntegral_prod_symm]
    · refine lintegral_congr fun φ => ?_
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun ρ => ?_
      by_cases h : 0 < ρ <;> simp [g,h,indicator,polarCoord]
    · simp only [polarCoord_symm_apply]
      fun_prop
  have c : ∀ φ : ℝ, ∫⁻ z, ∫⁻ ρ, g φ (z,ρ) = ∫⁻ t in Ioo 0 π, ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal (r^2*sin t) * f (S r (φ,t)) := by
    intro φ
    have m : Measurable (g φ) := hg.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_prod _ m.aemeasurable,← Measure.volume_eq_prod,
      ← lintegral_comp_polarCoord_symm]
    change ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, _ = _
    rw [Measure.volume_eq_prod,setLIntegral_prod_symm]
    · rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases h : t ∈ Ioo 0 π
      · have h' : t ∈ Ioo (-π) π := ⟨by linarith [h.1,pi_pos],h.2⟩
        rw [indicator_of_mem h',indicator_of_mem h]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have s := sin_pos_of_mem_Ioo h
        have hr' : 0 < r := hr
        simp only [polarCoord_symm_apply,g,ite_eq_left (mul_pos hr' s),smul_eq_mul]
        rw [← mul_assoc,← ENNReal.ofReal_mul hr'.le]
        congr 2
        ring
      · rw [indicator_of_notMem h]
        by_cases h' : t ∈ Ioo (-π) π
        · rw [indicator_of_mem h']
          rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi]
          · simp
          · intro r hr
            have hr' : 0 < r := hr
            have t0 : t ≤ 0 := by by_contra! k; exact h ⟨k,h'.2⟩
            have s := sin_nonpos_of_nonpos_of_neg_pi_le t0 h'.1.le
            have : ¬ 0 < r*sin t := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr'.le s)
            simp only [polarCoord_symm_apply,g,ite_eq_right this,smul_zero]
        · rw [indicator_of_notMem h']
    · have m' : Measurable fun p : ℝ × ℝ => g φ (polarCoord.symm p) := by
        simp only [polarCoord_symm_apply]
        exact m.comp (by fun_prop)
      exact ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).smul m').aemeasurable
  rw [a]
  simp only [b]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun φ => c φ
  · have m : Measurable (fun x : (ℝ × ℝ) × ℝ => g x.1.2 (x.1.1,x.2)) :=
      hg.comp (by fun_prop : Measurable fun x : (ℝ × ℝ) × ℝ => (x.1.2,x.1.1,x.2))
    exact m.lintegral_prod_right'.aemeasurable

/-- The open unit ball. -/
def B : Set Vec := {x | dot x x < 1}
lemma dot_cont : Continuous fun x : Vec => dot x x := by unfold dot; fun_prop
lemma B_open : IsOpen B := isOpen_lt dot_cont continuous_const

/-- A set that contains with a point the open ray from `0` through it. -/
def Cone (A : Set Vec) : Prop := ∀ r : ℝ, 0 < r → ∀ x, r • x ∈ A ↔ x ∈ A

lemma S_smul (r R : ℝ) (p : Par) : r • S R p = S (r*R) p := by
  ext <;> simp [S] <;> ring

lemma third : ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal (r^2) = ENNReal.ofReal (1/3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
    norm_num
  · exact ((continuous_pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact Eventually.of_forall fun r => sq_nonneg r

/-- Along one ray. -/
lemma ray {A : Set Vec} (cone : Cone A) (φ : ℝ) (t : ℝ) : ∫⁻ r in Ioi (0:ℝ),
    ENNReal.ofReal (r^2*sin t) * (A ∩ B).indicator 1 (S r (φ,t)) =
    ENNReal.ofReal (1/3) * (ENNReal.ofReal (sin t) * A.indicator 1 (S 1 (φ,t))) := by
  rw [← third,← lintegral_mul_const _ (by fun_prop),← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r => ?_
  by_cases h : 0 < r
  · have e : S r (φ,t) = r • S 1 (φ,t) := by rw [S_smul,mul_one]
    have inA : S r (φ,t) ∈ A ↔ S 1 (φ,t) ∈ A := by rw [e]; exact cone r h _
    have inB : S r (φ,t) ∈ B ↔ r < 1 := by
      change dot _ _ < 1 ↔ _
      rw [S_sq]
      constructor
      · intro k; nlinarith
      · intro k; nlinarith
    by_cases h1 : r < 1 <;> by_cases h2 : S 1 (φ,t) ∈ A <;>
      simp [indicator,h,h1,h2,inA,inB,ENNReal.ofReal_mul (sq_nonneg r)]
  · simp [indicator,h]

/-- The cone over a part of the sphere has a third of the area as its volume. -/
lemma volume_cone {A : Set Vec} (hA : MeasurableSet A) (cone : Cone A) :
    volume (A ∩ B) = ENNReal.ofReal (1/3) *
      ∫⁻ p in Q ∩ S 1 ⁻¹' A, ENNReal.ofReal (sin p.2) := by
  have mS : Measurable (S 1) := (S_smooth 1).continuous.measurable
  have mI : Measurable (A.indicator (1 : Vec → ℝ≥0∞)) := measurable_one.indicator hA
  rw [← lintegral_indicator_one (hA.inter B_open.measurableSet),
    spherical _ (measurable_one.indicator (hA.inter B_open.measurableSet))]
  simp only [ray cone]
  have meas : Measurable fun p : Par => ENNReal.ofReal (sin p.2) * A.indicator 1 (S 1 p) :=
    (by fun_prop : Measurable fun p : Par => ENNReal.ofReal (sin p.2)).mul (mI.comp mS)
  let F (p : Par) : ℝ≥0∞ := ENNReal.ofReal (sin p.2) * A.indicator 1 (S 1 p)
  have mF : Measurable F := meas
  have step (φ : ℝ) : ∫⁻ t in Ioo 0 π, ENNReal.ofReal (1/3) * F (φ,t) =
      ENNReal.ofReal (1/3) * ∫⁻ t in Ioo 0 π, F (φ,t) :=
    lintegral_const_mul _ (mF.comp measurable_prodMk_left)
  have whole : ∫⁻ p in Q, F p = ∫⁻ φ in Ioo (-π) π, ∫⁻ t in Ioo 0 π, F (φ,t) :=
    setLIntegral_prod F mF.aemeasurable
  change ∫⁻ φ in Ioo (-π) π, ∫⁻ t in Ioo 0 π, ENNReal.ofReal (1/3) * F (φ,t) = _
  simp only [step]
  rw [lintegral_const_mul _ mF.lintegral_prod_right',← whole,inter_comm,
    ← Measure.restrict_restrict (mS hA),← lintegral_indicator (mS hA)]
  congr 1
  refine lintegral_congr fun p => ?_
  by_cases h : S 1 p ∈ A <;> simp [F,indicator,h]

/-- For a cone `A` the area of its part of the sphere is `3R²` times the volume of its part of
the unit ball. -/
theorem area_cone {R : ℝ} (hR : 0 < R) {A : Set Vec} (hA : MeasurableSet A) (cone : Cone A) :
    area R A = 3*R^2*volume.real (A ∩ B) := by
  have mS : Measurable (S 1) := (S_smooth 1).continuous.measurable
  have mQ : MeasurableSet (Q ∩ S 1 ⁻¹' A) := Q_open.measurableSet.inter (mS hA)
  have same : Q ∩ S R ⁻¹' A = Q ∩ S 1 ⁻¹' A := by
    ext p
    have e : S R p = R • S 1 p := by rw [S_smul,mul_one]
    change (_ ∧ S R p ∈ A) ↔ (_ ∧ S 1 p ∈ A)
    rw [e,cone R hR]
  unfold area
  rw [same,setIntegral_congr_fun mQ fun p hp => S_dens R hp.1,integral_const_mul,
    Measure.real,volume_cone hA cone,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
    integral_eq_lintegral_of_nonneg_ae]
  · ring
  · filter_upwards [ae_restrict_mem mQ] with p hp using (sin_pos_of_mem_Ioo hp.1.2).le
  · exact (by fun_prop : Continuous fun p : Par => sin p.2).aestronglyMeasurable

instance haar : (volume : Measure Vec).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod
    ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure

lemma B_pos : volume B ≠ 0 :=
  (B_open.measure_pos volume ⟨0,by simp [B,dot]⟩).ne'
lemma B_fin : volume B ≠ ∞ := by
  refine (lt_of_le_of_lt (measure_mono ?_) (Metric.isBounded_closedBall (x := (0:Vec))
    (r := 1)).measure_lt_top).ne
  intro x hx
  change dot x x < 1 at hx
  unfold dot at hx
  rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_) <;> rw [Real.norm_eq_abs,abs_le] <;> constructor <;>
    nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2]

/-- The area does not change under rotations and reflections. -/
theorem area_invariant {R : ℝ} (hR : 0 < R) {A : Set Vec} (hA : MeasurableSet A) (cone : Cone A)
    (g : Vec →ₗ[ℝ] Vec) (iso : ∀ x, dot (g x) (g x) = dot x x) : area R (g ⁻¹' A) = area R A := by
  have inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply dot_eq_zero
    rw [← iso,hx]; simp [dot]
  have det : LinearMap.det g ≠ 0 := by
    intro h
    exact (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.mpr inj)
  have gB : g ⁻¹' B = B := by ext x; change dot _ _ < 1 ↔ dot _ _ < 1; rw [iso]
  have one : ENNReal.ofReal |(LinearMap.det g)⁻¹| = 1 := by
    have h := Measure.addHaar_preimage_linearMap volume det B
    rw [gB] at h
    exact (ENNReal.mul_eq_right B_pos B_fin).mp h.symm
  have cg : Continuous g := g.continuous_of_finiteDimensional
  rw [area_cone hR (cg.measurable hA) (fun r hr x => by
    change g (r • x) ∈ A ↔ g x ∈ A; rw [map_smul]; exact cone r hr _),area_cone hR hA cone]
  have h := Measure.addHaar_preimage_linearMap volume det (A ∩ B)
  rw [one,one_mul,preimage_inter,gB] at h
  rw [Measure.real,Measure.real,h]

end
end Arche.Lessons.Surfaces.Sphere
