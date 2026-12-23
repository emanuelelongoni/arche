import Mathlib
import Arche.Lessons.Pde.Maximum
open MeasureTheory Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Pde.PoissonBall
open Arche.Lessons.Pde.MeanValue
variable {n : ℕ}
def K (x θ : E n) := (1-‖x‖^2)/‖x-θ‖^n
def p (n : ℕ) := -(n:ℝ)/2
def pot (θ x : E n) :=
  if p n + 1 = 0 then Real.log (‖x-θ‖^2) else (‖x-θ‖^2)^(p n+1)/(p n+1)
def dir (v : E n) (f : E n → ℝ) (x : E n) := fderiv ℝ f x v

lemma dp {x θ : E n} (h : x ≠ θ) (v : E n) :
    dir v (pot θ) x = 2 * (‖x-θ‖^2)^(p n) * ⟪x-θ,v⟫ := by
  have a := ((show HasFDerivAt (fun y : E n => y) (ContinuousLinearMap.id ℝ _) x from hasFDerivAt_id x).sub_const θ).norm_sq
  have nz : ‖x-θ‖^2 ≠ 0 := by simp [sub_ne_zero.mpr h]
  unfold dir pot
  by_cases z : p n + 1 = 0
  · simp only [ite_eq_left z]
    rw [(a.log nz).fderiv,show p n = -1 by linarith]
    simp [innerSL_apply_apply,inner_sub_left,Real.rpow_neg_one]
    ring
  simp only [ite_eq_right z,div_eq_mul_inv]
  rw [((a.rpow_const (p := p n + 1) (Or.inl nz)).mul_const _).fderiv]
  simp [innerSL_apply_apply,inner_sub_left]
  field_simp

lemma potSmooth {x θ : E n} (h : x ≠ θ) : ContDiffAt ℝ 3 (pot θ) x := by
  have nz : ‖x-θ‖^2 ≠ 0 := by simp [sub_ne_zero.mpr h]
  unfold pot
  have c : ContDiffAt ℝ 3 (fun y => ‖y-θ‖^2) x :=
    ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  split_ifs
  · exact c.log nz
  exact (c.rpow_const_of_ne nz).div_const _

lemma lapPot {x θ : E n} (h : x ≠ θ) : ∑ i, D (D (pot θ) i) i x = 0 := by
  let t := ‖x-θ‖^2
  have nz : t ≠ 0 := by simp [t,sub_ne_zero.mpr h]
  have term (i : Fin n) : D (D (pot θ) i) i x =
      2 * t^(p n) + (4 * p n * (t^(p n) / t)) * ((x-θ) i)^2 := by
    have eq : D (pot θ) i =ᶠ[𝓝 x] fun y => 2 * (‖y-θ‖^2)^(p n) * ⟪y-θ,e i⟫ := by
      filter_upwards [isOpen_ne.mem_nhds h] with y hy
      exact dp hy _
    have a := (show HasFDerivAt (fun y : E n => y) (ContinuousLinearMap.id ℝ _) x from hasFDerivAt_id x).sub_const θ
    have d := ((a.norm_sq.rpow_const (p := p n) (Or.inl nz)).const_mul 2).mul
      (a.inner ℝ (hasFDerivAt_const (𝕜 := ℝ) (e i) x))
    change fderiv ℝ (D (pot θ) i) x (e i) = _
    erw [eq.fderiv_eq,d.fderiv]
    simp [e,innerSL_apply_apply,EuclideanSpace.inner_single_right,fderivInnerCLM_apply,
      Real.rpow_sub_one (show ‖x-θ‖^2 ≠ 0 from nz),t]
    ring
  simp_rw [term,Finset.sum_add_distrib,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 2 * ((n:ℝ) * t ^ p n) + 4 * p n * (t ^ p n / t) * t = 0
  unfold p
  field_simp
  ring

lemma dSmooth {x v : E n} {f : E n → ℝ} {k : WithTop ℕ∞}
    (h : ContDiffAt ℝ (k+1) f x) : ContDiffAt ℝ k (dir v f) x :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma commute {x : E n} {f : E n → ℝ} (h : ContDiffAt ℝ 2 f x) (v w : E n) :
    dir v (dir w f) x = dir w (dir v f) x := by
  have a := (h.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  unfold dir
  rw [fderiv_clm_apply a (differentiableAt_const w),fderiv_clm_apply a (differentiableAt_const v)]
  simpa using (h.isSymmSndFDerivAt (by simp)).eq v w

lemma lapDir {x θ : E n} (h : x ≠ θ) (v : E n) :
    ∑ i, D (D (dir v (pot θ)) i) i x = 0 := by
  have s (i : Fin n) : D (D (dir v (pot θ)) i) i x = dir v (D (D (pot θ) i) i) x := by
    have eq : D (dir v (pot θ)) i =ᶠ[𝓝 x] dir v (D (pot θ) i) := by
      filter_upwards [isOpen_ne.mem_nhds h] with y hy
      exact commute ((potSmooth hy).of_le (by decide)) _ _
    change fderiv ℝ (D (dir v (pot θ)) i) x (e i) = _
    rw [eq.fderiv_eq]
    exact commute (dSmooth (k := 2) (potSmooth h)) _ _
  have z : (fun y => ∑ i, D (D (pot θ) i) i y) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds h] with y hy
    exact lapPot hy
  have a (i : Fin n) : DifferentiableAt ℝ (D (D (pot θ) i) i) x :=
    (dSmooth (v := e i) (k := 1) (dSmooth (v := e i) (k := 2) (potSmooth h))).differentiableAt one_ne_zero
  have b := z.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum (fun i _ => a i),fderiv_const_apply] at b
  simp_rw [s,dir,← sum_apply,b]
  rfl

lemma sep {x θ : E n} (hx : x ∈ B n) (hθ : ‖θ‖ = 1) : x ≠ θ := by
  rintro rfl
  simp [B,hθ] at hx

lemma splitK {x θ : E n} (h : x ≠ θ) (ht : ‖θ‖ = 1) :
    K x θ = (if p n+1 = 0 then -1 else 0) - (p n+1)*pot θ x - dir θ (pot θ) x := by
  have nz : ‖x-θ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have a : (‖x-θ‖^2)^p n = (‖x-θ‖^n)⁻¹ := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _),show (↑(2:ℕ) : ℝ) * p n = -(n:ℝ) by
      unfold p; push_cast; ring,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  have b : 1-‖x‖^2 = -‖x-θ‖^2-2*⟪x-θ,θ⟫ := by
    have e' := norm_add_sq_real (x-θ) θ
    rw [sub_add_cancel,ht] at e'
    linarith
  have c : (if p n+1 = 0 then (-1:ℝ) else 0) - (p n+1)*pot θ x =
      -(‖x-θ‖^2)^p n * ‖x-θ‖^2 := by
    rw [neg_mul,← Real.rpow_add_one (pow_ne_zero 2 nz)]
    unfold pot
    split_ifs with z
    · simp [z]
    field_simp
    ring
  rw [c,dp h,a,K,b]
  ring

lemma harmScale {f : E n → ℝ} (hf : Harm (B n) f) (c : ℝ) :
    Harm (B n) (fun x => c * f x) := by
  intro x hx
  refine ⟨contDiffAt_const.mul (hf x hx).1,?_⟩
  have a (i : Fin n) : D (D (fun z => c * f z) i) i x = c * D (D f i) i x := by
    have eq : D (fun z => c * f z) i =ᶠ[𝓝 x] fun z => c * D f i z := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      unfold D
      rw [(((hf y hy).1.differentiableAt (by decide)).hasFDerivAt.const_mul c).fderiv]
      rfl
    have d : DifferentiableAt ℝ (D f i) x :=
      (dSmooth (k := 1) (v := e i) (hf x hx).1).differentiableAt one_ne_zero
    change fderiv ℝ (D (fun z => c * f z) i) x (e i) = _
    rw [eq.fderiv_eq,(d.hasFDerivAt.const_mul c).fderiv]
    rfl
  simp_rw [a,← Finset.mul_sum,(hf x hx).2,mul_zero]

/-- ana.pde.poisson-ball.proof, step 1. Decompose the unnormalized weight
into a radial potential and its directional derivative. -/
theorem kernel {θ : E n} (ht : ‖θ‖ = 1) : Harm (B n) (fun x => K x θ) := by
  have a : Harm (B n) (pot θ) := fun x hx =>
    ⟨(potSmooth (sep hx ht)).of_le (by decide),lapPot (sep hx ht)⟩
  have b : Harm (B n) (dir θ (pot θ)) := fun x hx =>
    ⟨dSmooth (k := 2) (potSmooth (sep hx ht)),lapDir (sep hx ht) θ⟩
  let c : ℝ := if p n+1 = 0 then -1 else 0
  have hc : Harm (B n) (fun _ => c) := by
    intro x _
    refine ⟨contDiffAt_const,?_⟩
    unfold D
    simp
  have hh := Maximum.harmSub (Maximum.harmSub hc (harmScale a (p n+1))
    isOpen_ball) b isOpen_ball
  intro x hx
  have eq : (fun y => K y θ) =ᶠ[𝓝 x] ((fun _ => c) -
      (fun z => (p n+1)*pot θ z) - dir θ (pot θ)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact splitK (sep hy ht) ht
  refine ⟨(hh x hx).1.congr_of_eventuallyEq eq,?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hh x hx).2
  have d : D (fun y => K y θ) i =ᶠ[𝓝 x] D ((fun _ => c) -
      (fun z => (p n+1)*pot θ z) - dir θ (pot θ)) i :=
    (eq.fderiv (𝕜 := ℝ)).mono fun _ h => congrArg (· (e i)) h
  exact congrArg (· (e i)) (d.fderiv_eq (𝕜 := ℝ))

section Param
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {g : S n → ℝ} {f : E n → E n → F}
def J (g : S n → ℝ) (f : E n → E n → F) (x : E n) :=
  ∫ θ : S n, g θ • f θ x ∂σ n

def Regular (m : ℕ) (f : E n → E n → F) :=
  ∀ (θ : S n) (x : E n), x ∈ B n → ContDiffAt ℝ m (Function.uncurry f) (θ.val,x)

lemma regD {m : ℕ} (h : Regular (m+1) f) :
    Regular m (fun θ => fderiv ℝ (f θ)) := by
  intro θ x hx
  have a : ContDiffAt ℝ (↑m+1) (Function.uncurry
      (fun z : E n × E n => f z.1)) ((θ.val,x),x) := by
    have d := h θ x hx
    push_cast at d
    exact d.comp (f := fun z : (E n × E n) × E n => (z.1.1,z.2)) _ (show ContDiffAt ℝ (↑m+1) (fun z : (E n × E n) × E n =>
      (z.1.1,z.2)) ((θ.val,x),x) by fun_prop)
  exact a.fderiv (g := Prod.snd) contDiffAt_snd le_rfl

lemma regC {m : ℕ} (h : Regular m f) (cg : Continuous g) :
    ContinuousOn (fun z : E n × S n => g z.2 • f z.2 z.1) (B n ×ˢ univ) := by
  intro z hz
  exact ((cg.comp continuous_snd).continuousAt.smul
    ((h z.2 z.1 hz.1).continuousAt.comp (f := fun z : E n × S n => (z.2.val,z.1))
      (show ContinuousAt (fun z : E n × S n => (z.2.val,z.1)) z by fun_prop))).continuousWithinAt

lemma regI {m : ℕ} (h : Regular m f) (cg : Continuous g) {x : E n} (hx : x ∈ B n) :
    Integrable (fun θ : S n => g θ • f θ x) (σ n) := by
  have c : Continuous (fun θ : S n => g θ • f θ x) := by
    rw [continuous_iff_continuousAt]
    intro θ
    exact cg.continuousAt.smul ((h θ x hx).continuousAt.comp (f := fun z : S n => (z.val,x))
      (show ContinuousAt (fun z : S n => (z.val,x)) θ by fun_prop))
  exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


lemma under {m : ℕ} (h : Regular (m+1) f) (cg : Continuous g) {x : E n} (hx : x ∈ B n) :
    HasFDerivAt (J g f) (J g (fun θ => fderiv ℝ (f θ)) x) x := by
  let G := fun (y : E n) (θ : S n) => g θ • f θ y
  have d (θ : S n) (y) (hy : y ∈ B n) :
      HasFDerivAt (fun z => G z θ) (g θ • fderiv ℝ (f θ.val) y) y := by
    have a : ContDiffAt ℝ (↑(m+1:ℕ)) (f θ.val) y :=
      (h θ y hy).comp y (show ContDiffAt ℝ (↑(m+1:ℕ)) (fun z => (θ.val,z)) y by fun_prop)
    exact (a.differentiableAt (by simp)).hasFDerivAt.const_smul _
  have dc : ContinuousOn (fun z : E n × S n => fderiv ℝ (fun y => G y z.2) z.1)
      (B n ×ˢ univ) :=
    (regC (regD h) cg).congr fun z hz => (d z.2 z.1 hz.1).fderiv
  have q := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := σ n) (F := G)
    (isOpen_ball.mem_nhds hx) isCompact_univ MeasurableSet.univ (measure_ne_top _ _)
    Subset.rfl (regC h cg) (fun θ _ y hy => (d θ y hy).differentiableAt.differentiableWithinAt) dc
  simp only [Measure.restrict_univ,fun θ => (d θ x hx).fderiv] at q
  exact q

lemma smoothJ {m : ℕ} (h : Regular m f) (cg : Continuous g) :
    ContDiffOn ℝ m (J g f) (B n) := by
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero,continuousOn_iff_continuous_domRestrict]
    have c : Continuous (Function.uncurry (fun x : B n => fun θ : S n => g θ • f θ x)) := by
      rw [continuous_iff_continuousAt]
      intro z
      exact (cg.comp continuous_snd).continuousAt.smul ((h z.2 z.1 z.1.property).continuousAt.comp (f := fun z : B n × S n => (z.2.val,z.1.val))
        (show ContinuousAt (fun z : B n × S n => (z.2.val,z.1.val)) z by fun_prop))
    let : LocallyCompactSpace (B n) := isOpen_ball.locallyCompactSpace
    have l := continuous_parametric_integral_of_continuous (μ := σ n) c isCompact_univ
    rw [Measure.restrict_univ] at l
    exact l
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun x hx => (under h cg hx).differentiableAt.differentiableWithinAt,
      fun e => by simp at e,(ih (regD h)).congr fun x hx => (under h cg hx).fderiv⟩
end Param

def weight (θ x : E n) := K x θ

lemma regK : Regular 2 (weight (n := n)) := by
  intro θ x hx
  have ne := sub_ne_zero.mpr (sep hx (show ‖θ.val‖ = 1 by simp))
  have a : ContDiffAt ℝ (↑(2:ℕ)) (fun z : E n × E n => ‖z.2 - z.1‖) (θ.val,x) :=
    (contDiffAt_snd.sub contDiffAt_fst).norm ℝ ne
  exact (contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)).div
    (a.pow  n) (pow_ne_zero _ (norm_ne_zero_iff.mpr ne))

lemma applyTwo {f : E n → ℝ} {x : E n} (h : ContDiffAt ℝ 2 f x) (i : Fin n) :
    D (D f i) i x = fderiv ℝ (fderiv ℝ f) x (e i) (e i) := by
  have d := (h.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  unfold D
  rw [fderiv_clm_apply d (differentiableAt_const (e i))]
  simp

set_option maxHeartbeats 800000 in
lemma harmJ {g : S n → ℝ} (cg : Continuous g) :
    Harm (B n) (J g weight) := by
  intro x hx
  have sm : ContDiffAt ℝ 2 (J g weight) x :=
    (smoothJ regK cg).contDiffAt (isOpen_ball.mem_nhds hx)
  refine ⟨sm,?_⟩
  let L := fun θ : S n => g θ • fderiv ℝ (fderiv ℝ (weight θ.val)) x
  have il := regI (regD (regD regK)) cg hx
  have eq : fderiv ℝ (J g weight) =ᶠ[𝓝 x] J g (fun θ => fderiv ℝ (weight θ)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (under regK cg hy).fderiv
  have eq2 : fderiv ℝ (fderiv ℝ (J g weight)) x = ∫ θ, L θ ∂σ n := by
    rw [eq.fderiv_eq]
    exact (under (regD regK) cg hx).fderiv
  have a (i : Fin n) : Integrable (fun θ => L θ (e i)) (σ n) := (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (e i)).integrable_comp il
  have term (i : Fin n) : D (D (J g weight) i) i x = ∫ θ, L θ (e i) (e i) ∂σ n := by
    rw [applyTwo sm,eq2]
    erw [ContinuousLinearMap.integral_apply il (e i),ContinuousLinearMap.integral_apply (a i) (e i)]
  simp_rw [term]
  erw [← integral_finsetSum Finset.univ (fun (i : Fin n) _ => (ContinuousLinearMap.apply ℝ ℝ (e i)).integrable_comp (a i))]
  apply integral_eq_zero_of_ae
  filter_upwards with θ
  have h : Harm (B n) (weight θ.val) := kernel (by simp)
  have z := (h x hx).2
  simp_rw [applyTwo (h x hx).1] at z
  simp [L,← Finset.mul_sum,z]

open Submodule
variable [Nonempty (Fin n)]
def area (n : ℕ) := (n:ℝ) * volume.real (B n)
lemma areaPos : 0 < area n := by
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr inferInstance
  exact mul_pos (by positivity) (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne)

def I (x : E n) := ∫ θ : S n, K x θ.val ∂σ n

lemma radial {x y : E n} (hx : x ∈ B n) (eq : ‖x‖ = ‖y‖) : I x = I y := by
  let L : E n ≃ₗᵢ[ℝ] E n := (ℝ ∙ (x-y))ᗮ.reflection
  have l : L x = y := Submodule.reflection_sub eq
  let f := fun z : E n => (1-‖y‖^2)/(max (1-‖y‖) ‖y-z‖)^n
  have a : ‖y‖ < 1 := by simpa [B,eq] using hx
  have cf : Continuous f := by
    unfold f
    refine continuous_const.div ((continuous_const.max (continuous_const.sub continuous_id).norm).pow n) ?_
    exact fun z => pow_ne_zero _ (lt_of_lt_of_le (sub_pos.mpr a) (le_max_left _ _)).ne'
  have fix (z : E n) (hz : ‖z‖ = 1) : f z = K y z := by
    have d := norm_sub_norm_le z y
    rw [hz,norm_sub_rev] at d
    simp [f,K,max_eq_right d]
  have e' : (fun r : ℝ => ∫ z in ball 0 r, f (L z)) =
      fun r : ℝ => ∫ z in ball 0 r, f z := by
    funext r
    rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
    refine Eq.trans ?_ (L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
      ((ball 0 r).indicator f))
    apply integral_congr_ae
    filter_upwards with z
    simp [indicator]
  have d := polarDerivative (fun z => f (L z)) (cf.comp L.continuous) one_pos
  rw [e'] at d
  have s := d.unique (polarDerivative f cf one_pos)
  simp only [one_pow,one_mul,surface,one_smul] at s
  simpa only [I,fun θ : S n => fix θ.val (by simp),
    fun θ : S n => fix (L θ.val) (by simp),K,← l,← map_sub,L.norm_map] using s

omit [Nonempty (Fin n)] in
lemma areaEq : (σ n).real univ = area n := by
  simp [σ,Measure.toSphere_real_apply_univ,area,B]

/-- ana.pde.poisson-ball.proof, step 2. Integrating the unnormalized kernel
gives the sphere area, hence the normalized weights have total mass one. -/
theorem total {x : E n} (hx : x ∈ B n) : I x = area n := by
  have zero : I (0 : E n) = area n := by simp [I,K,area,B]
  by_cases z : x = 0
  · exact z ▸ zero
  have eq : I (n := n) = J (fun _ => 1) weight := by ext y; simp [I,J,weight]
  have hi : Harm (B n) (I (n := n)) := eq.symm ▸ harmJ continuous_const
  have pr := norm_pos_iff.mpr z
  have inc : closedBall (0:E n) ‖x‖ ⊆ B n :=
    closedBall_subset_ball (by simpa [B] using hx)
  have m := (means isOpen_ball hi pr inc).2
  have c (θ : S n) : I (0+‖x‖ • θ.val) = I x := by
    symm
    exact radial hx (by simp [norm_smul])
  unfold surface at m
  simp_rw [c,integral_const,smul_eq_mul,areaEq,zero] at m
  exact mul_left_cancel₀ areaPos.ne' m

def W (g : S n → ℝ) (x : E n) := (area n)⁻¹ * J g weight x

omit [Nonempty (Fin n)] in
lemma Wform (g : S n → ℝ) (x : E n) :
    W g x = ∫ θ : S n, ((area n)⁻¹ * K x θ.val) * g θ ∂σ n := by
  simp only [W,J,weight,smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  ring

omit [Nonempty (Fin n)] in
lemma Kpos {x : E n} (hx : x ∈ B n) (θ : E n) : 0 ≤ K x θ := by
  have a : ‖x‖ < 1 := by simpa [B] using hx
  exact div_nonneg (by nlinarith [norm_nonneg x]) (by positivity)

omit [Nonempty (Fin n)] in
lemma intK {x : E n} (hx : x ∈ B n) :
    Integrable (fun θ : S n => K x θ.val) (σ n) := by
  simpa [weight] using regI regK (continuous_const (y := (1:ℝ))) hx

lemma errorBound {x : E n} (hx : x ∈ B n) {g : S n → ℝ} (cg : Continuous g)
    (a : S n) {M δ ε : ℝ} (pd : 0 < δ) (hg : ∀ θ, |g θ| ≤ M)
    (small : ∀ θ : S n, dist θ a < δ → |g θ - g a| ≤ ε) (pe : 0 < ε)
    (near : dist x a.val < δ/2) :
    |W g x - g a| ≤ ε + 2*M*((1-‖x‖^2)/(δ/2)^n) := by
  let c := 2*M*((1-‖x‖^2)/(δ/2)^n)
  have pm := (abs_nonneg _).trans (hg a)
  have nx : 0 ≤ 1 - ‖x‖^2 := by
    have l : ‖x‖ < 1 := by simpa [B] using hx
    nlinarith [norm_nonneg x]
  have pc : 0 ≤ c := by unfold c; positivity
  have point (θ : S n) : |(g θ - g a) * K x θ.val| ≤ ε*K x θ.val + c := by
    rw [abs_mul,abs_of_nonneg (Kpos hx _)]
    by_cases h : dist θ a < δ
    · exact (mul_le_mul_of_nonneg_right (small θ h) (Kpos hx _)).trans (le_add_of_nonneg_right pc)
    have l : δ/2 ≤ ‖x-θ.val‖ := by
      rw [← dist_eq_norm,dist_comm]
      change ¬dist θ.val a.val < δ at h
      linarith [dist_triangle θ.val x a.val]
    refine le_add_of_nonneg_of_le (mul_nonneg pe.le (Kpos hx _)) ?_
    exact mul_le_mul ((abs_sub _ _).trans (by linarith [hg θ,hg a]))
      (div_le_div_of_nonneg_left nx (by positivity) (pow_le_pow_left₀ (by positivity) l n))
      (Kpos hx _) (by positivity)

  have ik := intK hx
  have ig : Integrable (fun θ : S n => g θ * K x θ.val) (σ n) := regI regK cg hx
  have ig' := ik.const_mul (g a)
  have bd := (abs_integral_le_integral_abs (μ := σ n)
    (f := fun θ : S n => g θ * K x θ.val - g a * K x θ.val)).trans
    (integral_mono (ig.sub ig').abs ((ik.const_mul ε).add (integrable_const c))
      (fun θ => by simpa [sub_mul] using point θ))
  erw [integral_sub ig ig',integral_add (ik.const_mul ε) (integrable_const c)] at bd
  rw [integral_const_mul (g a),integral_const_mul ε,integral_const,smul_eq_mul,areaEq] at bd
  change |J g weight x - g a * I x| ≤ ε * I x + area n * c at bd
  rw [total hx] at bd
  apply le_of_mul_le_mul_left _ (areaPos (n := n))
  rw [← abs_of_pos (areaPos (n := n)),← abs_mul]
  simp only [abs_of_pos areaPos,W,mul_sub,mul_inv_cancel_left₀ areaPos.ne']
  rw [mul_comm (area n) (g a),mul_add,mul_comm (area n) ε]
  exact bd

open Classical in
def extG (g : S n → ℝ) (x : E n) := if h : x ∈ S n then g ⟨x,h⟩ else W g x

omit [Nonempty (Fin n)] in
lemma extInside (g : S n → ℝ) {x : E n} (hx : x ∈ B n) : extG g x = W g x := by
  have a : x ∉ S n := by simp [S,(show ‖x‖ < 1 by simpa [B] using hx).ne]
  rw [extG,dite_eq_right a]

omit [Nonempty (Fin n)] in
lemma extHarm {g : S n → ℝ} (cg : Continuous g) : Harm (B n) (extG g) := by
  have hh : Harm (B n) (W g) := harmScale (harmJ cg) _
  intro x hx
  have eq : extG g =ᶠ[𝓝 x] W g := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact extInside _ hy
  refine ⟨(hh x hx).1.congr_of_eventuallyEq eq,?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hh x hx).2
  have d : D (extG g) i =ᶠ[𝓝 x] D (W g) i :=
    (eq.fderiv (𝕜 := ℝ)).mono fun _ h => congrArg (· (e i)) h
  exact congrArg (· (e i)) (d.fderiv_eq (𝕜 := ℝ))

lemma extCont {g : S n → ℝ} (cg : Continuous g) :
    ContinuousOn (extG g) (closedBall 0 1) := by
  intro x hx
  by_cases h : x ∈ B n
  · exact (extHarm cg x h).1.continuousAt.continuousWithinAt
  have nx : ‖x‖ = 1 := le_antisymm (by simpa using hx) (by simpa [B] using h)
  let a : S n := ⟨x,by simp [S,nx]⟩
  have ex : extG g x = g a := by simp [extG,a,S,nx]
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
  rw [Metric.continuousWithinAt_iff]
  intro ε pe
  obtain ⟨δ,pd,hd⟩ := Metric.continuous_iff.mp cg a (ε/2) (half_pos pe)
  let b := fun y : E n => 2*M*((1-‖y‖^2)/(δ/2)^n)
  have cb : Continuous b := by unfold b; fun_prop
  obtain ⟨r,pr,hr⟩ := Metric.continuous_iff.mp cb x (ε/2) (half_pos pe)
  refine ⟨min (δ/2) r,by positivity,fun y hy dy => ?_⟩
  rw [ex]
  have near := (lt_min_iff.mp dy).1
  by_cases sy : y ∈ S n
  · rw [extG,dite_eq_left sy]
    exact (hd ⟨y,sy⟩ (show dist y x < δ by linarith)).trans (by linarith)
  have iy : y ∈ B n := mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hy)
    (fun e => sy (mem_sphere.mpr e)))
  rw [extInside g iy,Real.dist_eq]
  have l := errorBound iy cg a pd (fun θ => hM θ (mem_univ _))
    (fun θ d => by simpa [Real.dist_eq] using (hd θ d).le) (half_pos pe) near
  have bx : b x = 0 := by simp [b,nx]
  have q := hr y (lt_min_iff.mp dy).2
  rw [Real.dist_eq,bx,sub_zero] at q
  exact l.trans_lt (show ε/2 + b y < ε by linarith [le_abs_self (b y)])

omit [Nonempty (Fin n)] in
/-- ana.pde.poisson-ball.proof. Existence, the formula and uniqueness on the closed ball.
The unnormalized kernel is divided by the area of the unit sphere. -/
theorem poisson (hn : 2 ≤ n) (g : S n → ℝ) (cg : Continuous g) :
    ∃ f : E n → ℝ, ContinuousOn f (closedBall 0 1) ∧ Harm (B n) f ∧
      (∀ θ : S n, f θ = g θ) ∧
      (∀ x ∈ B n, f x = ∫ θ : S n, (area n)⁻¹ * K x θ.val * g θ ∂σ n) ∧
      ∀ u, ContinuousOn u (closedBall 0 1) → Harm (B n) u →
        (∀ θ : S n, u θ = g θ) → EqOn u f (closedBall 0 1) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have b (θ : S n) : extG g θ = g θ := by simp [extG]
  refine ⟨extG g,extCont cg,extHarm cg,b,fun x hx =>
    (extInside g hx).trans (Wform g x),fun u cu hu bu => ?_⟩
  have uniq := (Maximum.uniqueness (U := B n) isOpen_ball isBounded_ball
    ⟨0,mem_ball_self one_pos⟩).1
  unfold B at uniq
  rw [closure_ball _ one_ne_zero,frontier_ball _ one_ne_zero] at uniq
  exact uniq u _ cu (extCont cg) hu (extHarm cg)
    (fun z hz => (bu ⟨z,hz⟩).trans (b ⟨z,hz⟩).symm)

end Arche.Lessons.Pde.PoissonBall
