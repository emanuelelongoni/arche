import Arche.Lessons.Surfaces.Disc

namespace Arche.Lessons.Surfaces.GaussBonnet
open Real Set Filter Topology MeasureTheory Shared Disc
noncomputable section

/-! ### The moving frame -/

variable (X : Par → Vec)
def e₁ (p : Par) : Vec := (√(E₁ X p))⁻¹ • du X p
def e₂ (p : Par) : Vec := cross (N X p) (e₁ X p)
/-- The two coefficients of the form `ω`. -/
def ωu (p : Par) : ℝ := dot (du (e₁ X) p) (e₂ X p)
def ωv (p : Par) : ℝ := dot (dv (e₁ X) p) (e₂ X p)

variable {X} {U : Set Par}

lemma E_pos (hX : Patch X U) {p : Par} (hp : p ∈ U) : 0 < E₁ X p := by
  have h := hX.pos hp
  rw [W_sq] at h
  have a : 0 ≤ E₁ X p := dot_nonneg _
  refine lt_of_le_of_ne a fun e => ?_
  rw [← e] at h; nlinarith [sq_nonneg (F₁ X p)]
lemma G_pos (hX : Patch X U) {p : Par} (hp : p ∈ U) : 0 < G₁ X p := by
  have h := hX.pos hp
  rw [W_sq] at h
  have a : 0 ≤ G₁ X p := dot_nonneg _
  refine lt_of_le_of_ne a fun e => ?_
  rw [← e] at h; nlinarith [sq_nonneg (F₁ X p)]

lemma frame (hX : Patch X U) {p : Par} (hp : p ∈ U) :
    dot (e₁ X p) (e₁ X p) = 1 ∧ dot (e₂ X p) (e₂ X p) = 1 ∧ dot (e₁ X p) (e₂ X p) = 0 ∧
    dot (e₁ X p) (N X p) = 0 ∧ dot (e₂ X p) (N X p) = 0 ∧
    cross (e₁ X p) (e₂ X p) = N X p ∧ cross (N X p) (e₂ X p) = -e₁ X p := by
  have hE := sqrt_pos.mpr (E_pos hX hp)
  have a : dot (e₁ X p) (e₁ X p) = 1 := by
    rw [e₁,dot_smul,smul_dot]
    change _*(_*E₁ X p) = 1
    nth_rw 3 [← sq_sqrt (E_pos hX hp).le]
    field_simp
  have b : dot (e₁ X p) (N X p) = 0 := by rw [e₁,smul_dot,dot_comm,N_du,mul_zero]
  have n := N_unit (hX.pos hp)
  have b' := (dot_comm _ _).trans b
  refine ⟨a,?_,(dot_comm _ _).trans (cross_right _ _),b,cross_left _ _,?_,?_⟩
  · rw [e₂,lagrange,a,n,b,b']; ring
  · have : cross (e₁ X p) (e₂ X p) = dot (e₁ X p) (e₁ X p)•N X p-dot (e₁ X p) (N X p)•e₁ X p := by
      unfold e₂; ext <;> simp [cross,dot] <;> ring
    rw [this,a,b]; simp
  · have : cross (N X p) (e₂ X p) = dot (N X p) (e₁ X p)•N X p-dot (N X p) (N X p)•e₁ X p := by
      unfold e₂; ext <;> simp [cross,dot] <;> ring
    rw [this,n,b']; simp

/-- Scalar products in the frame `e₁,e₂,N`. -/
lemma parseval (hX : Patch X U) {p : Par} (hp : p ∈ U) (x : Vec) :
    x = dot x (e₁ X p)•e₁ X p+dot x (e₂ X p)•e₂ X p+dot x (N X p)•N X p := by
  obtain ⟨a,b,c',-,-,d,-⟩ := frame hX hp
  have e := expand (e₁ X p) (e₂ X p) x
  rw [lagrange,a,b,c',dot_comm (e₂ X p) (e₁ X p),c',d] at e
  have : x = dot x (N X p)•N X p+dot x (e₁ X p)•e₁ X p+dot x (e₂ X p)•e₂ X p := by simpa using e
  rw [add_assoc,add_comm] at this
  exact this

lemma smooth_e₁ (hU : IsOpen U) (h4 : ContDiffOn ℝ 4 X U) (hX : Patch X U) :
    ContDiffOn ℝ 3 (e₁ X) U := by
  have d := contDiffOn_D hU h4 (m := 3) (by norm_num) (1,0)
  exact (((contDiffOn_dot d d).sqrt fun p h => (E_pos hX h).ne').inv
    fun p h => (sqrt_pos.mpr (E_pos hX h)).ne').smul d
lemma smooth_e₂ (hU : IsOpen U) (h4 : ContDiffOn ℝ 4 X U) (hX : Patch X U) :
    ContDiffOn ℝ 3 (e₂ X) U :=
  contDiffOn_cross (contDiffOn_N hU h4 (by norm_num) fun _ => hX.pos) (smooth_e₁ hU h4 hX)

/-! ### Step 2: the derivative of the form -/

/-- geo.surfaces.gauss-bonnet.proof, step 2. -/
theorem dω (hU : IsOpen U) (h4 : ContDiffOn ℝ 4 X U) (hX : Patch X U) {p : Par} (hp : p ∈ U) :
    du (ωv X) p - dv (ωu X) p = -(K X p*dens X p) := by
  have s1 := smooth_e₁ hU h4 hX
  have s2 := smooth_e₂ hU h4 hX
  have at' {n : WithTop ℕ∞} {f : Par → Vec} (hf : ContDiffOn ℝ n f U) (hn : n ≠ 0) :
      DifferentiableAt ℝ f p := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt hn
  have d1 := at' s1 (by norm_num)
  have d2 := at' s2 (by norm_num)
  have dn := hX.normalDiff hU hp
  have d1' (w : Par) := at' (contDiffOn_D hU s1 (m := 2) (by norm_num) w) two_ne_zero
  have mix : D (1,0) (D (0,1) (e₁ X)) p = D (0,1) (D (1,0) (e₁ X)) p :=
    D_comm hU (s1.of_le (by norm_num)) hp _ _
  have step1 : du (ωv X) p - dv (ωu X) p =
      dot (dv (e₁ X) p) (du (e₂ X) p) - dot (du (e₁ X) p) (dv (e₂ X) p) := by
    have a := D_dot (d1' (0,1)) d2 (1,0)
    have b := D_dot (d1' (1,0)) d2 (0,1)
    change du (ωv X) p = _ at a
    change dv (ωu X) p = _ at b
    rw [a,b,mix]; ring
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := frame hX hp
  -- Differentiate the relations of the frame.
  have r1 (w : Par) : dot (D w (e₁ X) p) (e₁ X p) = 0 := by
    have d := D_dot d1 d1 w
    rw [D_const hU (c := 1) (fun q hq => (frame hX hq).1) hp,
      dot_comm (e₁ X p) (D w (e₁ X) p)] at d
    linarith
  have r2 (w : Par) : dot (D w (e₂ X) p) (e₂ X p) = 0 := by
    have d := D_dot d2 d2 w
    rw [D_const hU (c := 1) (fun q hq => (frame hX hq).2.1) hp,
      dot_comm (e₂ X p) (D w (e₂ X) p)] at d
    linarith
  have r4 (w : Par) : dot (D w (e₁ X) p) (N X p) = -dot (D w (N X) p) (e₁ X p) := by
    have d := D_dot d1 dn w
    rw [D_const hU (c := 0) (fun q hq => (frame hX hq).2.2.2.1) hp,dot_comm (e₁ X p)] at d
    linarith
  have r5 (w : Par) : dot (D w (e₂ X) p) (N X p) = -dot (D w (N X) p) (e₂ X p) := by
    have d := D_dot d2 dn w
    rw [D_const hU (c := 0) (fun q hq => (frame hX hq).2.2.2.2.1) hp,dot_comm (e₂ X p)] at d
    linarith
  -- Only the normal parts contribute.
  have normal (v w : Par) : dot (D v (e₁ X) p) (D w (e₂ X) p) =
      dot (D v (N X) p) (e₁ X p)*dot (D w (N X) p) (e₂ X p) := by
    have e := congrArg (dot (D v (e₁ X) p)) (parseval hX hp (D w (e₂ X) p))
    rw [dot_add,dot_add,dot_smul,dot_smul,dot_smul,r1,r2,r4,r5] at e
    rw [e]; ring
  rw [step1]
  change dot (D (0,1) (e₁ X) p) (D (1,0) (e₂ X) p)-dot (D (1,0) (e₁ X) p) (D (0,1) (e₂ X) p) = _
  rw [normal,normal]
  have lag := lagrange (dv (N X) p) (du (N X) p) (e₁ X p) (e₂ X p)
  rw [f6] at lag
  have lag' : dot (D (0,1) (N X) p) (e₁ X p)*dot (D (1,0) (N X) p) (e₂ X p) -
      dot (D (1,0) (N X) p) (e₁ X p)*dot (D (0,1) (N X) p) (e₂ X p) =
      dot (cross (dv (N X) p) (du (N X) p)) (N X p) := by rw [lag]; ring
  rw [lag']
  obtain ⟨a,b,c',d,hu,hv,hk,-⟩ := shape hU hX hp
  have cr : cross (dv (N X) p) (du (N X) p) = -(K X p)•W X p := by
    rw [hu,hv,← hk]
    ext <;> simp [cross,W] <;> ring
  rw [cr,W_N (hX.pos hp),smul_dot,smul_dot,N_unit (hX.pos hp)]
  ring

/-! ### Step 1: the turning of the frame along the curve -/

/-- The derivative along the circle. -/
lemma along (hU : IsOpen U) (hD : disc ⊆ U) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Par → E} (hf : ContDiffOn ℝ 1 f U) (t : ℝ) :
    HasDerivAt (fun t => f (c t)) (-sin t•du f (c t)+cos t•dv f (c t)) t := by
  have hc : c t ∈ disc := by change cos t^2+sin t^2 ≤ 1; rw [cos_sq_add_sin_sq]
  have l : HasDerivAt c (-sin t,cos t) t := (hasDerivAt_cos t).prodMk (hasDerivAt_sin t)
  have d := ((hf.contDiffAt (hU.mem_nhds (hD hc))).differentiableAt one_ne_zero).hasFDerivAt
  exact (d.comp_hasDerivAt t l).congr_deriv (split f _ _ _)

/-- The unit tangent vector of the curve `γ(t) = X(cos t, sin t)`. -/
def T (X : Par → Vec) (t : ℝ) : Vec :=
  (√(dot (deriv (fun t => X (c t)) t) (deriv (fun t => X (c t)) t)))⁻¹ •
    deriv (fun t => X (c t)) t

/-- The geodesic curvature multiplied by the element of length. -/
def κds (X : Par → Vec) (t : ℝ) : ℝ := dot (deriv (T X) t) (cross (N X (c t)) (T X t))

/-- geo.surfaces.gauss-bonnet.proof, step 1. `T = e₁ cos θ + e₂ sin θ` for a differentiable
`θ` that grows by `2π`, and `κ_g ds = dθ + ω`. -/
theorem lift (hU : IsOpen U) (hD : disc ⊆ U) (h4 : ContDiffOn ℝ 4 X U) (hX : Patch X U) :
    ∃ θ θ' : ℝ → ℝ, (∀ t, HasDerivAt θ (θ' t) t) ∧ Continuous θ' ∧ θ (2*π)-θ 0 = 2*π ∧
      (∀ t, T X t = cos (θ t)•e₁ X (c t)+sin (θ t)•e₂ X (c t)) ∧
      ∀ t, κds X t = θ' t+(ωu X (c t)*-sin t+ωv X (c t)*cos t) := by
  have mem (t : ℝ) : c t ∈ U := hD (by change cos t^2+sin t^2 ≤ 1; rw [cos_sq_add_sin_sq])
  have cc : Continuous c := by unfold c; fun_prop
  have s (w : Par) : ContDiffOn ℝ 3 (D w X) U := contDiffOn_D hU h4 (by norm_num) w
  have sE : ContDiffOn ℝ 3 (E₁ X) U := contDiffOn_dot (s _) (s _)
  have sF : ContDiffOn ℝ 3 (F₁ X) U := contDiffOn_dot (s _) (s _)
  have sG : ContDiffOn ℝ 3 (G₁ X) U := contDiffOn_dot (s _) (s _)
  have cont {f : Par → ℝ} (hf : ContDiffOn ℝ 3 f U) :
      Continuous fun t => -sin t•du f (c t)+cos t•dv f (c t) := by
    have k (w : Par) : Continuous fun t => D w f (c t) :=
      (contDiffOn_D hU hf (m := 2) (by norm_num) w).continuousOn.comp_continuous cc mem
    have k1 := k (1,0)
    have k2 := k (0,1)
    fun_prop
  have le : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  have cp : c (2*π) = c 0 := by simp [c]
  obtain ⟨θ,θ',dθ,cθ,turn,ang⟩ := turning (along hU hD (sE.of_le le)) (along hU hD (sF.of_le le))
    (along hU hD (sG.of_le le)) (cont sE) (cont sF) (cont sG)
    (fun t => E_pos hX (mem t)) (fun t => G_pos hX (mem t))
    (fun t => by have := hX.pos (mem t); rwa [W_sq] at this)
    (by rw [cp]) (by rw [cp]) (by rw [cp])
  have hT : ∀ t, T X t = cos (θ t)•e₁ X (c t)+sin (θ t)•e₂ X (c t) := by
    intro t
    obtain ⟨r,hr,h1,h2⟩ := ang t
    obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := frame hX (mem t)
    have hE := sqrt_pos.mpr (E_pos hX (mem t))
    let y := -sin t•du X (c t)+cos t•dv X (c t)
    have dy : deriv (fun t => X (c t)) t = y := (along hU hD (h4.of_le (by norm_num)) t).deriv
    have y1 : dot y (e₁ X (c t)) = r/√(E₁ X (c t))*cos (θ t) := by
      have : dot y (e₁ X (c t)) = (√(E₁ X (c t)))⁻¹*(E₁ X (c t)*-sin t+F₁ X (c t)*cos t) := by
        rw [e₁,dot_smul,add_dot,smul_dot,smul_dot,dot_comm (dv X (c t))]
        change _*(-sin t*E₁ X (c t)+cos t*F₁ X (c t)) = _; ring
      rw [this,h1]; field_simp
    have y2 : dot y (e₂ X (c t)) = r/√(E₁ X (c t))*sin (θ t) := by
      have : dot y (e₂ X (c t)) = (√(E₁ X (c t)))⁻¹*(cos t*dot (W X (c t)) (N X (c t))) := by
        simp [y,e₂,e₁,W,cross,dot]; ring
      have w : dot (W X (c t)) (N X (c t)) = dens X (c t) := by
        rw [W_N (hX.pos (mem t)),smul_dot,N_unit (hX.pos (mem t)),mul_one]
      rw [this,w]
      change _*(cos t*√(E₁ X (c t)*G₁ X (c t)-F₁ X (c t)^2)) = _
      rw [h2]; field_simp
    have y3 : dot y (N X (c t)) = 0 := by
      rw [dot_comm,dot_add,dot_smul,dot_smul,N_du,N_dv]; ring
    have ey : y = (r/√(E₁ X (c t)))•(cos (θ t)•e₁ X (c t)+sin (θ t)•e₂ X (c t)) := by
      have e := parseval hX (mem t) y
      rw [y1,y2,y3] at e
      rw [smul_add,smul_smul,smul_smul]
      simpa using e
    have q : 0 < r/√(E₁ X (c t)) := div_pos hr hE
    have len : dot y y = (r/√(E₁ X (c t)))^2 := by
      rw [ey]
      simp only [dot_smul,smul_dot,dot_add,add_dot,f1,f2,f3,dot_comm (e₂ X (c t)) (e₁ X (c t))]
      linear_combination (r/√(E₁ X (c t)))^2*sin_sq_add_cos_sq (θ t)
    rw [T,dy,len,sqrt_sq q.le,ey,smul_smul,inv_mul_cancel₀ q.ne',one_smul]
  refine ⟨θ,θ',dθ,cθ,turn,hT,fun t => ?_⟩
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := frame hX (mem t)
  have a1 := along hU hD ((smooth_e₁ hU h4 hX).of_le le) t
  have a2 := along hU hD ((smooth_e₂ hU h4 hX).of_le le) t
  set u := -sin t•du (e₁ X) (c t)+cos t•dv (e₁ X) (c t) with hu
  set v := -sin t•du (e₂ X) (c t)+cos t•dv (e₂ X) (c t) with hv
  have uω : dot u (e₂ X (c t)) = ωu X (c t)*-sin t+ωv X (c t)*cos t := by
    rw [hu,add_dot,smul_dot,smul_dot]; unfold ωu ωv; ring
  have dT := ((dθ t).cos.smul a1).add ((dθ t).sin.smul a2)
  have eT : T X = fun t => cos (θ t)•e₁ X (c t)+sin (θ t)•e₂ X (c t) := funext hT
  have k11 := (hasDerivAt_dot a1 a1).unique ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (frame hX (mem s)).1))
  have k22 := (hasDerivAt_dot a2 a2).unique ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (frame hX (mem s)).2.1))
  have k12 := (hasDerivAt_dot a1 a2).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (frame hX (mem s)).2.2.1))
  rw [dot_comm (e₁ X (c t))] at k11
  rw [dot_comm (e₂ X (c t))] at k22
  rw [dot_comm (e₁ X (c t))] at k12
  have turnT : cross (N X (c t)) (T X t) = -sin (θ t)•e₁ X (c t)+cos (θ t)•e₂ X (c t) := by
    have : cross (N X (c t)) (T X t) = cos (θ t)•cross (N X (c t)) (e₁ X (c t)) +
        sin (θ t)•cross (N X (c t)) (e₂ X (c t)) := by
      rw [hT]; ext <;> simp [cross] <;> ring
    rw [this,f7]
    change cos (θ t)•e₂ X (c t)+_ = _
    rw [smul_neg,neg_smul,add_comm]
  have dT' : HasDerivAt (T X) (cos (θ t)•u+(-sin (θ t)*θ' t)•e₁ X (c t) +
      (sin (θ t)•v+(cos (θ t)*θ' t)•e₂ X (c t))) t := by rw [eT]; exact dT
  rw [κds,dT'.deriv,turnT,← uω]
  simp only [dot_add,add_dot,dot_smul,smul_dot,f1,f2,f3,dot_comm (e₂ X (c t)) (e₁ X (c t))]
  have tr := sin_sq_add_cos_sq (θ t)
  linear_combination (θ' t+dot u (e₂ X (c t)))*tr - sin (θ t)*cos (θ t)/2*k11 +
    sin (θ t)*cos (θ t)/2*k22 - sin (θ t)^2*k12

/-! ### Step 4: the formula -/

/-- geo.surfaces.gauss-bonnet.proof. For a patch with four continuous derivatives on an open
set that contains the closed unit disc. -/
theorem gaussBonnet (hU : IsOpen U) (hD : disc ⊆ U) (h4 : ContDiffOn ℝ 4 X U) (hX : Patch X U) :
    (∫ p in disc, K X p*dens X p) + ∫ t in (0:ℝ)..2*π, κds X t = 2*π := by
  obtain ⟨θ,θ',dθ,cθ,turn,-,hκ⟩ := lift hU hD h4 hX
  have mem (t : ℝ) : c t ∈ U := hD (by change cos t^2+sin t^2 ≤ 1; rw [cos_sq_add_sin_sq])
  have cc : Continuous c := by unfold c; fun_prop
  have sω (w : Par) : ContDiffOn ℝ 2 (fun p => dot (D w (e₁ X) p) (e₂ X p)) U :=
    contDiffOn_dot (contDiffOn_D hU (smooth_e₁ hU h4 hX) (by norm_num) w)
      ((smooth_e₂ hU h4 hX).of_le (by norm_num))
  have su : ContDiffOn ℝ 2 (ωu X) U := sω (1,0)
  have sv : ContDiffOn ℝ 2 (ωv X) U := sω (0,1)
  have g := green hU hD (su.of_le (by norm_num)) (sv.of_le (by norm_num))
  rw [setIntegral_congr_fun disc_measurable fun p hp => dω hU h4 hX (hD hp),integral_neg] at g
  have cu := su.continuousOn.comp_continuous cc mem
  have cv := sv.continuousOn.comp_continuous cc mem
  have cω : Continuous fun t => ωu X (c t)*-sin t+ωv X (c t)*cos t := by fun_prop
  simp only [hκ]
  rw [intervalIntegral.integral_add (cθ.intervalIntegrable _ _) (cω.intervalIntegrable _ _),← g,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dθ t) (cθ.intervalIntegrable _ _),
    turn]
  ring

end
end Arche.Lessons.Surfaces.GaussBonnet
