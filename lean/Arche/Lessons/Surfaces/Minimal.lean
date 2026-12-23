import Arche.Lessons.Surfaces.Shared

namespace Arche.Lessons.Surfaces.Minimal
open Real Set Filter Topology MeasureTheory Shared
noncomputable section

/-! ### Step 3: the two examples -/

def X (p : Par) : Vec := (cosh p.2 * cos p.1, cosh p.2 * sin p.1, p.2)
def Y (p : Par) : Vec := (sinh p.2 * sin p.1, -(sinh p.2 * cos p.1), p.1)

lemma smoothX : ContDiff ℝ 4 X := by unfold X; fun_prop
lemma smoothY : ContDiff ℝ 4 Y := by unfold Y; fun_prop

lemma triple {f g h : ℝ → ℝ} {a b c t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (hh : HasDerivAt h c t) : HasDerivAt (fun s => (f s, g s, h s)) (a,b,c) t :=
  hf.prodMk (hg.prodMk hh)

lemma du_of {f : Par → Vec} (hf : Differentiable ℝ f) {g : Par → Vec}
    (h : ∀ p : Par, HasDerivAt (fun t : ℝ => f (t,p.2)) (g p) p.1) : du f = g :=
  funext fun p => (du_eq (hf p)).unique (h p)
lemma dv_of {f : Par → Vec} (hf : Differentiable ℝ f) {g : Par → Vec}
    (h : ∀ p : Par, HasDerivAt (fun t : ℝ => f (p.1,t)) (g p) p.2) : dv f = g :=
  funext fun p => (dv_eq (hf p)).unique (h p)

lemma xu : du X = fun p => (cosh p.2 * -sin p.1, cosh p.2 * cos p.1, 0) :=
  du_of (smoothX.differentiable (by norm_num)) fun p => triple ((hasDerivAt_cos _).const_mul (cosh p.2))
    ((hasDerivAt_sin _).const_mul (cosh p.2)) (hasDerivAt_const _ _)
lemma xv : dv X = fun p => (sinh p.2 * cos p.1, sinh p.2 * sin p.1, 1) :=
  dv_of (smoothX.differentiable (by norm_num)) fun p => triple ((hasDerivAt_cosh _).mul_const (cos p.1))
    ((hasDerivAt_cosh _).mul_const (sin p.1)) (hasDerivAt_id' _)
lemma xuu : du (du X) = fun p => (cosh p.2 * -cos p.1, cosh p.2 * -sin p.1, 0) := by
  rw [xu]
  exact du_of (by fun_prop) fun p => triple ((hasDerivAt_sin _).neg.const_mul (cosh p.2))
    ((hasDerivAt_cos _).const_mul (cosh p.2)) (hasDerivAt_const _ _)
lemma xuv : dv (du X) = fun p => (sinh p.2 * -sin p.1, sinh p.2 * cos p.1, 0) := by
  rw [xu]
  exact dv_of (by fun_prop) fun p => triple ((hasDerivAt_cosh _).mul_const ((-sin p.1)))
    ((hasDerivAt_cosh _).mul_const (cos p.1)) (hasDerivAt_const _ _)
lemma xvv : dv (dv X) = fun p => (cosh p.2 * cos p.1, cosh p.2 * sin p.1, 0) := by
  rw [xv]
  exact dv_of (by fun_prop) fun p => triple ((hasDerivAt_sinh _).mul_const (cos p.1))
    ((hasDerivAt_sinh _).mul_const (sin p.1)) (hasDerivAt_const _ _)

lemma yu : du Y = fun p => (sinh p.2 * cos p.1, sinh p.2 * sin p.1, 1) :=
  du_of (smoothY.differentiable (by norm_num)) fun p => triple ((hasDerivAt_sin _).const_mul (sinh p.2))
    (by simpa using ((hasDerivAt_cos p.1).const_mul (sinh p.2)).fun_neg) (hasDerivAt_id' _)
lemma yv : dv Y = fun p => (cosh p.2 * sin p.1, -(cosh p.2 * cos p.1), 0) :=
  dv_of (smoothY.differentiable (by norm_num)) fun p => triple ((hasDerivAt_sinh _).mul_const (sin p.1))
    ((hasDerivAt_sinh _).mul_const (cos p.1)).fun_neg (hasDerivAt_const _ _)
lemma yuu : du (du Y) = fun p => (sinh p.2 * -sin p.1, sinh p.2 * cos p.1, 0) := by
  rw [yu]
  exact du_of (by fun_prop) fun p => triple ((hasDerivAt_cos _).const_mul (sinh p.2))
    ((hasDerivAt_sin _).const_mul (sinh p.2)) (hasDerivAt_const _ _)
lemma yuv : dv (du Y) = fun p => (cosh p.2 * cos p.1, cosh p.2 * sin p.1, 0) := by
  rw [yu]
  exact dv_of (by fun_prop) fun p => triple ((hasDerivAt_sinh _).mul_const (cos p.1))
    ((hasDerivAt_sinh _).mul_const (sin p.1)) (hasDerivAt_const _ _)
lemma yvv : dv (dv Y) = fun p => (sinh p.2 * sin p.1, -(sinh p.2 * cos p.1), 0) := by
  rw [yv]
  exact dv_of (by fun_prop) fun p => triple ((hasDerivAt_cosh _).mul_const (sin p.1))
    ((hasDerivAt_cosh _).mul_const (cos p.1)).fun_neg (hasDerivAt_const _ _)

/-- The common normal before and after division by its length. -/
def V (p : Par) : Vec := (cosh p.2*cos p.1, cosh p.2*sin p.1, -(cosh p.2*sinh p.2))
def n (p : Par) : Vec := (cos p.1/cosh p.2, sin p.1/cosh p.2, -sinh p.2/cosh p.2)

lemma V_sq (p : Par) : dot (V p) (V p) = (cosh p.2 ^ 2)^2 := by
  unfold dot V
  dsimp
  linear_combination cosh p.2 ^ 2 * sin_sq_add_cos_sq p.1 -
    cosh p.2 ^ 2 * cosh_sq_sub_sinh_sq p.2

lemma normalized (p : Par) : (√(dot (V p) (V p)))⁻¹ • V p = n p := by
  rw [V_sq, sqrt_sq (sq_nonneg _)]
  have hp := cosh_pos p.2
  ext <;> simp [V, n] <;> field_simp

lemma WX (p : Par) : W X p = V p := by
  have t := sin_sq_add_cos_sq p.1
  unfold W; rw [xu,xv]
  ext <;> simp [cross,V]
  linear_combination -(cosh p.2 * sinh p.2) * t
lemma WY (p : Par) : W Y p = V p := by
  have t := sin_sq_add_cos_sq p.1
  unfold W; rw [yu,yv]
  ext <;> simp [cross,V]
  linear_combination -(cosh p.2 * sinh p.2) * t

lemma normalX (p : Par) : N X p = n p := by unfold N; rw [WX,normalized]
lemma normalY (p : Par) : N Y p = n p := by unfold N; rw [WY,normalized]

lemma firstX (p : Par) : E₁ X p = cosh p.2^2 ∧ F₁ X p = 0 ∧ G₁ X p = cosh p.2^2 := by
  have t := sin_sq_add_cos_sq p.1
  have h := cosh_sq_sub_sinh_sq p.2
  unfold E₁ F₁ G₁; rw [xu,xv]
  refine ⟨?_,?_,?_⟩ <;> simp [dot]
  · linear_combination cosh p.2^2*t
  · ring
  · linear_combination sinh p.2^2*t - h
lemma firstY (p : Par) : E₁ Y p = cosh p.2^2 ∧ F₁ Y p = 0 ∧ G₁ Y p = cosh p.2^2 := by
  have t := sin_sq_add_cos_sq p.1
  have h := cosh_sq_sub_sinh_sq p.2
  unfold E₁ F₁ G₁; rw [yu,yv]
  refine ⟨?_,?_,?_⟩ <;> simp [dot]
  · linear_combination sinh p.2^2*t - h
  · ring
  · linear_combination cosh p.2^2*t

lemma secondX (p : Par) : L₂ X p = -1 ∧ M₂ X p = 0 ∧ P₂ X p = 1 := by
  have t := sin_sq_add_cos_sq p.1
  have hp := cosh_pos p.2
  unfold L₂ M₂ P₂; rw [xuu,xuv,xvv,normalX]
  refine ⟨?_,?_,?_⟩ <;> simp [dot,n] <;> field_simp
  · linear_combination -t
  · ring
  · linear_combination t
lemma secondY (p : Par) : L₂ Y p = 0 ∧ M₂ Y p = 1 ∧ P₂ Y p = 0 := by
  have t := sin_sq_add_cos_sq p.1
  have hp := cosh_pos p.2
  unfold L₂ M₂ P₂; rw [yuu,yuv,yvv,normalY]
  refine ⟨?_,?_,?_⟩ <;> simp [dot,n] <;> field_simp
  · ring
  · linear_combination t
  · ring

lemma patchX : Patch X univ where
  smooth := (smoothX.of_le (by norm_num)).contDiffOn
  regular p _ := (independent_iff _ _).mpr (by
    change 0 < dot (W X p) (W X p)
    have := cosh_pos p.2
    rw [WX,V_sq]; positivity)
lemma patchY : Patch Y univ where
  smooth := (smoothY.of_le (by norm_num)).contDiffOn
  regular p _ := (independent_iff _ _).mpr (by
    change 0 < dot (W Y p) (W Y p)
    have := cosh_pos p.2
    rw [WY,V_sq]; positivity)

/-! ### Step 1: the derivative of the area -/

-- Each metric entry of the moved patch is a quadratic polynomial in s.
def entry (a b c : ℝ) (s : ℝ) := a + s*b + s^2*c

lemma slope (a b c : ℝ) : HasDerivAt (entry a b c) b 0 := by
  unfold entry
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a |>.fun_add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const c))

/-- The derivative of the element of area from those of the metric entries. -/
theorem density (E F G L M P h a b c : ℝ) (reg : 0 < E*G-F^2) :
    HasDerivAt (fun s => √(entry E (-2*h*L) a s * entry G (-2*h*P) c s -
      entry F (-2*h*M) b s ^ 2))
      (-2*h*((E*P-2*F*M+G*L)/(2*(E*G-F^2)))*√(E*G-F^2)) 0 := by
  have dE := slope E (-2*h*L) a
  have dF := slope F (-2*h*M) b
  have dG := slope G (-2*h*P) c
  have d := (dE.mul dG).sub (dF.pow 2)
  have nz : entry E (-2*h*L) a 0 * entry G (-2*h*P) c 0 -
      entry F (-2*h*M) b 0 ^ 2 ≠ 0 := by simpa [entry] using reg.ne'
  convert d.sqrt nz using 1
  simp [entry]
  have hp := sqrt_pos.mpr reg
  field_simp
  rw [sq_sqrt reg.le]
  ring

variable {X : Par → Vec} {h : Par → ℝ} {U C : Set Par}

/-- The moved patch. -/
def moved (X : Par → Vec) (h : Par → ℝ) (s : ℝ) (p : Par) : Vec := X p + s • (h p • N X p)
/-- The area of the part over `C`. -/
def area (X : Par → Vec) (C : Set Par) : ℝ := ∫ p in C, dens X p

/-- A variation: a function with three continuous derivatives that is zero outside the
compact set `C`. -/
structure Variation (U C : Set Par) (h : Par → ℝ) : Prop where
  compact : IsCompact C
  sub : C ⊆ U
  smooth : ContDiffOn ℝ 3 h U
  zero : ∀ p ∈ U, p ∉ C → h p = 0

section
variable (hU : IsOpen U) (h4 : ContDiffOn ℝ 4 X U) (hX : Patch X U) (hh : ContDiffOn ℝ 3 h U)
include hU h4 hX hh

lemma smoothField : ContDiffOn ℝ 3 (fun p => h p • N X p) U :=
  hh.smul (contDiffOn_N hU h4 (by norm_num) fun _ => hX.pos)

lemma smoothMoved (s : ℝ) : ContDiffOn ℝ 3 (moved X h s) U :=
  hX.smooth.add ((smoothField hU h4 hX hh).const_smul s)

lemma D_moved {p : Par} (hp : p ∈ U) (s : ℝ) (w : Par) :
    D w (moved X h s) p = D w X p + s • D w (fun p => h p • N X p) p := by
  have a := (hX.smooth.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have b := ((smoothField hU h4 hX hh).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have d := (a.hasFDerivAt.add (b.hasFDerivAt.const_smul s)).fderiv
  change fderiv ℝ (moved X h s) p = _ at d
  unfold D; rw [d]; rfl

omit h4 in
lemma D_field {p : Par} (hp : p ∈ U) (w : Par) :
    D w (fun p => h p • N X p) p = h p • D w (N X) p + D w h p • N X p := by
  have a := (hh.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have d := (a.hasFDerivAt.smul (hX.normalDiff hU hp).hasFDerivAt).fderiv
  change fderiv ℝ (fun p => h p • N X p) p = _ at d
  unfold D; rw [d]; rfl

/-- For `s = 0` the derivatives of `E,F,G` are `-2hL,-2hM,-2hP`. -/
lemma entries {p : Par} (hp : p ∈ U) (s : ℝ) :
    let A := fun w => D w (fun p => h p • N X p) p
    E₁ (moved X h s) p = entry (E₁ X p) (-2*h p*L₂ X p) (dot (A (1,0)) (A (1,0))) s ∧
    F₁ (moved X h s) p = entry (F₁ X p) (-2*h p*M₂ X p) (dot (A (1,0)) (A (0,1))) s ∧
    G₁ (moved X h s) p = entry (G₁ X p) (-2*h p*P₂ X p) (dot (A (0,1)) (A (0,1))) s := by
  intro A
  have au (w : Par) : dot (A w) (du X p) = -h p * dot (D w (du X) p) (N X p) := by
    change dot (D w _ p) _ = _
    rw [D_field hU hX hh hp,add_dot,smul_dot,smul_dot,hX.DN_du hU hp,N_du]; ring
  have av (w : Par) : dot (A w) (dv X p) = -h p * dot (D w (dv X) p) (N X p) := by
    change dot (D w _ p) _ = _
    rw [D_field hU hX hh hp,add_dot,smul_dot,smul_dot,hX.DN_dv hU hp,N_dv]; ring
  have e1 := au (1,0)
  have e2 := av (1,0)
  have e3 := au (0,1)
  have e4 := av (0,1)
  have mix : D (1,0) (dv X) p = dv (du X) p := hX.mixed hU hp
  rw [mix] at e2
  change _ = -h p * L₂ X p at e1
  change _ = -h p * M₂ X p at e2
  change _ = -h p * M₂ X p at e3
  change _ = -h p * P₂ X p at e4
  unfold E₁ F₁ G₁ du dv
  simp only [D_moved hU h4 hX hh hp]
  change dot (du X p + s • A (1,0)) (du X p + s • A (1,0)) = _ ∧
    dot (du X p + s • A (1,0)) (dv X p + s • A (0,1)) = _ ∧
    dot (dv X p + s • A (0,1)) (dv X p + s • A (0,1)) = _
  simp only [dot_add,add_dot,dot_smul,smul_dot,entry,dot_comm (du X p) (A _),
    dot_comm (dv X p) (A _),e1,e2,e3,e4]
  refine ⟨?_,?_,?_⟩
  · change E₁ X p + _ + _ = E₁ X p + _ + _; ring
  · change F₁ X p + _ + _ = F₁ X p + _ + _; ring
  · change G₁ X p + _ + _ = G₁ X p + _ + _; ring

/-- The derivative of the element of area is `-2hH` times this element. -/
lemma densityDeriv {p : Par} (hp : p ∈ U) :
    HasDerivAt (fun s => dens (moved X h s) p) (-2*(H X p*h p*dens X p)) 0 := by
  have reg : 0 < E₁ X p * G₁ X p - F₁ X p^2 := W_sq (X := X) ▸ hX.pos hp
  have d := density _ _ _ (L₂ X p) (M₂ X p) (P₂ X p) (h p)
    (dot (D (1,0) (fun p => h p • N X p) p) (D (1,0) (fun p => h p • N X p) p))
    (dot (D (1,0) (fun p => h p • N X p) p) (D (0,1) (fun p => h p • N X p) p))
    (dot (D (0,1) (fun p => h p • N X p) p) (D (0,1) (fun p => h p • N X p) p)) reg
  have e (s) := entries hU h4 hX hh hp s
  refine (d.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · unfold H dens; ring
  · change √_ = _; rw [(e s).1,(e s).2.1,(e s).2.2]

omit hX hh in
lemma contH (hX : Patch X U) : ContinuousOn (H X) U := by
  have a (w : Par) := (contDiffOn_D hU h4 (m := 3) (by norm_num) w)
  have b (v w : Par) := (contDiffOn_D hU (a w) (m := 2) (by norm_num) v).continuousOn
  have n := (contDiffOn_N hU h4 (m := 3) (by norm_num) fun _ => hX.pos).continuousOn
  have c {f g : Par → Vec} (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
      ContinuousOn (fun p => dot (f p) (g p)) U := by unfold dot; fun_prop
  have a' (w : Par) := (a w).continuousOn
  have hE : ContinuousOn (E₁ X) U := c (a' (1,0)) (a' (1,0))
  have hF : ContinuousOn (F₁ X) U := c (a' (1,0)) (a' (0,1))
  have hG : ContinuousOn (G₁ X) U := c (a' (0,1)) (a' (0,1))
  have hL : ContinuousOn (L₂ X) U := c (b (1,0) (1,0)) n
  have hM : ContinuousOn (M₂ X) U := c (b (0,1) (1,0)) n
  have hP : ContinuousOn (P₂ X) U := c (b (0,1) (0,1)) n
  have num : ContinuousOn (fun p => E₁ X p * P₂ X p - 2*F₁ X p * M₂ X p + G₁ X p * L₂ X p) U := by
    fun_prop
  have den : ContinuousOn (fun p => 2*(E₁ X p * G₁ X p - F₁ X p^2)) U := by fun_prop
  refine num.div den fun p hp => ?_
  have := hX.pos hp
  rw [W_sq] at this
  exact (mul_pos two_pos this).ne'

omit h4 hh in
lemma contDens : ContinuousOn (dens X) U := by
  have a (w : Par) := (contDiffOn_D hU hX.smooth (m := 2) (by norm_num) w).continuousOn
  have hE : ContinuousOn (E₁ X) U := by unfold E₁ dot; fun_prop
  have hF : ContinuousOn (F₁ X) U := by unfold F₁ dot; fun_prop
  have hG : ContinuousOn (G₁ X) U := by unfold G₁ dot; fun_prop
  unfold dens; fun_prop

/-- For small `s` the element of area of the moved patch is positive over `C`, and it has a
continuous derivative in `s` and the parameters. -/
lemma tube (hC : IsCompact C) (hCU : C ⊆ U) : ∃ u ∈ 𝓝 (0:ℝ),
    (∀ s ∈ u, ∀ p ∈ C, 0 < dot (W (moved X h s) p) (W (moved X h s) p)) ∧
    ContDiffOn ℝ 1 (fun q : ℝ × Par => dens (moved X h q.1) q.2) (u ×ˢ C) := by
  let A (w : Par) := D w (fun p => h p • N X p)
  let T (w : Par) (q : ℝ × Par) : Vec := D w X q.2 + q.1 • A w q.2
  let Q (q : ℝ × Par) : ℝ := dot (cross (T (1,0) q) (T (0,1) q)) (cross (T (1,0) q) (T (0,1) q))
  have hO : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hT (w : Par) : ContDiffOn ℝ 1 (T w) (univ ×ˢ U) := by
    have a : ContDiffOn ℝ 1 (fun q : ℝ × Par => D w X q.2) (univ ×ˢ U) :=
      (contDiffOn_D hU hX.smooth (by norm_num) w).comp contDiffOn_snd fun q hq => hq.2
    have b : ContDiffOn ℝ 1 (fun q : ℝ × Par => A w q.2) (univ ×ˢ U) :=
      (contDiffOn_D hU (smoothField hU h4 hX hh) (by norm_num) w).comp contDiffOn_snd
        fun q hq => hq.2
    exact a.add (contDiffOn_fst.smul b)
  have hQ : ContDiffOn ℝ 1 Q (univ ×ˢ U) :=
    contDiffOn_dot (contDiffOn_cross (hT _) (hT _)) (contDiffOn_cross (hT _) (hT _))
  have eq (s : ℝ) (p : Par) (hp : p ∈ U) :
      dot (W (moved X h s) p) (W (moved X h s) p) = Q (s,p) := by
    unfold W; simp only [D_moved hU h4 hX hh hp]; rfl
  have op : IsOpen ((univ ×ˢ U) ∩ Q ⁻¹' Ioi 0) := hQ.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨u,v,hu,hv,h0,hCv,huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ))) hC op
    (by
      rintro ⟨s,p⟩ ⟨hs,hp⟩
      obtain rfl : s = 0 := hs
      refine ⟨⟨trivial,hCU hp⟩,?_⟩
      change 0 < Q (0,p)
      have := hX.pos (hCU hp)
      simpa [Q,T,W] using this)
  refine ⟨u,hu.mem_nhds (h0 rfl),fun s hs p hp => ?_,?_⟩
  · rw [eq s p (hCU hp)]; exact (huv ⟨hs,hCv hp⟩).2
  · have sub : u ×ˢ C ⊆ (univ ×ˢ U) ∩ Q ⁻¹' Ioi 0 := fun q hq => huv ⟨hq.1,hCv hq.2⟩
    refine ((hQ.mono (sub.trans inter_subset_left)).sqrt fun q hq =>
      (sub hq).2.ne').congr fun q hq => ?_
    rw [dens_eq,eq _ _ (hCU hq.2)]
end

/-- For small `s` the moved patch is a patch on the whole of `U`. -/
lemma movedPatch (hU : IsOpen U) (h4 : ContDiffOn ℝ 4 X U) (hX : Patch X U)
    (v : Variation U C h) : ∀ᶠ s in 𝓝 (0:ℝ), Patch (moved X h s) U := by
  obtain ⟨u,hu,pos,-⟩ := tube hU h4 hX v.smooth v.compact v.sub
  filter_upwards [hu] with s hs
  refine ⟨smoothMoved hU h4 hX v.smooth s,fun p hp => (independent_iff _ _).mpr ?_⟩
  by_cases hC : p ∈ C
  · exact pos s hs p hC
  · have z (w : Par) : D w (fun p => h p • N X p) p = 0 :=
      D_const (hU.sdiff v.compact.isClosed) (c := 0)
        (fun q hq => by simp [v.zero q hq.1 hq.2]) ⟨hp,hC⟩ w
    simp only [du,dv,D_moved hU h4 hX v.smooth hp,z,smul_zero,add_zero]
    exact hX.pos hp

/-- geo.surfaces.minimal.proof, step 1. Differentiate under the integral. -/
theorem firstVariation (hU : IsOpen U) (h4 : ContDiffOn ℝ 4 X U) (hX : Patch X U)
    (v : Variation U C h) : HasDerivAt (fun s => area (moved X h s) C)
      (-2 * ∫ p in C, H X p * h p * dens X p) 0 := by
  obtain ⟨u,hu,-,smooth⟩ := tube hU h4 hX v.smooth v.compact v.sub
  have d := (hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s p => dens (moved X h s) p) hu v.compact v.compact.measure_lt_top.ne
    Subset.rfl smooth).hasDerivAt
  have hg : ContinuousOn (fun p => -2 * (H X p * h p * dens X p)) C := by
    have a := (contH hU h4 hX).mono v.sub
    have b := v.smooth.continuousOn.mono v.sub
    have c := (contDens hU hX).mono v.sub
    fun_prop
  have fd : ∀ p ∈ C, fderiv ℝ (fun s => dens (moved X h s) p) 0 =
      ContinuousLinearMap.toSpanSingleton ℝ (-2 * (H X p * h p * dens X p)) := fun p hp =>
    (densityDeriv hU h4 hX v.smooth (v.sub hp)).hasFDerivAt.fderiv
  refine d.congr_deriv ?_
  rw [setIntegral_congr_fun v.compact.measurableSet fd,ContinuousLinearMap.integral_apply]
  · simp only [ContinuousLinearMap.toSpanSingleton_apply,one_smul]
    exact integral_const_mul _ _
  · refine ContinuousOn.integrableOn_compact v.compact ?_
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn hg

/-- geo.surfaces.minimal.proof, step 2. A bump where `H` is not zero. -/
theorem stationary (hU : IsOpen U) (h4 : ContDiffOn ℝ 4 X U) (hX : Patch X U) :
    (∀ C h, Variation U C h → deriv (fun s => area (moved X h s) C) 0 = 0) ↔
      ∀ p ∈ U, H X p = 0 := by
  constructor
  · intro all p hp
    by_contra ne
    have cH := contH hU h4 hX
    have op : IsOpen (U ∩ (fun q => H X p * H X q) ⁻¹' Ioi 0) :=
      (continuousOn_const.mul cH).isOpen_inter_preimage hU isOpen_Ioi
    obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (op.mem_nhds ⟨hp,mul_self_pos.mpr ne⟩)
    let f : ContDiffBump p := ⟨r/2,r,by positivity,by linarith⟩
    have v : Variation U (Metric.closedBall p r) f :=
      ⟨isCompact_closedBall _ _,fun q hq => (sub hq).1,f.contDiff.contDiffOn,fun q _ hq =>
        f.zero_of_le_dist (not_le.mp hq).le⟩
    have z := all _ _ v
    rw [(firstVariation hU h4 hX v).deriv] at z
    have dpos : ∀ q ∈ U, 0 < dens X q := fun q hq => by
      rw [dens_eq]; exact sqrt_pos.mpr (hX.pos hq)
    let g (q : Par) := H X p * (H X q * f q * dens X q)
    have gc : ContinuousOn g (Metric.closedBall p r) := by
      have a := cH.mono v.sub
      have b := (contDens hU hX).mono v.sub
      have c := f.continuous.continuousOn (s := Metric.closedBall p r)
      unfold g; fun_prop
    have geq (q : Par) : g q = (H X p * H X q) * f q * dens X q := by unfold g; ring
    have pos : 0 < ∫ q in Metric.closedBall p r, g q := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · refine lt_of_lt_of_le (Metric.measure_ball_pos volume p hr) (measure_mono fun q hq => ?_)
        have hq' := Metric.ball_subset_closedBall hq
        refine ⟨?_,hq'⟩
        rw [Function.mem_support,geq]
        exact (mul_pos (mul_pos (sub hq').2 (f.pos_of_mem_ball hq)) (dpos q (sub hq').1)).ne'
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with q hq
        change 0 ≤ g q
        rw [geq]
        exact mul_nonneg (mul_nonneg (le_of_lt (sub hq).2) f.nonneg) (dpos q (sub hq).1).le
      · exact gc.integrableOn_compact (isCompact_closedBall _ _)
    unfold g at pos
    rw [integral_const_mul] at pos
    have : ∫ q in Metric.closedBall p r, H X q * f q * dens X q = 0 := by linarith
    rw [this,mul_zero] at pos
    exact lt_irrefl _ pos
  · intro z C h v
    rw [(firstVariation hU h4 hX v).deriv,setIntegral_congr_fun v.compact.measurableSet
      (g := fun _ => 0) fun p hp => by simp [z p (v.sub hp)]]
    simp

/-- geo.surfaces.minimal.proof. All claims: the moved patch is a patch for small `s`, the
derivative of its area, the condition `H = 0`, and the two examples. -/
theorem minimal :
    (∀ (U : Set Par) (X : Par → Vec), IsOpen U → ContDiffOn ℝ 4 X U → Patch X U →
      (∀ C h, Variation U C h → (∀ᶠ s in 𝓝 (0:ℝ), Patch (moved X h s) U) ∧
        HasDerivAt (fun s => area (moved X h s) C)
          (-2 * ∫ p in C, H X p * h p * dens X p) 0) ∧
      ((∀ C h, Variation U C h → deriv (fun s => area (moved X h s) C) 0 = 0) ↔
        ∀ p ∈ U, H X p = 0)) ∧
    ContDiff ℝ 4 Minimal.X ∧ Patch Minimal.X univ ∧ ContDiff ℝ 4 Y ∧ Patch Y univ ∧
    ∀ p, H Minimal.X p = 0 ∧ H Y p = 0 ∧ E₁ Minimal.X p = E₁ Y p ∧
      F₁ Minimal.X p = F₁ Y p ∧ G₁ Minimal.X p = G₁ Y p := by
  refine ⟨fun U X hU h4 hX => ⟨fun C h v => ⟨movedPatch hU h4 hX v,firstVariation hU h4 hX v⟩,
    stationary hU h4 hX⟩,smoothX,patchX,smoothY,patchY,fun p => ?_⟩
  obtain ⟨a,b,c⟩ := firstX p
  obtain ⟨a',b',c'⟩ := firstY p
  obtain ⟨l,m,n⟩ := secondX p
  obtain ⟨l',m',n'⟩ := secondY p
  refine ⟨?_,?_,a.trans a'.symm,b.trans b'.symm,c.trans c'.symm⟩
  · rw [H,a,b,c,l,m,n]; ring
  · rw [H,a',b',c',l',m',n']; ring

end
end Arche.Lessons.Surfaces.Minimal
