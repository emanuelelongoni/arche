import Mathlib
import Arche.Lessons.ComplexAnalysis.OpenMapping
import Arche.Lessons.Conformal.Injective
import Arche.Lessons.Univalent.Distortion
import Arche.Lessons.Univalent.SharedB

open Set Filter Metric Topology Complex MeasureTheory
open scoped ComplexConjugate Real
noncomputable section
namespace Arche.Lessons.Univalent.Radius
open Defs SharedB Arche.Lessons.Conformal

variable {f : ℂ → ℂ} {r : ℝ} {z z₀ : ℂ}

/-- The function whose real part is the speed of the turning tangent. -/
def turn (f : ℂ → ℂ) (z : ℂ) : ℂ := 1 + z * deriv (deriv f) z / deriv f z

lemma root : (√3:ℝ)^2 = 3 ∧ 1 < √3 ∧ √3 < 2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  refine ⟨h,?_,?_⟩
  · rw [Real.lt_sqrt] <;> norm_num
  · rw [Real.sqrt_lt'] <;> norm_num

/-- The first step. -/
lemma step1 (hf : S f) (hz : ‖z‖ < 2 - √3) : 0 < (turn f z).re := by
  obtain ⟨s,s1,s2⟩ := root
  have z1 : ‖z‖ < 1 := by linarith
  have n0 := norm_nonneg z
  have h := (Distortion.distortion.1 f hf z (mem_D.mpr z1)).1
  have h' := (abs_le.mp ((abs_re_le_norm _).trans h)).1
  rw [sub_re,ofReal_re] at h'
  have p : 0 < 1 - ‖z‖^2 := by nlinarith
  have e : 1 + 2*‖z‖^2/(1-‖z‖^2) - 4*‖z‖/(1-‖z‖^2) = (1 - 4*‖z‖ + ‖z‖^2)/(1-‖z‖^2) := by
    field_simp; ring
  have q : 0 < (1 - 4*‖z‖ + ‖z‖^2)/(1-‖z‖^2) := by
    apply div_pos _ p
    have : 1 - 4*‖z‖ + ‖z‖^2 = (2-√3-‖z‖)*(2+√3-‖z‖) := by linear_combination s
    rw [this]
    exact mul_pos (by linarith) (by linarith)
  rw [turn,add_re,one_re]
  linarith

/-- The real linear function `w ↦ Re(e^{-iα} w)`. -/
def side (α : ℝ) (w : ℂ) : ℝ := (exp (-(α*I)) * w).re

/-- The tangent of the image of the circle turns once around. -/
lemma tangent (hf : S f) (r1 : r < 1) (h0 : ‖z₀‖ = r) (rp : 0 < r) :
    ∃ F : ℝ → ℝ, (∀ t : ℝ, HasDerivAt F (turn f (z₀ * exp (t*I))).re t) ∧ F (2*π) - F 0 = 2*π ∧
      ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (z₀ * exp (t*I)))
        (‖z₀ * exp (t*I) * deriv f (z₀ * exp (t*I))‖ * exp (F t * I)) t := by
  let c := fun t : ℝ => z₀ * exp (t*I)
  have nc (t : ℝ) : ‖c t‖ = r := by simp [c,h0,norm_exp_ofReal_mul_I]
  have cD (t : ℝ) : c t ∈ D := mem_D.mpr (by rw [nc]; exact r1)
  have ne (t) := (Injective.injective open_D hf.diff hf.inj).1 (c t) (cD t)
  have d1 := hf.diff.deriv open_D
  have d2 := d1.deriv open_D
  have dt : DifferentiableOn ℂ (turn f) D :=
    (differentiableOn_const 1).add ((differentiableOn_id.mul d2).div d1
      (Injective.injective open_D hf.diff hf.inj).1)
  have dc (t : ℝ) : HasDerivAt c (I * c t) t := by
    have := (((hasDerivAt_id (t:ℂ)).mul_const I).cexp.const_mul z₀).comp_ofReal
    refine this.congr_deriv ?_
    simp only [c,id]; ring
  have cc : Continuous c := by fun_prop
  let u := fun t : ℝ => I * turn f (c t)
  have cu : Continuous u := continuous_const.mul (dt.continuousOn.comp_continuous cc cD)
  let G := fun t : ℝ => I * c t * deriv f (c t)
  let Λ := fun t : ℝ => log (G 0) + ∫ s in (0:ℝ)..t, u s
  have dΛ (t : ℝ) : HasDerivAt Λ (u t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cu.intervalIntegrable _ _)
      (cu.stronglyMeasurableAtFilter _ _) cu.continuousAt).const_add _
  have c0 (t : ℝ) : c t ≠ 0 := norm_ne_zero_iff.mp (by rw [nc]; exact rp.ne')
  have G0 (t : ℝ) : G t ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero (c0 t)) (ne t)
  have dG (t : ℝ) : HasDerivAt G (u t * G t) t := by
    have h2 := ((d1.differentiableAt (nhds_D (cD t))).hasDerivAt.comp t (dc t))
    refine (((dc t).const_mul I).mul h2).congr_deriv ?_
    have := ne t
    simp only [u,G,turn,Function.comp_apply]
    field_simp
  have exp_eq (t : ℝ) : G t = exp (Λ t) := by
    have d (t : ℝ) : HasDerivAt (fun t => G t * exp (-Λ t)) 0 t :=
      ((dG t).mul (dΛ t).neg.cexp).congr_deriv (by ring)
    have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
    have L0 : exp (Λ 0) = G 0 := by simp [Λ,exp_log (G0 0)]
    simp only [exp_neg,L0,mul_inv_cancel₀ (G0 0)] at e
    exact (mul_inv_eq_one₀ (exp_ne_zero _)).mp e
  refine ⟨fun t => (Λ t).im,fun t => ?_,?_,fun t => ?_⟩
  · refine (imCLM.hasFDerivAt.comp_hasDerivAt t (dΛ t)).congr_deriv ?_
    simp [u,c]
  · -- the mean value of a holomorphic function over a circle
    have av : Real.circleAverage (turn f) 0 r = turn f 0 := by
      apply DiffContOnCl.circleAverage
      rw [abs_of_pos rp]
      exact dt.diffContOnCl_ball (closedBall_subset_ball r1)
    rw [Real.circleAverage_eq_integral_add (arg z₀)] at av
    have ec (t : ℝ) : circleMap 0 r (t + arg z₀) = c t := by
      simp only [circleMap,c,zero_add]
      nth_rw 2 [← norm_mul_exp_arg_mul_I z₀]
      rw [h0,mul_assoc,← exp_add]
      congr 2; push_cast; ring
    simp only [ec] at av
    have i : (∫ t in (0:ℝ)..2*π, turn f (c t)) = 2*π := by
      have p : (2*π:ℝ) ≠ 0 := by positivity
      rw [inv_smul_eq_iff₀ p] at av
      rw [av]; simp [turn]
    have : ∫ s in (0:ℝ)..2*π, u s = I * (2*π) := by
      simp only [u]; rw [intervalIntegral.integral_const_mul,i]
    simp only [Λ,this,intervalIntegral.integral_same,add_im]
    simp
  · refine ((hf.diff.differentiableAt (nhds_D (cD t))).hasDerivAt.comp t (dc t)).congr_deriv ?_
    have e : deriv f (c t) * (I * c t) = exp (Λ t) := by rw [← exp_eq]; simp only [G]; ring
    have n : ‖c t * deriv f (c t)‖ = Real.exp (Λ t).re := by
      rw [← norm_exp,← e,norm_mul,norm_mul (deriv f (c t)),norm_mul I,norm_I]; ring
    change deriv f (c t) * (I * c t) = ‖c t * deriv f (c t)‖ * _
    rw [e,n,ofReal_exp,← exp_add,re_add_im]

/-- Moving a point in the direction `e^{iα}` increases `side α`: open sets have no greatest value. -/
lemma no_max {V : Set ℂ} (o : IsOpen V) (α : ℝ) {w : ℂ} (hw : w ∈ V) :
    ∃ v ∈ V, side α w < side α v := by
  obtain ⟨ε,e0,sub⟩ := Metric.isOpen_iff.mp o w hw
  refine ⟨w + ((ε/2 : ℝ):ℂ) * exp (α*I),sub ?_,?_⟩
  · rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_exp_ofReal_mul_I,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  · have e : exp (-(α*I)) * (w + ((ε/2 : ℝ):ℂ) * exp (α*I)) = exp (-(α*I)) * w + ((ε/2 : ℝ):ℂ) := by
      rw [mul_add,mul_left_comm,← exp_add]; simp
    rw [side,side,e,add_re,ofReal_re]
    linarith

/-- The second step: supporting lines. -/
lemma step2 (hf : S f) (rp : 0 < r) (hr : r < 2 - √3) (h0 : ‖z₀‖ = r) :
    ∃ α : ℝ, ∀ z ∈ ball (0:ℂ) r, side α (f z) < side α (f z₀) := by
  obtain ⟨-,s1,s2⟩ := root
  have r1 : r < 1 := by linarith
  obtain ⟨F,dF,F1,dΓ⟩ := tangent hf r1 h0 rp
  let α := F 0 - π/2
  let φ := fun t : ℝ => side α (f (z₀ * exp (t*I)))
  have dφ (t : ℝ) : HasDerivAt φ
      (‖z₀ * exp (t*I) * deriv f (z₀ * exp (t*I))‖ * Real.cos (F t - α)) t := by
    refine (reCLM.hasFDerivAt.comp_hasDerivAt t ((dΓ t).const_mul (exp (-(α*I))))).congr_deriv ?_
    rw [reCLM_apply,mul_left_comm,← exp_add,re_ofReal_mul]
    congr 1
    rw [show -(α*I) + F t*I = ((F t - α : ℝ):ℂ)*I by push_cast; ring,exp_ofReal_mul_I_re]
  have mono : StrictMono F := strictMono_of_deriv_pos fun t => by
    rw [(dF t).deriv]
    exact step1 hf (by rw [norm_mul,norm_exp_ofReal_mul_I,h0,mul_one]; exact hr)
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun t => (dF t).continuousAt
  have pp := Real.pi_pos
  obtain ⟨τ,hτ,eτ⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ 2*π) cF.continuousOn
    (show F 0 + π ∈ Icc (F 0) (F (2*π)) from ⟨by linarith,by linarith⟩)
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun t => (dφ t).continuousAt
  have down : AntitoneOn φ (Icc 0 τ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cφ.continuousOn
      (fun t _ => (dφ t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(dφ t).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
      (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)
    · have := mono ht.1; simp only [α]; linarith
    · have := mono ht.2; simp only [α]; linarith
  have up : MonotoneOn φ (Icc τ (2*π)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cφ.continuousOn
      (fun t _ => (dφ t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(dφ t).deriv]
    refine mul_nonneg (norm_nonneg _) ?_
    rw [← Real.cos_sub_two_pi]
    apply Real.cos_nonneg_of_mem_Icc
    have h1 := mono ht.1
    have h2 := mono ht.2
    constructor <;> simp only [α] <;> linarith
  have ends : φ (2*π) = φ 0 := by simp [φ,exp_two_pi_mul_I]
  have top (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : φ t ≤ φ 0 := by
    rcases le_total t τ with h | h
    · exact down ⟨le_rfl,hτ.1⟩ ⟨ht.1,h⟩ ht.1
    · rw [← ends]; exact up ⟨h,ht.2⟩ ⟨hτ.2,le_rfl⟩ ht.2
  have circle (z : ℂ) (hz : ‖z‖ = r) : side α (f z) ≤ side α (f z₀) := by
    have n0 : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [h0]; exact rp.ne')
    have nq : ‖z/z₀‖ = 1 := by rw [norm_div,hz,h0,div_self rp.ne']
    have eq : z = z₀ * exp (arg (z/z₀) * I) := by
      have := norm_mul_exp_arg_mul_I (z/z₀)
      rw [nq,ofReal_one,one_mul] at this
      rw [this]; field_simp
    have φ0 : φ 0 = side α (f z₀) := by simp [φ]
    rw [← φ0]
    have a1 := neg_pi_lt_arg (z/z₀)
    have a2 := arg_le_pi (z/z₀)
    rcases le_total 0 (arg (z/z₀)) with h | h
    · have := top (arg (z/z₀)) ⟨h,by linarith⟩
      simp only [φ] at this
      rwa [← eq] at this
    · have := top (arg (z/z₀) + 2*π) ⟨by linarith,by linarith⟩
      have e : exp (((arg (z/z₀) + 2*π : ℝ):ℂ) * I) = exp (arg (z/z₀) * I) := by
        push_cast; rw [add_mul,exp_add,exp_two_pi_mul_I,mul_one]
      simp only [φ,e] at this
      rwa [← eq] at this
  -- the greatest value on the closed disc is not attained inside
  have sub : closedBall (0:ℂ) r ⊆ D := closedBall_subset_ball r1
  have cs : Continuous (side α) := by unfold side; fun_prop
  obtain ⟨m,hm,mm⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn ⟨0,mem_closedBall_self rp.le⟩
    (cs.comp_continuousOn (hf.diff.continuousOn.mono sub))
  have op : IsOpen (f '' ball 0 r) := (Injective.injective isOpen_ball
    (hf.diff.mono (ball_subset_closedBall.trans sub))
    (hf.inj.mono (ball_subset_closedBall.trans sub))).2.1
  have inner (z) (hz : z ∈ ball (0:ℂ) r) : side α (f z) < side α (f m) := by
    obtain ⟨_,⟨v,hv,rfl⟩,lt⟩ := no_max op α (mem_image_of_mem f hz)
    exact lt.trans_le (mm (ball_subset_closedBall hv))
  have hm' : ‖m‖ = r := le_antisymm (by simpa using hm) (not_lt.mp fun lt =>
    lt_irrefl _ (inner m (by simpa using lt)))
  exact ⟨α,fun z hz => (inner z hz).trans_le (circle m hm')⟩

/-- A connected set that is not contained in an open set contains a boundary point of it. -/
lemma meets {U C : Set ℂ} (o : IsOpen U) (c : IsPreconnected C) (h : (C ∩ U).Nonempty)
    (h' : (C \ U).Nonempty) : ∃ w ∈ C, w ∈ closure U ∧ w ∉ U := by
  by_contra! no
  obtain ⟨v,hv,nv⟩ := h'
  obtain ⟨x,-,x1,x2⟩ := c U (closure U)ᶜ o isClosed_closure.isOpen_compl
    (fun w hw => (em (w ∈ closure U)).imp (no w hw) id) h ⟨v,hv,fun e => nv (no v hv e)⟩
  exact x2 (subset_closure x1)

/-- The third step for radii below `2 - √3`. -/
lemma convex_lt (hf : S f) (rp : 0 < r) (hr : r < 2 - √3) : Convex ℝ (f '' ball 0 r) := by
  obtain ⟨-,s1,s2⟩ := root
  have r1 : r < 1 := by linarith
  have sub : closedBall (0:ℂ) r ⊆ D := closedBall_subset_ball r1
  rw [convex_iff_segment_subset]
  rintro w₁ hw₁ w₂ hw₂
  by_contra no
  obtain ⟨v,hv,nv⟩ := not_subset.mp no
  have op : IsOpen (f '' ball 0 r) := (Injective.injective isOpen_ball
    (hf.diff.mono (ball_subset_closedBall.trans sub))
    (hf.inj.mono (ball_subset_closedBall.trans sub))).2.1
  obtain ⟨w,hw,fw⟩ := meets op (convex_segment w₁ w₂).isPreconnected
    ⟨w₁,left_mem_segment ℝ _ _,hw₁⟩ ⟨v,hv,nv⟩
  have cl : closure (f '' ball 0 r) ⊆ f '' closedBall 0 r :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn (hf.diff.continuousOn.mono sub)).isClosed
  obtain ⟨z₀,hz₀,rfl⟩ := cl fw.1
  have n0 : ‖z₀‖ = r := le_antisymm (by simpa using hz₀) (not_lt.mp fun lt =>
    fw.2 ⟨z₀,by simpa using lt,rfl⟩)
  obtain ⟨α,hα⟩ := step2 hf rp hr n0
  obtain ⟨z₁,h₁,rfl⟩ := hw₁
  obtain ⟨z₂,h₂,rfl⟩ := hw₂
  obtain ⟨a,b,a0,b0,ab,e⟩ := hw
  have l : side α (f z₀) = a * side α (f z₁) + b * side α (f z₂) := by
    rw [← e]
    simp only [side,Complex.real_smul,mul_add,add_re]
    rw [mul_left_comm,re_ofReal_mul,mul_left_comm (exp _),re_ofReal_mul]
  have g₁ := hα z₁ h₁
  have g₂ := hα z₂ h₂
  rcases a0.eq_or_lt with rfl | ap
  · rw [zero_add] at ab
    rw [ab] at l; linarith
  · have m : a * side α (f z₀) + b * side α (f z₀) = side α (f z₀) := by
      rw [← add_mul,ab,one_mul]
    linarith [mul_lt_mul_of_pos_left g₁ ap,mul_le_mul_of_nonneg_left g₂.le b0]

/-- The third step. -/
lemma step3 (hf : S f) (hr : r ≤ 2 - √3) : Convex ℝ (f '' ball 0 r) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨z₁,h₁,rfl⟩ _ ⟨z₂,h₂,rfl⟩
  rw [mem_ball_zero_iff] at h₁ h₂
  obtain ⟨q,q1,q2⟩ := exists_between (max_lt h₁ h₂)
  have qp : 0 < q := (norm_nonneg z₁).trans_lt ((le_max_left _ _).trans_lt q1)
  exact ((convex_lt hf qp (q2.trans_le hr)).segment_subset
    ⟨z₁,by simpa using (le_max_left _ _).trans_lt q1,rfl⟩
    ⟨z₂,by simpa using (le_max_right _ _).trans_lt q1,rfl⟩).trans
    (image_mono (ball_subset_ball q2.le))

/-- The derivative of `w k'(w)`. -/
lemma weight_deriv (hz : z ∈ D) :
    HasDerivAt (fun w : ℂ => w * ((1+w)/(1-w)^3)) ((1+4*z+z^2)/(1-z)^4) z := by
  have n : 1 - z ≠ 0 := by simpa using den_ne (c := 1) (by simp) hz
  refine ((hasDerivAt_id' z).mul (((hasDerivAt_id' z).const_add 1).fun_div
    (((hasDerivAt_id' z).const_sub 1).fun_pow 3) (pow_ne_zero 3 n))).congr_deriv ?_
  field_simp
  push_cast
  ring

/-- The fourth step: the Koebe function. -/
lemma step4 (hr : 2 - √3 < r) (r1 : r < 1) : ¬ Convex ℝ (koebe '' ball 0 r) := by
  intro cv
  obtain ⟨s,s1,s2⟩ := root
  have rp : 0 < r := by linarith
  have sub : closedBall (0:ℂ) r ⊆ D := closedBall_subset_ball r1
  have cont := koebe_mem.diff.continuousOn.mono sub
  have cl : closure (koebe '' ball 0 r) = koebe '' closedBall 0 r := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall _ _).image_of_continuousOn cont).isClosed
    · have := ContinuousOn.image_closure (s := ball (0:ℂ) r) (f := koebe)
        (by rw [closure_ball _ rp.ne']; exact cont)
      rwa [closure_ball _ rp.ne'] at this
  have cK : Convex ℝ (koebe '' closedBall 0 r) := cl ▸ cv.closure
  let y := fun t : ℝ => -(r:ℂ) * exp (t*I)
  have ny (t : ℝ) : ‖y t‖ = r := by
    simp [y,norm_exp_ofReal_mul_I,abs_of_pos rp]
  have yD (t : ℝ) : y t ∈ D := mem_D.mpr (by rw [ny]; exact r1)
  let x := fun t : ℝ => (koebe (y t)).re
  -- `x t` is a real point of the convex set, so it is not left of `k(-r)`
  have low (t : ℝ) : x 0 ≤ x t := by
    have m1 : koebe (y t) ∈ koebe '' closedBall 0 r := ⟨_,by simpa using (ny t).le,rfl⟩
    have m2 : conj (koebe (y t)) ∈ koebe '' closedBall 0 r :=
      ⟨conj (y t),by simpa using (ny t).le,koebe_conj _⟩
    have m3 : ((x t : ℝ) : ℂ) ∈ koebe '' closedBall 0 r := by
      have := cK m1 m2 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      convert this using 1
      rw [← smul_add,Complex.add_conj,Complex.real_smul]
      push_cast; ring
    obtain ⟨z,hz,e⟩ := m3
    have zr := koebe_real (sub hz) (by rw [e,ofReal_im])
    have nz : |z.re| ≤ r := (abs_re_le_norm z).trans (by simpa using hz)
    rw [← zr,koebe_ofReal,ofReal_inj] at e
    have x0 : x 0 = kr (-r) := by
      have : y 0 = ((-r : ℝ):ℂ) := by simp [y]
      simp only [x]; rw [this,koebe_ofReal,ofReal_re]
    rw [x0,← e]
    rcases (abs_le.mp nz).1.eq_or_lt with h | h
    · rw [h]
    · exact (kr_lt (by linarith) h (by linarith [(abs_le.mp nz).2])).le
  have dy (t : ℝ) : HasDerivAt y (I * y t) t := by
    have := (((hasDerivAt_id (t:ℂ)).mul_const I).cexp.const_mul (-(r:ℂ))).comp_ofReal
    refine this.congr_deriv ?_
    simp only [y,id]; ring
  have d1 (t : ℝ) : HasDerivAt x (I * (y t * ((1+y t)/(1-y t)^3))).re t := by
    refine (reCLM.hasFDerivAt.comp_hasDerivAt t ((koebe_deriv (yD t)).comp t (dy t))).congr_deriv ?_
    rw [reCLM_apply]; congr 1; ring
  have d2 : HasDerivAt (deriv x) (r*(1-4*r+r^2)/(1+r)^4) 0 := by
    have e : deriv x = fun t => (I * (y t * ((1+y t)/(1-y t)^3))).re := funext fun t => (d1 t).deriv
    rw [e]
    refine (reCLM.hasFDerivAt.comp_hasDerivAt 0
      (((weight_deriv (yD 0)).comp 0 (dy 0)).const_mul I)).congr_deriv ?_
    have y0 : y 0 = ((-r : ℝ):ℂ) := by simp [y]
    have : I * ((1+4*y 0+y 0^2)/(1-y 0)^4 * (I * y 0)) = ((r*(1-4*r+r^2)/(1+r)^4 : ℝ) : ℂ) := by
      rw [y0]
      have : I * ((1+4*((-r:ℝ):ℂ)+((-r:ℝ):ℂ)^2)/(1-((-r:ℝ):ℂ))^4 * (I * ((-r:ℝ):ℂ))) =
        (I*I) * ((1+4*((-r:ℝ):ℂ)+((-r:ℝ):ℂ)^2)/(1-((-r:ℝ):ℂ))^4 * ((-r:ℝ):ℂ)) := by ring
      rw [this,I_mul_I]
      push_cast
      ring
    rw [reCLM_apply,this,ofReal_re]
  have neg : r*(1-4*r+r^2)/(1+r)^4 < 0 := by
    apply div_neg_of_neg_of_pos _ (by positivity)
    apply mul_neg_of_pos_of_neg rp
    have : 1 - 4*r + r^2 = (2-√3-r)*(2+√3-r) := by linear_combination s
    rw [this]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have zero : deriv x 0 = 0 := by
    have : IsLocalMin x 0 := Eventually.of_forall low
    exact this.deriv_eq_zero
  have max := isLocalMax_of_deriv_deriv_neg (by rw [d2.deriv]; exact neg) zero (d1 0).continuousAt
  have const : x =ᶠ[𝓝 0] fun _ => x 0 := by
    filter_upwards [max] with t ht using le_antisymm ht (low t)
  have : deriv (deriv x) 0 = 0 := by
    rw [const.deriv.deriv_eq]; simp
  rw [d2.deriv] at this
  exact neg.ne this

/-- ana.univalent.radius.proof. The tangent of the image of a circle turns once around, which gives
supporting lines. For the Koebe function the real part of `k(-r e^{it})` has a strict maximum. -/
theorem radius :
    (∀ f, S f → ∀ r : ℝ, 0 < r → r ≤ 2 - √3 → Convex ℝ (f '' ball 0 r)) ∧
    ∀ r : ℝ, 2 - √3 < r → r < 1 → ¬ Convex ℝ (koebe '' ball 0 r) :=
  ⟨fun _ hf _ _ hr => step3 hf hr,fun _ hr r1 => step4 hr r1⟩

end Arche.Lessons.Univalent.Radius
