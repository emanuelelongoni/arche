import Mathlib

open Set Real MeasureTheory intervalIntegral
namespace Arche.Lessons.Curves.RotationIndex

def triangle (L : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ L}

noncomputable def avg (T : ℝ → ℂ) (s t : ℝ) :=
  ∫ u in (0:ℝ)..1, T (s + (t-s)*u)

noncomputable def chord (T : ℝ → ℂ) (L : ℝ) (p : ℝ × ℝ) :=
  avg T p.1 p.2 - avg T p.2 (p.1 + L)

lemma chordCont {T : ℝ → ℂ} (ct : Continuous T) (L : ℝ) :
    Continuous (chord T L) := by
  have h : Continuous (fun p : ℝ × ℝ => avg T p.1 p.2) :=
    continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) (s := fun _ : ℝ × ℝ => (1:ℝ))
      (f := fun (p : ℝ × ℝ) u => T (p.1 + (p.2-p.1)*u)) (by unfold Function.uncurry; fun_prop)
      continuous_const
  have k : Continuous (fun p : ℝ × ℝ => avg T p.2 (p.1+L)) := by
    exact h.comp (f := fun p : ℝ × ℝ => (p.2,p.1+L)) (by fun_prop)
  exact h.sub k

variable {T γ : ℝ → ℂ} {L : ℝ}

lemma avgEq (ct : Continuous T) (d : ∀ t, HasDerivAt γ (T t) t)
    {s t : ℝ} (h : s < t) : avg T s t = (t-s)⁻¹ • (γ t - γ s) := by
  rw [avg, integral_comp_add_mul T (sub_pos.mpr h).ne', mul_zero, add_zero, mul_one,
    add_sub_cancel, integral_eq_sub_of_hasDerivAt (fun x _ => d x) (ct.intervalIntegrable _ _)]

lemma diagonal (hl : 0 < L) (ct : Continuous T) (d : ∀ t, HasDerivAt γ (T t) t)
    (per : Function.Periodic γ L) (s : ℝ) : chord T L (s,s) = T s := by
  change avg T s s - avg T s (s+L) = _
  rw [avgEq ct d (by linarith : s < s+L), per s]
  simp [avg]

lemma corner (hl : 0 < L) (ct : Continuous T) (d : ∀ t, HasDerivAt γ (T t) t)
    (per : Function.Periodic γ L) : chord T L (0,L) = -T L := by
  change avg T 0 L - avg T L (0+L) = _
  have e := per 0
  rw [zero_add] at e
  rw [avgEq ct d hl, e, zero_add]
  simp [avg]

lemma oriented (ct : Continuous T) (d : ∀ t, HasDerivAt γ (T t) t)
    (per : Function.Periodic γ L) {s t : ℝ} (h : s < t) (k : t < s+L) :
    ∃ r : ℝ, 0 < r ∧ chord T L (s,t) = r • (γ t - γ s) := by
  refine ⟨(t-s)⁻¹ + (s+L-t)⁻¹, by have := sub_pos.mpr h; have := sub_pos.mpr k; positivity, ?_⟩
  change avg T s t - avg T t (s+L) = _
  rw [avgEq ct d h, avgEq ct d k, per s, ← neg_sub (γ t) (γ s), smul_neg,
    sub_neg_eq_add, add_smul]

lemma liftChord (hl : 0 < L) (ct : Continuous T) (d : ∀ t, HasDerivAt γ (T t) t)
    (per : Function.Periodic γ L) (simple : ∀ s t, s < t → t < s+L → γ t ≠ γ s)
    (unit : ∀ t, ‖T t‖ = 1) :
    ∃ F : ℝ × ℝ → ℂ, ContinuousOn F (triangle L) ∧
      ∀ p ∈ triangle L, Complex.exp (F p) = chord T L p := by
  have cv : Convex ℝ (triangle L) := by
    rintro ⟨x,y⟩ ⟨hx,hxy,hy⟩ ⟨u,v⟩ ⟨hu,huv,hv⟩ a b ha hb hab
    change 0 ≤ a*x+b*u ∧ a*x+b*u ≤ a*y+b*v ∧ a*y+b*v ≤ L
    exact ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hu),
      add_le_add (mul_le_mul_of_nonneg_left hxy ha) (mul_le_mul_of_nonneg_left huv hb),
      (add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hv hb)).trans
        (by rw [← add_mul, hab, one_mul])⟩
  let base : triangle L := ⟨(0,0), le_rfl, le_rfl, hl.le⟩
  let := cv.contractibleSpace ⟨_,base.property⟩
  let := cv.locallyPathConnectedSpace (ℝ × ℝ)
  let f : C(triangle L, ℂ) := ⟨fun p => chord T L p, (chordCont ct L).comp continuous_subtypeVal⟩
  have nz (p : triangle L) : f p ≠ 0 := by
    obtain ⟨⟨s,t⟩,hs,h,ht⟩ := p
    change chord T L (s,t) ≠ 0
    change 0 ≤ s at hs
    change s ≤ t at h
    change t ≤ L at ht
    rcases h.eq_or_lt with rfl | st
    · rw [diagonal hl ct d per]
      exact norm_ne_zero_iff.mp (by rw [unit]; norm_num)
    by_cases k : t < s+L
    · obtain ⟨r,hr,e⟩ := oriented ct d per st k
      rw [e]
      exact smul_ne_zero hr.ne' (sub_ne_zero.mpr (simple s t st k))
    rw [show s = 0 by linarith, show t = L by linarith, corner hl ct d per]
    exact neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [unit]; norm_num))
  obtain ⟨g,⟨_,hg⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (Complex.exp_log (nz base)) (fun p => nz p)
  classical
  refine ⟨fun p => if h : p ∈ triangle L then g ⟨p,h⟩ else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    simpa [Set.restrict] using (show Continuous (fun p : triangle L => g p) from g.continuous)
  · intro p hp
    simp only [hp, dite_true]
    exact congrFun hg ⟨p,hp⟩

lemma trap {f : ℝ → ℝ} (hl : 0 < L) (c : ContinuousOn f (Icc 0 L))
    (start : f 0 = 0) (side : ∀ t ∈ Icc 0 L, 0 ≤ sin (f t)) :
    -(π/2) < f L ∧ f L < π/2 + π := by
  constructor
  · by_contra! h
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc' hl.le c
      (show -(π/2) ∈ Icc (f L) (f 0) from ⟨h,by linarith [pi_pos]⟩)
    have := side t ht
    rw [e, sin_neg, sin_pi_div_two] at this
    norm_num at this
  · by_contra! h
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc hl.le c
      (show π/2+π ∈ Icc (f 0) (f L) from ⟨by linarith [pi_pos],h⟩)
    have := side t ht
    rw [e, sin_add_pi, sin_pi_div_two] at this
    norm_num at this

lemma turn {f : ℝ → ℂ} (hl : 0 < L) (c : ContinuousOn f (Icc 0 L))
    (start : f 0 = 0) (finish : Complex.exp (f L) = -1)
    {r : ℝ} (hr : r = 1 ∨ r = -1)
    (side : ∀ t ∈ Icc 0 L, 0 ≤ r * (Complex.exp (f t)).im) :
    (f L).im = r * π := by
  have b := trap (f := fun t => r * (f t).im) hl
    (continuousOn_const.mul c.im) (by simp [start]) (by
      intro t ht
      have h := side t ht
      rw [Complex.exp_im, mul_left_comm] at h
      have k := nonneg_of_mul_nonneg_right h (exp_pos _)
      rcases hr with rfl | rfl <;> simpa using k)
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (finish.trans Complex.exp_pi_mul_I.symm)
  have e := congrArg Complex.im hn
  simp at e
  have pos := pi_pos
  rcases hr with rfl | rfl
  · rcases lt_trichotomy n 0 with h|h|h
    · have h' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [b.1]
    · simp [h] at e; simpa using e
    · have h' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [b.2]
  · rcases lt_trichotomy n (-1) with h|h|h
    · have h' : (n:ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
      nlinarith [b.2]
    · rw [e,h]; push_cast; ring
    · have h' : (0:ℝ) ≤ n := by exact_mod_cast (show 0 ≤ n by omega)
      nlinarith [b.1]

lemma sameChange {f g : ℝ → ℂ} (hl : 0 < L)
    (cf : ContinuousOn f (Icc 0 L)) (cg : ContinuousOn g (Icc 0 L))
    (eq : ∀ t ∈ Icc 0 L, Complex.exp (f t) = Complex.exp (g t)) :
    (f L).im - (f 0).im = (g L).im - (g 0).im := by
  let h := fun t => (f t - g t) - (f 0 - g 0)
  have he (t) (ht : t ∈ Icc 0 L) : Complex.exp (h t) = 1 := by
    unfold h
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, eq t ht, eq 0 ⟨le_rfl,hl.le⟩,
      div_self (Complex.exp_ne_zero _), div_self (Complex.exp_ne_zero _), div_one]
  have b := trap (f := fun t => (h t).im) hl ((cf.sub cg).sub continuousOn_const).im
    (by simp [h]) (by
      intro t ht
      have j := congrArg Complex.im (he t ht)
      rw [Complex.exp_im, Complex.one_im] at j
      exact ((mul_eq_zero.mp j).resolve_left (exp_pos _).ne').ge)
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (he L ⟨hl.le,le_rfl⟩)
  have e := congrArg Complex.im hn
  simp at e
  have pos := pi_pos
  rcases lt_trichotomy n 0 with k|k|k
  · have k' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [b.1]
  · simp [k,h] at e; linarith
  · have k' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [b.2]

/-- geo.curves.rotation-index.proof. Hopf's chord argument at a lowest point,
allowing both initial orientations. -/
theorem based (hl : 0 < L) (ct : Continuous T) (d : ∀ t, HasDerivAt γ (T t) t)
    (per : Function.Periodic γ L) (simple : ∀ s t, s < t → t < s+L → γ t ≠ γ s)
    (unit : ∀ t, ‖T t‖ = 1) (loop : T L = T 0)
    (low : ∀ t, (γ 0).im ≤ (γ t).im)
    {θ : ℝ → ℝ} (cθ : ContinuousOn θ (Icc 0 L))
    (ang : ∀ t ∈ Icc 0 L, Complex.exp (θ t * Complex.I) = T t) :
    θ L - θ 0 = 2*π ∨ θ L - θ 0 = -(2*π) := by
  have hz : (T 0).im = 0 :=
    (show IsLocalMin (fun t => (γ t).im) 0 from Filter.Eventually.of_forall low).hasDerivAt_eq_zero
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (d 0))
  let r := (T 0).re
  have realT : T 0 = (r : ℂ) := by apply Complex.ext <;> simp [r,hz]
  have hr : r = 1 ∨ r = -1 := by
    have e := unit 0
    rw [realT, Complex.norm_real, Real.norm_eq_abs] at e
    exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e
  obtain ⟨F,cF,hF⟩ := liftChord hl ct d per simple unit
  have a := hF (0,0) ⟨le_rfl,le_rfl,hl.le⟩
  have b := hF (0,L) ⟨le_rfl,hl.le,le_rfl⟩
  have z := hF (L,L) ⟨hl.le,le_rfl,le_rfl⟩
  rw [diagonal hl ct d per, realT] at a
  rw [corner hl ct d per, loop, realT] at b
  rw [diagonal hl ct d per, loop, realT] at z
  have upper (t) (ht : t ∈ Icc 0 L) : 0 ≤ (Complex.exp (F (0,t))).im := by
    rcases ht.1.eq_or_lt with e|h
    · rw [← e,a]; simp
    rcases ht.2.eq_or_lt with e|k
    · rw [e,b]; simp
    obtain ⟨w,hw,eq⟩ := oriented ct d per h (by linarith)
    rw [hF (0,t) ⟨le_rfl,ht⟩,eq,Complex.smul_im,smul_eq_mul,Complex.sub_im]
    exact mul_nonneg hw.le (sub_nonneg.mpr (low t))
  have lower (t) (ht : t ∈ Icc 0 L) : (Complex.exp (F (t,L))).im ≤ 0 := by
    rcases ht.1.eq_or_lt with e|h
    · rw [← e,b]; simp
    rcases ht.2.eq_or_lt with e|k
    · rw [e,z]; simp
    obtain ⟨w,hw,eq⟩ := oriented ct d per k (by linarith)
    have p := per 0
    rw [zero_add] at p
    rw [hF (t,L) ⟨ht.1,ht.2,le_rfl⟩,eq,Complex.smul_im,smul_eq_mul,Complex.sub_im,p]
    exact mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr (low t))
  have first := turn (f := fun t => F (0,t) - F (0,0)) hl
    ((cF.comp (s := Icc 0 L) (f := fun t => (0,t)) (by fun_prop) (fun _ ht => ⟨le_rfl,ht⟩)).sub
      continuousOn_const) (sub_self _) (by
        rw [Complex.exp_sub,b,a]; rcases hr with e|e <;> simp [e]) hr (by
          intro t ht
          rw [Complex.exp_sub,a]
          rcases hr with e|e <;> simpa [e,div_neg_eq_neg_div] using upper t ht)
  have second := turn (f := fun t => F (t,L) - F (0,L)) hl
    ((cF.comp (s := Icc 0 L) (f := fun t => (t,L)) (by fun_prop) (fun _ ht => ⟨ht.1,ht.2,le_rfl⟩)).sub
      continuousOn_const) (sub_self _) (by
        rw [Complex.exp_sub,z,b]; rcases hr with e|e <;> simp [e]) hr (by
          intro t ht
          rw [Complex.exp_sub,b]
          rcases hr with e|e <;> simpa [e,div_neg_eq_neg_div] using lower t ht)
  have diag := sameChange (f := fun t => F (t,t)) (g := fun t => θ t * Complex.I) hl
    (cF.comp (by fun_prop) (fun _ ht => ⟨ht.1,le_rfl,ht.2⟩))
    (cθ.ofReal.mul continuousOn_const) (by
      intro t ht
      rw [hF (t,t) ⟨ht.1,le_rfl,ht.2⟩, diagonal hl ct d per, ang t ht])
  simp only [Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re] at first second diag
  rcases hr with e|e
  · left; rw [e] at first second; linarith
  · right; rw [e] at first second; linarith

/-- geo.curves.rotation-index.proof. Extend periodically from the given
interval and move the origin of the parameter to a lowest point. -/
theorem rotation (hl : 0 < L) (cg : ContinuousOn γ (Icc 0 L))
    (ct : ContinuousOn T (Icc 0 L))
    (d : ∀ t ∈ Ioo 0 L, HasDerivAt γ (T t) t)
    (closed : γ 0 = γ L) (loop : T 0 = T L) (simple : InjOn γ (Ico 0 L))
    (unit : ∀ t ∈ Icc 0 L, ‖T t‖ = 1)
    {θ : ℝ → ℝ} (cθ : ContinuousOn θ (Icc 0 L))
    (ang : ∀ t ∈ Icc 0 L, Complex.exp (θ t * Complex.I) = T t) :
    θ L - θ 0 = 2*π ∨ θ L - θ 0 = -(2*π) := by
  let _ : Fact (0 < L) := ⟨hl⟩
  let U := fun t : ℝ => AddCircle.liftIco L 0 T (t : AddCircle L)
  have cu : Continuous U := (AddCircle.liftIco_zero_continuous loop ct).comp (by fun_prop)
  have pu : Function.Periodic U L := by intro x; simp only [U,AddCircle.coe_add_period]
  have agrees : EqOn U T (Icc 0 L) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl|h
    · have e := pu 0
      rw [zero_add] at e
      exact e.trans ((AddCircle.liftIco_zero_coe_apply ⟨le_rfl,hl⟩).trans loop)
    exact AddCircle.liftIco_zero_coe_apply ⟨hx.1,h⟩
  let G := fun t => γ 0 + ∫ x in (0:ℝ)..t, U x
  have dg (t) : HasDerivAt G (U t) t :=
    (integral_hasDerivAt_right (cu.intervalIntegrable _ _)
      (cu.stronglyMeasurableAtFilter _ _) cu.continuousAt).const_add _
  have eg : EqOn G γ (Icc 0 L) := by
    intro t ht
    unfold G
    rw [integral_congr (g := T) (by rw [uIcc_of_le ht.1]; exact agrees.mono (Icc_subset_Icc le_rfl ht.2))]
    rw [integral_eq_sub_of_hasDerivAt_of_le ht.1 (cg.mono (Icc_subset_Icc le_rfl ht.2))
      (fun x hx => d x ⟨hx.1,hx.2.trans_le ht.2⟩) (ct.mono
        (Icc_subset_Icc le_rfl ht.2) |>.intervalIntegrable_of_Icc ht.1)]
    abel
  have pg : Function.Periodic G L := by
    intro t
    have e := eg (right_mem_Icc.mpr hl.le)
    change γ 0 + (∫ x in (0:ℝ)..L, U x) = γ L at e
    unfold G
    rw [← integral_add_adjacent_intervals (cu.intervalIntegrable 0 t)
      (cu.intervalIntegrable t (t+L)), pu.intervalIntegral_add_eq t 0, zero_add,
      show (∫ x in (0:ℝ)..L, U x) = 0 by rw [← closed] at e; exact add_eq_left.mp e,
      add_zero]
  have rep (t : ℝ) : ∃ x ∈ Ico 0 L, (x : AddCircle L) = (t : AddCircle L) := by
    have h := AddCircle.coe_image_Ico_eq L 0
    rw [zero_add] at h
    exact (show (t : AddCircle L) ∈ _ from h.ge (mem_univ _))
  have normU (t) : ‖U t‖ = 1 := by
    obtain ⟨x,hx,e⟩ := rep t
    rw [← pu.lift_coe t, ← e, pu.lift_coe, agrees (Ico_subset_Icc_self hx)]
    exact unit _ (Ico_subset_Icc_self hx)
  have inj (s t) (h : s < t) (k : t < s+L) : G t ≠ G s := by
    intro eq
    obtain ⟨x,hx,ex⟩ := rep s
    obtain ⟨y,hy,ey⟩ := rep t
    rw [← pg.lift_coe t, ← pg.lift_coe s, ← ex, ← ey, pg.lift_coe, pg.lift_coe,
      eg (Ico_subset_Icc_self hy), eg (Ico_subset_Icc_self hx)] at eq
    rw [simple hy hx eq] at ey
    exact h.ne (AddCircle.injOn_coe_Ico L s ⟨le_rfl,h.trans k⟩ ⟨h.le,k⟩ (ex.symm.trans ey))
  obtain ⟨m,hm,low⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hl.le) cg.im
  have bottom (t) : (G (0+m)).im ≤ (G (t+m)).im := by
    obtain ⟨x,hx,e⟩ := rep (t+m)
    rw [zero_add, eg hm, ← pg.lift_coe (t+m), ← e, pg.lift_coe, eg (Ico_subset_Icc_self hx)]
    exact low (Ico_subset_Icc_self hx)
  have nz (t) : U t ≠ 0 := norm_ne_zero_iff.mp (by rw [normU]; norm_num)
  obtain ⟨H,⟨_,eqH⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨U,cu⟩ (Complex.exp_log (nz 0)) (fun t => nz t)
  have eh (x) : Complex.exp (H x) = U x := congrFun eqH x
  have axis (x) : Complex.exp ((H x).im * Complex.I) = U x := by
    have z := normU x
    rw [← eh, Complex.norm_exp, Real.exp_eq_one_iff] at z
    rw [← eh]
    congr 1
    apply Complex.ext <;> simp [z]
  have change₁ := sameChange (f := H) (g := fun t => θ t * Complex.I) hl
    H.continuous.continuousOn (cθ.ofReal.mul continuousOn_const)
    (fun t ht => by rw [eh,ang t ht,agrees ht])
  simp only [Complex.mul_I_im,Complex.ofReal_re] at change₁
  have change₂ : (H (m+L)).im - (H m).im = (H L).im - (H 0).im := by
    rcases hm.1.eq_or_lt with h|h
    · rw [← h,zero_add]
    have e := sameChange (f := fun t => H (t+L)) (g := H) h
      (by fun_prop) H.continuous.continuousOn (fun t _ => by rw [eh,eh,pu t])
    rw [zero_add] at e
    linarith
  have result := based (γ := fun t => G (t+m)) (T := fun t => U (t+m))
    (θ := fun t => (H (t+m)).im) hl (by fun_prop)
    (fun t => HasDerivAt.comp_add_const t m (dg _))
    (fun t => by dsimp; rw [add_right_comm,pg _])
    (fun s t h k => inj _ _ (by linarith) (by linarith)) (fun t => normU _)
    (by rw [zero_add,add_comm,pu m]) bottom (by fun_prop) (fun t _ => axis _)
  rw [zero_add,add_comm L,change₂,change₁] at result
  exact result

end Arche.Lessons.Curves.RotationIndex
