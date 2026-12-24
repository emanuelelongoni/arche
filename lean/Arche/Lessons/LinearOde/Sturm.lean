import Mathlib

namespace Arche.Lessons.LinearOde.Sturm
open Set Filter Topology
noncomputable section
abbrev F := ℝ → ℝ
variable {J : Set ℝ} {p q Q y v z w : F} {a b : ℝ}

def Sol (J : Set ℝ) (p q y v : F) := ∀ t ∈ J,
  HasDerivWithinAt y (v t) J t ∧ HasDerivWithinAt v (-p t*v t-q t*y t) J t

def Adj (y : F) (a b : ℝ) := a < b ∧ y a = 0 ∧ y b = 0 ∧ ∀ t ∈ Ioo a b, y t ≠ 0

private lemma unique (j : OrdConnected J) (cp : ContinuousOn p J) (cq : ContinuousOn q J)
    (h : Sol J p q y v) (ha : a ∈ J) (ya : y a = 0) (va : v a = 0) :
    ∀ b ∈ J, y b = 0 := by
  intro b hb
  have sub : uIcc a b ⊆ J := j.uIcc_subset ha hb
  obtain ⟨C,c⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((cp.norm.add cq.norm).mono sub)
  let V := fun t (u : ℝ × ℝ) => (u.2, -p t*u.2-q t*u.1)
  let K := (1 + |C|).toNNReal
  have lip (t) (ht : t ∈ uIcc a b) : LipschitzOnWith K (V t) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x u
    have H := c t ht
    simp only [Pi.add_apply] at H
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at H
    rw [Prod.dist_eq]
    have X : |x.1-u.1| ≤ dist x u := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left ..
    have Y : |x.2-u.2| ≤ dist x u := by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact le_max_right ..
    simp only [V,Real.dist_eq,K,Real.coe_toNNReal (1 + |C|) (by positivity)]
    apply max_le
    · nlinarith [dist_nonneg (x := x) (y := u), abs_nonneg C]
    rw [show -p t*x.2-q t*x.1-(-p t*u.2-q t*u.1) =
      -p t*(x.2-u.2)-q t*(x.1-u.1) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_neg]
    simp only [Real.norm_eq_abs] at H
    nlinarith [mul_le_mul_of_nonneg_left Y (abs_nonneg (p t)),
      mul_le_mul_of_nonneg_left X (abs_nonneg (q t)),
      mul_le_mul_of_nonneg_right (H.trans (le_abs_self C)) (dist_nonneg (x := x) (y := u)),
      dist_nonneg (x := x) (y := u)]
  let f := fun t => (y t,v t)
  have df (t) (ht : t ∈ uIcc a b) : HasDerivWithinAt f (V t (f t)) (uIcc a b) t :=
    ((h t (sub ht)).1.prodMk (h t (sub ht)).2).mono sub
  have cf : ContinuousOn f (uIcc a b) := fun t ht => (df t ht).continuousWithinAt
  have dz (t) (s : Set ℝ) : HasDerivWithinAt (fun _ => (0,0)) (V t (0,0)) s t := by
    simpa [V] using! hasDerivWithinAt_const t s ((0,0) : ℝ × ℝ)
  have e : f a = (0,0) := Prod.ext ya va
  suffices f b = (0,0) from congrArg Prod.fst this
  rcases le_total a b with l|l
  · rw [uIcc_of_le l] at lip df cf
    exact ODE_solution_unique_of_mem_Icc_right (fun t ht => lip t (Ico_subset_Icc_self ht))
      cf (fun t ht => (df t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _) continuousOn_const (fun t _ => dz t _)
        (fun _ _ => mem_univ _) e (right_mem_Icc.mpr l)
  rw [uIcc_of_ge l] at lip df cf
  exact ODE_solution_unique_of_mem_Icc_left (fun t ht => lip t (Ioc_subset_Icc_self ht))
    cf (fun t ht => (df t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ht)) (fun _ _ => mem_univ _) continuousOn_const (fun t _ => dz t _)
      (fun _ _ => mem_univ _) e (left_mem_Icc.mpr l)

def W (y v z w : F) (t : ℝ) := y t*w t-v t*z t

-- If neither solution vanishes inside, orient the product positively.
-- The integrating factor is 1 in the comparison case.
private lemma squeeze (cp : ContinuousOn p J) (h : Sol J p q y v) (k : Sol J p Q z w)
    (le : ∀ t ∈ J, q t ≤ Q t) (sub : Icc a b ⊆ J) (adj : Adj y a b)
    (nz : ∀ t ∈ Ioo a b, z t ≠ 0) :
    (∀ t ∈ Icc a b, W y v z w t = 0) ∧ EqOn q Q (Ioo a b) := by
  obtain ⟨ab,ya,yb,ny⟩ := adj
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr ab
  let c := y m*z m
  have cn : c ≠ 0 := mul_ne_zero (ny m hm) (nz m hm)
  let Y := fun t => c*(y t*z t)
  have dy (t) (ht : t ∈ Icc a b) : HasDerivWithinAt Y (c*(v t*z t+y t*w t)) (Icc a b) t :=
    ((((h t (sub ht)).1.mul (k t (sub ht)).1).const_mul c).mono sub)
  have pos (t) (ht : t ∈ Ioo a b) : 0 < Y t := by
    by_contra! e
    have cy : ContinuousOn Y (Ioo a b) := fun s hs =>
      ((dy s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self).continuousWithinAt
    obtain ⟨s,hs,g⟩ := isPreconnected_Ioo.intermediate_value ht hm cy
      (show (0:ℝ) ∈ Icc (Y t) (Y m) from ⟨e,mul_self_nonneg c⟩)
    exact mul_ne_zero cn (mul_ne_zero (ny s hs) (nz s hs)) g
  have left : 0 ≤ c*(v a*z a+y a*w a) := by
    have : (𝓝[Ioo a b] a).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT ab]; infer_instance
    apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (left_notMem_Ioo)).mp
      ((dy a ha).mono Ioo_subset_Icc_self))
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, show Y a = 0 by simp [Y,ya], sub_zero]
    exact div_nonneg (pos t ht).le (sub_nonneg.mpr ht.1.le)
  have right : c*(v b*z b+y b*w b) ≤ 0 := by
    have : (𝓝[Ioo a b] b).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT ab]; infer_instance
    apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (right_notMem_Ioo)).mp
      ((dy b hb).mono Ioo_subset_Icc_self))
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, show Y b = 0 by simp [Y,yb], sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (pos t ht).le (sub_nonpos.mpr ht.2.le)
  let P := fun t => p (max a (min b t))
  have C : Continuous P := cp.comp_continuous (by fun_prop)
    (fun t => sub ⟨le_max_left ..,max_le ab.le (min_le_left ..)⟩)
  let A := fun t => ∫ s in a..t, P s
  have dA (t) : HasDerivAt A (P t) t := intervalIntegral.integral_hasDerivAt_right
    (C.intervalIntegrable a t) (C.stronglyMeasurableAtFilter _ _) C.continuousAt
  let R := fun t => Real.exp (A t) * (c * W y v z w t)
  have dR (t) (ht : t ∈ Icc a b) : HasDerivWithinAt R
      (Real.exp (A t) * ((q t-Q t)*Y t)) (Icc a b) t := by
    obtain ⟨h₁,h₂⟩ := h t (sub ht)
    obtain ⟨k₁,k₂⟩ := k t (sub ht)
    have dw := (h₁.mul k₂).sub (h₂.mul k₁)
    convert ((dA t).exp.hasDerivWithinAt.mul (dw.const_mul c)).mono sub using 1
    · rfl
    simp only [Pi.sub_apply,Pi.mul_apply,P,min_eq_right ht.2,max_eq_right ht.1,Y]
    ring
  have D (t) (ht : t ∈ Ioo a b) := (dR t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have anti : AntitoneOn R (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (fun t ht => (dR t ht).continuousWithinAt)
    · rw [interior_Icc]
      exact fun t ht => (D t ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(D t ht).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le t (sub (Ioo_subset_Icc_self ht)))) (pos t ht).le)
  have ra : R a ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    simp [W,ya] at left ⊢
    linarith
  have rb : 0 ≤ R b := by
    apply mul_nonneg (Real.exp_pos _).le
    simp [W,yb] at right ⊢
    linarith
  have zero (t) (ht : t ∈ Icc a b) : R t = 0 :=
    le_antisymm ((anti ha ht ht.1).trans ra) (rb.trans (anti ht hb ht.2))
  constructor
  · intro t ht
    have e : Real.exp (A t) * (c * W y v z w t) = 0 := zero t ht
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (Real.exp_pos _).ne')).resolve_left cn
  intro t ht
  have g : HasDerivAt R 0 t := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) zero)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((D t ht).unique g)).resolve_left
    (Real.exp_pos _).ne')).resolve_right (pos t ht).ne')

def Indep (J : Set ℝ) (y z : F) := ∀ r s : ℝ,
  (∀ t ∈ J, r*y t+s*z t = 0) → r = 0 ∧ s = 0

private lemma simple (j : OrdConnected J) (cp : ContinuousOn p J) (cq : ContinuousOn q J)
    (h : Sol J p q y v) (i : Indep J y z) (ha : a ∈ J) (ya : y a = 0) : v a ≠ 0 := by
  intro va
  have g := unique j cp cq h ha ya va
  exact one_ne_zero (i 1 0 (fun t ht => by simp [g t ht])).1

private lemma wronskian (j : OrdConnected J) (cp : ContinuousOn p J) (cq : ContinuousOn q J)
    (h : Sol J p q y v) (k : Sol J p q z w) (i : Indep J y z)
    (ha : a ∈ J) : W y v z w a ≠ 0 := by
  intro g
  unfold W at g
  have dep (r s : ℝ) (val : r*y a+s*z a = 0) (slope : r*v a+s*w a = 0) : s = 0 := by
    have comb : Sol J p q (fun t => r*y t+s*z t) (fun t => r*v t+s*w t) := by
      intro t ht
      refine ⟨((h t ht).1.const_mul _).add ((k t ht).1.const_mul _), ?_⟩
      convert ((h t ht).2.const_mul r).add ((k t ht).2.const_mul s) using 1
      ring
    exact (i r s (unique j cp cq comb ha val slope)).2
  have ya := dep (z a) (-y a) (by ring) (by linarith)
  have va := dep (w a) (-v a) (by linarith) (by ring)
  exact simple j cp cq h i ha (neg_eq_zero.mp ya) (neg_eq_zero.mp va)

private lemma between (j : OrdConnected J) (cp : ContinuousOn p J) (cq : ContinuousOn q J)
    (h : Sol J p q y v) (k : Sol J p q z w) (i : Indep J y z)
    (sub : Icc a b ⊆ J) (adj : Adj y a b) : ∃ t ∈ Ioo a b, z t = 0 := by
  have ha := left_mem_Icc.mpr adj.1.le
  have ne := wronskian j cp cq h k i (sub ha)
  by_contra! no
  exact ne ((squeeze cp h k (fun _ _ => le_rfl) sub adj no).1 a ha)

private lemma adjacent {s t : ℝ} (st : s < t) (sub : Icc s t ⊆ J)
    (h : Sol J p q z w) (zs : z s = 0) (zt : z t = 0)
    (simpleZ : ∀ x ∈ J, z x = 0 → w x ≠ 0) :
    ∃ u v, s ≤ u ∧ v ≤ t ∧ Adj z u v := by
  have ex : ∃ m ∈ Ioo s t, z m ≠ 0 := by
    by_contra! no
    obtain ⟨m,hm⟩ := nonempty_Ioo.mpr st
    have hj := sub (Ioo_subset_Icc_self hm)
    have dz := (h m hj).1.hasDerivAt (mem_of_superset (Icc_mem_nhds hm.1 hm.2) sub)
    exact simpleZ m hj (no m hm) (dz.unique ((hasDerivAt_const m (0:ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hm.1 hm.2) no)))
  obtain ⟨m,hm,ne⟩ := ex
  have compact (x y : ℝ) (l : Icc x y ⊆ Icc s t) :
      IsCompact (Icc x y ∩ {r | z r = 0}) := by
    have cz : ContinuousOn z (Icc x y) := fun r hr =>
      ((h r (sub (l hr))).1.mono (l.trans sub)).continuousWithinAt
    simpa [Set.preimage,Set.Iic_def] using
      cz.abs.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨u,⟨⟨su,um⟩,zu⟩,gu⟩ := (compact s m (Icc_subset_Icc le_rfl hm.2.le)).exists_isGreatest
    ⟨s,left_mem_Icc.mpr hm.1.le,zs⟩
  obtain ⟨v,⟨⟨mv,vt⟩,zv⟩,gv⟩ := (compact m t (Icc_subset_Icc hm.1.le le_rfl)).exists_isLeast
    ⟨t,right_mem_Icc.mpr hm.2.le,zt⟩
  have um' := um.lt_of_ne (by rintro rfl; exact ne zu)
  refine ⟨u,v,su,vt,um'.trans_le mv,zu,zv,?_⟩
  intro r hr zr
  rcases le_total r m with l|l
  · exact hr.1.not_ge (gu ⟨⟨su.trans hr.1.le,l⟩,zr⟩)
  exact hr.2.not_ge (gv ⟨⟨l,hr.2.le.trans vt⟩,zr⟩)

/-- ana.ode.sturm.proof (a). Separation of independent solutions. -/
theorem separation (j : OrdConnected J) (cp : ContinuousOn p J) (cq : ContinuousOn q J)
    (h : Sol J p q y v) (k : Sol J p q z w) (i : Indep J y z)
    (ha : a ∈ J) (hb : b ∈ J) (adj : Adj y a b) :
    ∃! t, t ∈ Ioo a b ∧ z t = 0 := by
  have sub := j.out ha hb
  obtain ⟨x,hx,zx⟩ := between j cp cq h k i sub adj
  have rev : Indep J z y := fun r s H => (i s r (fun t ht => by rw [add_comm]; exact H t ht)).symm
  have impossible (s t) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
      (zs : z s = 0) (zt : z t = 0) (st : s < t) : False := by
    obtain ⟨u,r,su,rt,e⟩ := adjacent st ((Icc_subset_Icc hs.1.le ht.2.le).trans sub)
      k zs zt (fun _ => simple j cp cq k rev)
    obtain ⟨m,hm,ym⟩ := between j cp cq k h rev
      ((Icc_subset_Icc (hs.1.le.trans su) (rt.trans ht.2.le)).trans sub) e
    exact adj.2.2.2 m ⟨(hs.1.trans_le su).trans hm.1,hm.2.trans_le rt |>.trans ht.2⟩ ym
  refine ⟨x,⟨hx,zx⟩,?_⟩
  rintro t ⟨ht,zt⟩
  exact le_antisymm (le_of_not_gt (impossible x t hx ht zx zt))
    (le_of_not_gt (impossible t x ht hx zt zx))

/-- ana.ode.sturm.proof (b). Comparison with the proportionality exception. -/
theorem comparison (j : OrdConnected J) (cq : ContinuousOn q J) (cQ : ContinuousOn Q J)
    (h : Sol J 0 q y v) (k : Sol J 0 Q z w) (le : ∀ t ∈ J, q t ≤ Q t)
    (ha : a ∈ J) (hb : b ∈ J) (adj : Adj y a b) :
    (∃ t ∈ Ioo a b, z t = 0) ∨ (EqOn Q q (Icc a b) ∧ ∃ c : ℝ, EqOn z (fun t => c*y t) (Icc a b)) := by
  by_cases e : ∃ t ∈ Ioo a b, z t = 0
  · exact Or.inl e
  push Not at e
  have sub := j.out ha hb
  obtain ⟨zero,eq⟩ := squeeze continuousOn_const h k le sub adj e
  have cl : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo adj.1.ne]
  refine Or.inr ⟨eq.symm.of_subset_closure (cQ.mono sub) (cq.mono sub) Ioo_subset_Icc_self cl,?_⟩
  have D (t) (ht : t ∈ Ioo a b) : HasDerivAt (fun s => z s/y s) 0 t := by
    have mem := mem_of_superset (Icc_mem_nhds ht.1 ht.2) sub
    have hj := sub (Ioo_subset_Icc_self ht)
    convert ((k t hj).1.hasDerivAt mem).div ((h t hj).1.hasDerivAt mem) (adj.2.2.2 t ht) using 1
    have g := zero t (Ioo_subset_Icc_self ht)
    unfold W at g
    rw [show w t*y t-z t*v t = 0 by linarith,zero_div]
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr adj.1
  refine ⟨z m/y m, Set.EqOn.of_subset_closure (s := Ioo a b) ?_
    (fun t ht => ((k t (sub ht)).1.mono sub).continuousWithinAt)
    (continuousOn_const.mul (fun t ht => ((h t (sub ht)).1.mono sub).continuousWithinAt))
    Ioo_subset_Icc_self cl⟩
  intro t ht
  exact (div_eq_iff (adj.2.2.2 t ht)).mp
    (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (D s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (D s hs).deriv) ht hm)

/-- ana.ode.sturm.proof. Both assertions on an arbitrary real interval. -/
theorem sturm (j : OrdConnected J) (cq : ContinuousOn q J)
    (ha : a ∈ J) (hb : b ∈ J) (adj : Adj y a b) :
    (∀ p, ContinuousOn p J → Sol J p q y v → Sol J p q z w → Indep J y z → ∃! t, t ∈ Ioo a b ∧ z t = 0) ∧
    (∀ Q, ContinuousOn Q J → Sol J 0 q y v → Sol J 0 Q z w → (∀ t ∈ J, q t ≤ Q t) →
      (∃ t ∈ Ioo a b, z t = 0) ∨ (EqOn Q q (Icc a b) ∧ ∃ c : ℝ, EqOn z (fun t => c*y t) (Icc a b))) :=
  ⟨fun _ cp h k i => separation j cp cq h k i ha hb adj,
   fun _ cQ h k le => comparison j cq cQ h k le ha hb adj⟩
end
end Arche.Lessons.LinearOde.Sturm
