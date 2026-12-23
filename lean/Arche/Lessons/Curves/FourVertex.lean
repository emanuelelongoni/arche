import Mathlib
import Arche.Lessons.Curves.Convex

open Set Real MeasureTheory intervalIntegral
namespace Arche.Lessons.Curves.FourVertex

/-- geo.curves.four-vertex.proof, step 1. In tangent-angle coordinates
the projected left normal has derivative minus curvature times projected speed. -/
theorem moment (x y θ κ k : ℝ → ℝ) (L a b c : ℝ)
    (dx : ∀ t, HasDerivAt x (cos (θ t)) t)
    (dy : ∀ t, HasDerivAt y (sin (θ t)) t)
    (dθ : ∀ t, HasDerivAt θ (κ t) t)
    (dk : ∀ t, HasDerivAt κ (k t) t) (ck : Continuous k)
    (px : x 0 = x L) (py : y 0 = y L) (pk : κ 0 = κ L)
    (tx : cos (θ 0) = cos (θ L)) (ty : sin (θ 0) = sin (θ L)) :
    (∫ t in (0:ℝ)..L, k t * (a * x t + b * y t + c)) = 0 := by
  let f := fun t => a * x t + b * y t + c
  let v := fun t => a * cos (θ t) + b * sin (θ t)
  let n := fun t => -a * sin (θ t) + b * cos (θ t)
  have df (t) : HasDerivAt f (v t) t :=
    (((dx t).const_mul a).add ((dy t).const_mul b)).add_const c
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have cθ : Continuous θ := continuous_iff_continuousAt.mpr fun t => (dθ t).continuousAt
  have cv : Continuous v := by unfold v; fun_prop
  have cκ : Continuous κ := continuous_iff_continuousAt.mpr fun t => (dk t).continuousAt
  have parts := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    cκ.continuousOn cf.continuousOn (fun t _ => dk t) (fun t _ => df t)
    (ck.intervalIntegrable (μ := volume) 0 L) (cv.intervalIntegrable 0 L)
  have pf : f 0 = f L := by simp only [f, px, py]
  rw [pk, pf, sub_self] at parts
  have dn (t) : HasDerivAt n (-(κ t * v t)) t := by
    convert (((dθ t).sin.const_mul (-a)).add ((dθ t).cos.const_mul b)) using 1
    unfold v
    ring
  have normal := integral_eq_sub_of_hasDerivAt
    (fun t _ => dn t) ((cκ.mul cv).neg.intervalIntegrable (μ := volume) 0 L)
  have pn : n 0 = n L := by simp only [n, tx, ty]
  rw [pn, sub_self, intervalIntegral.integral_neg] at normal
  change (∫ t in (0:ℝ)..L, k t * f t) = 0
  linarith

/-- geo.curves.four-vertex.proof, last construction of step 3.
A dip on an arc from a minimum to a maximum yields two interior vertices. -/
theorem dip {κ k : ℝ → ℝ} {q p s t : ℝ}
    (d : ∀ x, HasDerivAt κ (k x) x)
    (low : IsMinOn κ (Icc q p) q) (high : IsMaxOn κ (Icc q p) p)
    (hs : q ≤ s) (hst : s < t) (ht : t ≤ p) (drop : κ t < κ s) :
    ∃ u v, q < u ∧ u < v ∧ v < p ∧ k u = 0 ∧ k v = 0 := by
  have cont : Continuous κ := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  obtain ⟨u,hu,top⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc q t).Nonempty from ⟨s,hs,hst.le⟩) cont.continuousOn
  have up : κ t < κ u := drop.trans_le (top ⟨hs,hst.le⟩)
  have qu := hu.1.lt_of_ne (by
    intro e
    have le : κ q ≤ κ t := low ⟨hs.trans hst.le,ht⟩
    rw [e] at le
    exact up.not_ge le)
  have ut := hu.2.lt_of_ne (by intro e; rw [e] at up; exact lt_irrefl _ up)
  have zu := (top.isLocalMax (Icc_mem_nhds qu ut)).hasDerivAt_eq_zero (d u)
  obtain ⟨v,hv,bot⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc u p).Nonempty from ⟨t,ut.le,ht⟩) cont.continuousOn
  have down : κ v < κ u := lt_of_le_of_lt (bot ⟨ut.le,ht⟩) up
  have uv := hv.1.lt_of_ne (by intro e; rw [e] at down; exact lt_irrefl _ down)
  have vp := hv.2.lt_of_ne (by
    intro e
    have le : κ u ≤ κ p := high ⟨qu.le,ut.le.trans ht⟩
    rw [← e] at le
    exact down.not_ge le)
  exact ⟨u,v,qu,uv,vp,zu,(bot.isLocalMin (Icc_mem_nhds uv vp)).hasDerivAt_eq_zero (d v)⟩


open Arche.Lessons.Curves.Convex Filter Topology
variable {L p : ℝ} {γ : ℝ → ℂ} {θ κ k : ℝ → ℝ}

-- A direction and its opposite occur at most once each.
lemma noThree (hl : 0 < L) (m : StrictMonoOn θ (Icc 0 L))
    (span : θ L - θ 0 = 2*π) (α : ℝ)
    {a b c : ℝ} (ha : 0 ≤ a) (ab : a < b) (bc : b < c) (hc : c < L)
    (u : sin (θ a - α) = 0) (v : sin (θ b - α) = 0) (w : sin (θ c - α) = 0) : False := by
  obtain ⟨i,ei⟩ := sin_eq_zero_iff.mp u
  obtain ⟨j,ej⟩ := sin_eq_zero_iff.mp v
  obtain ⟨n,en⟩ := sin_eq_zero_iff.mp w
  have x : a ∈ Icc 0 L := ⟨ha,(ab.trans (bc.trans hc)).le⟩
  have y : b ∈ Icc 0 L := ⟨ha.trans ab.le,(bc.trans hc).le⟩
  have z : c ∈ Icc 0 L := ⟨y.1.trans bc.le,hc.le⟩
  have ij : (i:ℝ) < j := lt_of_mul_lt_mul_right
    (by linarith [m x y ab] : (i:ℝ)*π < j*π) pi_pos.le
  have jn : (j:ℝ) < n := lt_of_mul_lt_mul_right
    (by linarith [m y z bc] : (j:ℝ)*π < n*π) pi_pos.le
  have ni : (n:ℝ) < i+2 := lt_of_mul_lt_mul_right
    (by linarith [m.monotoneOn (left_mem_Icc.mpr hl.le) x ha, m z (right_mem_Icc.mpr hl.le) hc] : (n:ℝ)*π < (i+2:ℝ)*π) pi_pos.le
  have : i < j := by exact_mod_cast ij
  have : j < n := by exact_mod_cast jn
  have : n < i + 2 := by exact_mod_cast ni
  omega

lemma opposite {f : ℝ → ℝ} (hp : p ∈ Ioo 0 L) (cf : Continuous f) (fp : f p = 0)
    (nz : ∀ t ∈ Ioo 0 L, t ≠ p → f t ≠ 0)
    (cross : (∃ t ∈ Ioo 0 L, f t < 0) ∧ (∃ t ∈ Ioo 0 L, 0 < f t)) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ (∀ t ∈ Ioo 0 p, 0 < r * f t) ∧
      (∀ t ∈ Ioo p L, r * f t < 0) := by
  have constant {a b : ℝ} (sub : Ioo a b ⊆ Ioo 0 L) (out : p ∉ Ioo a b)
      {x} (hx : x ∈ Ioo a b) {g : ℝ → ℝ} (cg : Continuous g) (pos : 0 < g x)
      (zero : ∀ t, g t = 0 → f t = 0) (y) (hy : y ∈ Ioo a b) : 0 < g y := by
    by_contra! h
    obtain ⟨z,hz,e⟩ := isPreconnected_Ioo.intermediate_value hy hx cg.continuousOn
      (show 0 ∈ Icc (g y) (g x) from ⟨h,pos.le⟩)
    exact nz z (sub hz) (by rintro rfl; contradiction) (zero z e)
  obtain ⟨⟨a,ha,na⟩,b,hb,pb⟩ := cross
  have l := Ioo_subset_Ioo (le_refl (0:ℝ)) hp.2.le
  have r := Ioo_subset_Ioo hp.1.le (le_refl L)
  have ln : p ∉ Ioo 0 p := by simp
  have rn : p ∉ Ioo p L := by simp
  by_cases e : a < p
  · have g := constant l ln ⟨ha.1,e⟩ cf.neg (neg_pos.mpr na) (fun _ => neg_eq_zero.mp)
    have h : p < b := by
      by_contra! h
      rcases h.eq_or_lt with h|h
      · subst b; linarith
      · have := g b ⟨hb.1,h⟩; simp at this; linarith
    refine ⟨-1,.inr rfl,?_,?_⟩
    · simpa using g
    · simpa using constant r rn ⟨h,hb.2⟩ cf pb (fun _ e => e)
  · have h : p < a := lt_of_le_of_ne (le_of_not_gt e) (by intro eq; subst a; linarith)
    have g := constant r rn ⟨h,ha.2⟩ cf.neg (neg_pos.mpr na) (fun _ => neg_eq_zero.mp)
    have k : b < p := by
      by_contra! k
      rcases k.eq_or_lt with k|k
      · subst b; linarith
      · have := g b ⟨k,hb.2⟩; simp at this; linarith
    refine ⟨1,.inl rfl,?_,?_⟩
    · simpa using constant l ln ⟨hb.1,k⟩ cf pb (fun _ e => e)
    · simpa using g

-- The chord coordinates are the projection along the line and signed
-- height above it. At a middle intersection both other points would
-- have to be on the same side of the supporting tangent.
lemma chordSigns (hp : p ∈ Ioo 0 L) (α : ℝ)
    (d : ∀ t, HasDerivAt γ (tangent θ t) t)
    (closed : γ 0 = γ L) (inj : InjOn γ (Ico 0 L))
    (sup : Supports γ θ L) (m : StrictMonoOn θ (Icc 0 L))
    (span : θ L - θ 0 = 2*π)
    (fp : height γ (fun _ => α) 0 p = 0) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧
      (∀ t ∈ Ioo 0 p, 0 < r * height γ (fun _ => α) 0 t) ∧
      (∀ t ∈ Ioo p L, r * height γ (fun _ => α) 0 t < 0) := by
  let f := height γ (fun _ => α) 0
  let X := fun t => cos α * ((γ t).re - (γ 0).re) + sin α * ((γ t).im - (γ 0).im)
  have hl := hp.1.trans hp.2
  have f0 : f 0 = 0 := by simp [f,height]
  have fl : f L = 0 := by simp [f,height,← closed]
  have df (t) : HasDerivAt f (sin (θ t - α)) t := by
    have im : HasDerivAt (fun x => (γ x).im) (sin (θ t)) t := by
      rw [← Complex.exp_ofReal_mul_I_im]; exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (d t)
    have re : HasDerivAt (fun x => (γ x).re) (cos (θ t)) t := by
      rw [← Complex.exp_ofReal_mul_I_re]; exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (d t)
    rw [sin_sub,mul_comm (sin (θ t)),mul_comm (cos (θ t))]
    exact ((im.sub_const _).const_mul _).sub ((re.sub_const _).const_mul _)
  have cf := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  obtain ⟨a,ha,za⟩ := exists_hasDerivAt_eq_zero hp.1 cf.continuousOn (f0.trans fp.symm)
    (fun x _ => df x)
  obtain ⟨b,hb,zb⟩ := exists_hasDerivAt_eq_zero hp.2 cf.continuousOn (fp.trans fl.symm)
    (fun x _ => df x)
  have transverse (x) (hx : x ∈ Ico 0 L) (fx : f x = 0) : sin (θ x - α) ≠ 0 := by
    intro zx
    rcases hx.1.eq_or_lt with e|h
    · exact noThree hl m span α hx.1 (e ▸ ha.1) (ha.2.trans hb.1) hb.2 zx za zb
    obtain ⟨u,hu,zu⟩ := exists_hasDerivAt_eq_zero h cf.continuousOn (f0.trans fx.symm)
      (fun t _ => df t)
    obtain ⟨v,hv,zv⟩ := exists_hasDerivAt_eq_zero hx.2 cf.continuousOn (fx.trans fl.symm)
      (fun t _ => df t)
    exact noThree hl m span α hu.1.le hu.2 hv.1 hv.2 zu zx zv
  have distinct {x y} (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L)
      (fx : f x = 0) (fy : f y = 0) (ne : x ≠ y) : X x ≠ X y := by
    intro eq
    apply ne
    apply inj hx hy
    unfold X at eq
    unfold f height at fx fy
    apply Complex.ext
    · linear_combination cos α * eq - sin α * fx + sin α * fy -
        ((γ x).re - (γ y).re) * (cos_sq_add_sin_sq α)
    · linear_combination sin α * eq + cos α * fx - cos α * fy -
        ((γ x).im - (γ y).im) * (cos_sq_add_sin_sq α)
  have middle {x y z} (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L) (hz : z ∈ Ico 0 L)
      (fx : f x = 0) (fy : f y = 0) (fz : f z = 0) (xy : X x < X y) (yz : X y < X z) :
      False := by
    have calcH (t) (ft : f t = 0) :
        height γ θ y t = -sin (θ y - α) * (X t - X y) := by
      unfold f height at ft fy
      unfold height X
      rw [sin_sub]
      linear_combination (cos (θ y)*cos α + sin (θ y)*sin α) * (ft - fy) -
        (cos (θ y)*((γ t).im - (γ y).im) - sin (θ y)*((γ t).re - (γ y).re)) *
          (cos_sq_add_sin_sq α)
    have u := calcH x fx
    have v := calcH z fz
    have opp : height γ θ y x * height γ θ y z < 0 := by
      rw [u,v,mul_mul_mul_comm]
      exact mul_neg_of_pos_of_neg (mul_self_pos.mpr (neg_ne_zero.mpr (transverse y hy fy)))
        (mul_neg_of_neg_of_pos (sub_neg.mpr xy) (sub_pos.mpr yz))
    have l := Ico_subset_Icc_self hx
    have r := Ico_subset_Icc_self hz
    rcases sup y (Ico_subset_Icc_self hy) with h|h
    · exact opp.not_ge (mul_nonneg (h x l) (h z r))
    · exact opp.not_ge (mul_nonneg_of_nonpos_of_nonpos (h x l) (h z r))
  have o : (0:ℝ) ∈ Ico 0 L := ⟨le_rfl,hl⟩
  have q : p ∈ Ico 0 L := ⟨hp.1.le,hp.2⟩
  apply opposite hp cf fp
  · intro t ht ne ft
    have j : t ∈ Ico 0 L := ⟨ht.1.le,ht.2⟩
    have u := distinct o q f0 fp hp.1.ne
    have v := distinct j o ft f0 ht.1.ne'
    have w := distinct j q ft fp ne
    have mid := middle o j q f0 ft fp
    have mid' := middle q j o fp ft f0
    have a₁ := middle o q j f0 fp ft
    have a₂ := middle j q o ft fp f0
    have a₃ := middle q o j fp f0 ft
    have a₄ := middle j o q ft f0 fp
    rcases u.lt_or_gt with h|h <;> rcases v.lt_or_gt with i|i <;> rcases w.lt_or_gt with k|k <;> first | exact mid i k | exact mid' k i | exact a₁ h k | exact a₂ k h | exact a₃ h i | exact a₄ i h
  · have near : ∀ᶠ t in 𝓝 p, t ∈ Ioo 0 L := Ioo_mem_nhds hp.1 hp.2
    have nz := transverse p q fp
    constructor
    · by_contra! h
      exact nz ((show IsLocalMin f p from near.mono fun t ht => fp.le.trans (h t ht)).hasDerivAt_eq_zero (df p))
    · by_contra! h
      exact nz ((show IsLocalMax f p from near.mono fun t ht => (h t ht).trans fp.ge).hasDerivAt_eq_zero (df p))

lemma extra (hp : p ∈ Ioo 0 L) (dk : ∀ t, HasDerivAt κ (k t) t) (ck : Continuous k)
    (lo : ∀ t, κ 0 ≤ κ t) (hi : ∀ t, κ t ≤ κ p) (cl : κ 0 = κ L)
    (gap : κ 0 < κ p) {f : ℝ → ℝ} (cf : Continuous f)
    (fp : f p = 0) (fl : f L = 0)
    (integral : (∫ t in (0:ℝ)..L, k t * f t) = 0)
    (signs : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ (∀ t ∈ Ioo 0 p, 0 < r * f t) ∧
      (∀ t ∈ Ioo p L, r * f t < 0)) :
    ∃ a b c, 0 < a ∧ a < b ∧ b < c ∧ c < L ∧ k a = 0 ∧ k b = 0 ∧ k c = 0 := by
  have zp := (show IsLocalMax κ p from Eventually.of_forall hi).hasDerivAt_eq_zero (dk p)
  by_cases up : MonotoneOn κ (Icc 0 p)
  case neg =>
    unfold MonotoneOn at up
    push Not at up
    obtain ⟨s,hs,t,ht,h,e⟩ := up
    obtain ⟨u,v,hu,hv,w,zu,zv⟩ := dip dk (fun x _ => lo x) (fun x _ => hi x)
      hs.1 (h.lt_of_ne (by rintro rfl; exact lt_irrefl _ e)) ht.2 e
    exact ⟨u,v,p,hu,hv,w,hp.2,zu,zv,zp⟩
  by_cases down : AntitoneOn κ (Icc p L)
  case neg =>
    unfold AntitoneOn at down
    push Not at down
    obtain ⟨s,hs,t,ht,h,e⟩ := down
    obtain ⟨u,v,hu,hv,w,zu,zv⟩ := dip (κ := fun t => -κ t) (k := fun t => -k t)
      (fun t => (dk t).neg) (q := p) (p := L)
      (by intro x _; exact neg_le_neg (hi x)) (by intro x _; exact neg_le_neg (cl.ge.trans (lo x)))
      hs.1 (h.lt_of_ne (by rintro rfl; exact lt_irrefl _ e)) ht.2 (neg_lt_neg e)
    exact ⟨p,u,v,hp.1,hu,hv,w,zp,neg_eq_zero.mp zu,neg_eq_zero.mp zv⟩
  obtain ⟨r,_,left,right⟩ := signs
  have acc {a b t : ℝ} (ht : t ∈ Ioo a b) : AccPt t (𝓟 (Icc a b)) :=
    accPt_iff_frequently_nhdsNE.mpr
      (Eventually.frequently (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)))
  let g := fun t => r * (k t * f t)
  have nn (t) (ht : t ∈ Ioc 0 L) : 0 ≤ g t := by
    unfold g
    rw [mul_left_comm]
    rcases lt_trichotomy t p with h|h|h
    · exact mul_nonneg ((dk t).hasDerivWithinAt.nonneg_of_monotoneOn (acc ⟨ht.1,h⟩) up)
        (left t ⟨ht.1,h⟩).le
    · simp [h,fp]
    rcases ht.2.eq_or_lt with e|e
    · simp [e,fl]
    exact mul_nonneg_of_nonpos_of_nonpos
      ((dk t).hasDerivWithinAt.nonpos_of_antitoneOn (acc ⟨h,e⟩) down) (right t ⟨h,e⟩).le
  have zero (t) (ht : t ∈ Ioo 0 p) : k t = 0 := by
    have mem : t ∈ Ioc 0 L := ⟨ht.1,(ht.2.trans hp.2).le⟩
    have eq : g t = 0 := by
      by_contra h
      have pos := intervalIntegral.integral_pos (hp.1.trans hp.2)
        (show Continuous g by unfold g; fun_prop).continuousOn nn
        ⟨t,Ioc_subset_Icc_self mem,(nn t mem).lt_of_ne (Ne.symm h)⟩
      unfold g at pos
      rw [intervalIntegral.integral_const_mul,integral,mul_zero] at pos
      exact lt_irrefl _ pos
    unfold g at eq
    rw [mul_left_comm] at eq
    exact (mul_eq_zero.mp eq).resolve_right (left t ht).ne'
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope κ k hp.1
    (fun x _ => (dk x).continuousAt.continuousWithinAt) (fun x _ => dk x)
  exact ((div_pos (sub_pos.mpr gap) (sub_pos.mpr hp.1)).ne (e.symm.trans (zero x hx)).symm).elim

lemma rep (hl : 0 < L) (t : ℝ) : ∃ x ∈ Ico 0 L, (x : AddCircle L) = (t : AddCircle L) := by
  let _ : Fact (0 < L) := ⟨hl⟩
  have h := AddCircle.coe_image_Ico_eq L 0
  rw [zero_add] at h
  exact (show (t : AddCircle L) ∈ _ from h.ge (mem_univ _))

lemma based (hl : 0 < L) (d : ∀ t, HasDerivAt γ (tangent θ t) t)
    (dt : ∀ t, HasDerivAt θ (κ t) t) (dk : ∀ t, HasDerivAt κ (k t) t)
    (ck : Continuous k) (pos : ∀ t, 0 < κ t)
    (closed : γ 0 = γ L) (loop : tangent θ 0 = tangent θ L)
    (pk : Function.Periodic κ L) (inj : InjOn γ (Ico 0 L))
    (lo : ∀ t, κ 0 ≤ κ t) :
    ∃ a b c, 0 < a ∧ a < b ∧ b < c ∧ c < L ∧ k a = 0 ∧ k b = 0 ∧ k c = 0 := by
  have cκ := continuous_iff_continuousAt.mpr fun t => (dk t).continuousAt
  have ct := continuous_iff_continuousAt.mpr fun t => (dt t).continuousAt
  have cl : κ 0 = κ L := by simpa using (pk 0).symm
  obtain ⟨p,hp,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl.le) cκ.continuousOn
  have hi (t) : κ t ≤ κ p := by
    obtain ⟨x,hx,e⟩ := rep hl t
    rw [← pk.lift_coe t,← e,pk.lift_coe]
    exact mx (Ico_subset_Icc_self hx)
  rcases (lo p).eq_or_lt with same|gap
  · have zero (t) : k t = 0 :=
      (show IsLocalMin κ t from Eventually.of_forall fun x =>
        (hi t).trans (same.ge.trans (lo x))).hasDerivAt_eq_zero (dk t)
    exact ⟨L/4,L/2,3*L/4,by linarith,by linarith,by linarith,by linarith,zero _,zero _,zero _⟩
  have h : p ∈ Ioo 0 L := ⟨hp.1.lt_of_ne (by rintro rfl; exact lt_irrefl _ gap),
    hp.2.lt_of_ne (by rintro rfl; exact gap.ne cl)⟩
  let α := (γ p - γ 0).arg
  let f := height γ (fun _ => α) 0
  have fp : f p = 0 := by
    have ne := sub_ne_zero.mpr (show γ p ≠ γ 0 from fun e =>
      h.1.ne' (inj ⟨h.1.le,h.2⟩ ⟨le_rfl,hl⟩ e))
    unfold f height α
    rw [Complex.cos_arg ne, Complex.sin_arg,Complex.sub_re,Complex.sub_im]
    ring
  have cg := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have cf : Continuous f := by unfold f height; fun_prop
  have integral : (∫ t in (0:ℝ)..L, k t * f t) = 0 := by
    have dx (t) : HasDerivAt (fun x => (γ x).re) (cos (θ t)) t := by
      rw [← Complex.exp_ofReal_mul_I_re]; exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (d t)
    have dy (t) : HasDerivAt (fun x => (γ x).im) (sin (θ t)) t := by
      rw [← Complex.exp_ofReal_mul_I_im]; exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (d t)
    have tx := congrArg Complex.re loop
    have ty := congrArg Complex.im loop
    simp only [tangent, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at tx ty
    have eq : f = fun t => -sin α * (γ t).re + cos α * (γ t).im +
        (sin α * (γ 0).re - cos α * (γ 0).im) := by funext t; unfold f height; ring
    rw [eq]
    exact moment _ _ _ _ _ _ _ _ _ dx dy dt dk ck (congrArg Complex.re closed)
      (congrArg Complex.im closed) cl tx ty
  have sup := (convexCurve hl (fun t _ => d t) (fun t _ => dt t) cκ.continuousOn
    closed loop inj).mp (.inl fun t _ => (pos t).le)
  have m : StrictMonoOn θ (Icc 0 L) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    ct.continuousOn (fun t _ => (dt t).hasDerivWithinAt) (fun t _ => pos t)
  have span := (fullTurn hl (fun t _ => d t) ct.continuousOn closed loop inj).resolve_right
    (by linarith [m (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl,pi_pos])
  exact extra h dk ck lo hi cl gap cf fp (by simp [f,height,← closed]) integral
    (chordSigns h α d closed inj sup m span fp)

lemma periodicD {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g v : ℝ → V}
    (pg : Function.Periodic g L) (d : ∀ t, HasDerivAt g (v t) t) : Function.Periodic v L := by
  intro t
  have e : (fun x => g (x+L)) = g := funext pg
  have h := HasDerivAt.comp_add_const t L (d (t+L))
  rw [e] at h
  exact h.unique (d t)

/-- geo.curves.four-vertex.proof. For a periodic unit-speed oval in
tangent-angle coordinates, four distinct parameters of a single period
are critical points of its curvature. -/
theorem fourVertex (hl : 0 < L) (d : ∀ t, HasDerivAt γ (tangent θ t) t)
    (dt : ∀ t, HasDerivAt θ (κ t) t) (dk : ∀ t, HasDerivAt κ (k t) t)
    (ck : Continuous k) (pos : ∀ t, 0 < κ t)
    (pg : Function.Periodic γ L) (inj : InjOn γ (Ico 0 L)) :
    ∃ a b c e, a ∈ Ico 0 L ∧ b ∈ Ico 0 L ∧ c ∈ Ico 0 L ∧ e ∈ Ico 0 L ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
      k a = 0 ∧ k b = 0 ∧ k c = 0 ∧ k e = 0 := by
  have pt := periodicD pg d
  have pc : Function.Periodic (fun t => cos (θ t)) L := by
    intro t; simpa [tangent] using congrArg Complex.re (pt t)
  have ps : Function.Periodic (fun t => sin (θ t)) L := by
    intro t; simpa [tangent] using congrArg Complex.im (pt t)
  have pk : Function.Periodic κ L := by
    intro t
    have x := periodicD pc (v := fun t => -sin (θ t) * κ t) (fun t => (dt t).cos) t
    have y := periodicD ps (v := fun t => cos (θ t) * κ t) (fun t => (dt t).sin) t
    dsimp at x y
    rw [show sin (θ (t+L)) = sin (θ t) from ps t] at x
    rw [show cos (θ (t+L)) = cos (θ t) from pc t] at y
    linear_combination cos (θ t) * y - sin (θ t) * x -
      (κ (t+L) - κ t) * (cos_sq_add_sin_sq (θ t))
  have pd := periodicD pk dk
  obtain ⟨q,_,low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl.le)
    (show ContinuousOn κ _ from fun t _ => (dk t).continuousAt.continuousWithinAt)
  have distinct {x y : ℝ} (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L)
      (e : ((x+q : ℝ) : AddCircle L) = ((y+q : ℝ) : AddCircle L)) : x = y := by
    have h := AddCircle.injOn_coe_Ico L q
      (show x+q ∈ Ico q (q+L) from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      (show y+q ∈ Ico q (q+L) from ⟨by linarith [hy.1],by linarith [hy.2]⟩) e
    exact add_right_cancel h
  have simple : InjOn (fun t => γ (t+q)) (Ico 0 L) := by
    intro x hx y hy e
    obtain ⟨u,hu,eu⟩ := rep hl (x+q)
    obtain ⟨v,hv,ev⟩ := rep hl (y+q)
    change γ (x+q) = γ (y+q) at e
    rw [← pg.lift_coe _,← pg.lift_coe (y+q),← eu,← ev,pg.lift_coe,pg.lift_coe] at e
    rw [inj hu hv e] at eu
    exact distinct hx hy (eu.symm.trans ev)
  obtain ⟨x,y,z,hx,xy,yz,hz,zx,zy,zz⟩ := based (γ := fun t => γ (t+q))
    (θ := fun t => θ (t+q)) (κ := fun t => κ (t+q)) (k := fun t => k (t+q)) hl
    (fun t => HasDerivAt.comp_add_const t q (d _))
    (fun t => HasDerivAt.comp_add_const t q (dt _))
    (fun t => HasDerivAt.comp_add_const t q (dk _)) (by fun_prop) (fun _ => pos _)
    (by rw [zero_add,add_comm,pg q])
    (show tangent θ (0+q) = tangent θ (L+q) by rw [zero_add,add_comm,pt q])
    (fun t => by dsimp; rw [add_right_comm,pk _]) simple (by
      intro t
      obtain ⟨u,hu,eu⟩ := rep hl (t+q)
      rw [zero_add,← pk.lift_coe (t+q),← eu,pk.lift_coe]
      exact low (Ico_subset_Icc_self hu))
  have zq : k (0+q) = 0 := by
    rw [zero_add]
    apply IsLocalMin.hasDerivAt_eq_zero _ (dk q)
    apply Eventually.of_forall
    intro t
    obtain ⟨u,hu,eu⟩ := rep hl t
    change κ q ≤ κ t
    rw [← pk.lift_coe t,← eu,pk.lift_coe]
    exact low (Ico_subset_Icc_self hu)
  have choose (t : ℝ) (h : k (t+q) = 0) :
      ∃ u ∈ Ico 0 L, (u : AddCircle L) = ((t+q : ℝ) : AddCircle L) ∧ k u = 0 := by
    obtain ⟨u,hu,e⟩ := rep hl (t+q)
    exact ⟨u,hu,e,by rw [← pd.lift_coe u,e,pd.lift_coe,h]⟩
  obtain ⟨a,ha,ea,ka⟩ := choose 0 zq
  obtain ⟨b,hb,eb,kb⟩ := choose x zx
  obtain ⟨c,hc,ec,kc⟩ := choose y zy
  obtain ⟨e,he,ee,ke⟩ := choose z zz
  have no {u v i j : ℝ} (hi : i ∈ Ico 0 L) (hj : j ∈ Ico 0 L) (lt : i < j)
      (et : (u : AddCircle L) = ((i+q : ℝ) : AddCircle L))
      (es : (v : AddCircle L) = ((j+q : ℝ) : AddCircle L)) : u ≠ v := by
    rintro rfl
    exact lt.ne (distinct hi hj (et.symm.trans es))
  have o : (0:ℝ) ∈ Ico 0 L := ⟨le_rfl,hl⟩
  have i : x ∈ Ico 0 L := ⟨hx.le,xy.trans (yz.trans hz)⟩
  have j : y ∈ Ico 0 L := ⟨(hx.trans xy).le,yz.trans hz⟩
  have l : z ∈ Ico 0 L := ⟨(hx.trans (xy.trans yz)).le,hz⟩
  exact ⟨a,b,c,e,ha,hb,hc,he,no o i hx ea eb,no o j (hx.trans xy) ea ec,
    no o l (hx.trans (xy.trans yz)) ea ee,no i j xy eb ec,no i l (xy.trans yz) eb ee,
    no j l yz ec ee,ka,kb,kc,ke⟩


-- The additional ellipse sentence in the statement uses the usual
-- determinant over speed cubed in the regular angular parametrization.
noncomputable def ellipseK (a b t : ℝ) :=
  let x := fun u => a * cos u
  let y := fun u => b * sin u
  (deriv x t * deriv (deriv y) t - deriv y t * deriv (deriv x) t) /
    (√((deriv x t)^2 + (deriv y t)^2))^3

/-- geo.curves.four-vertex, ellipse example. Exactly the four axis
parameters are critical for the signed curvature of an unequal-axis ellipse. -/
theorem ellipse {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b)
    (ht : t ∈ Ico 0 (2*π)) :
    deriv (ellipseK a b) t = 0 ↔ t = 0 ∨ t = π/2 ∨ t = π ∨ t = 3*π/2 := by
  let v := fun u => a^2 * sin u ^ 2 + b^2 * cos u ^ 2
  have formula : ellipseK a b = fun u => a*b / (√(v u))^3 := by
    have x : deriv (fun u => a * cos u) = fun u => a * -sin u :=
      funext fun u => ((hasDerivAt_cos u).const_mul a).deriv
    have y : deriv (fun u => b * sin u) = fun u => b * cos u :=
      funext fun u => ((hasDerivAt_sin u).const_mul b).deriv
    funext u
    unfold ellipseK v
    dsimp only
    rw [x,y,((hasDerivAt_cos u).const_mul b).deriv,show deriv (fun z => a * -sin z) u = a * -cos u from ((hasDerivAt_sin u).neg.const_mul a).deriv]
    congr 1
    · linear_combination a*b*(sin_sq_add_cos_sq u)
    · ring_nf
  have pos : 0 < v t := by
    unfold v
    rcases eq_or_ne (sin t) 0 with h|h
    · rw [h,show cos t ^ 2 = 1 by nlinarith [sin_sq_add_cos_sq t]]
      positivity
    positivity
  have dv : HasDerivAt v ((a^2-b^2)*sin (2*t)) t := by
    convert (((hasDerivAt_sin t).pow 2).const_mul (a^2)).add
      (((hasDerivAt_cos t).pow 2).const_mul (b^2)) using 1
    rw [sin_two_mul]; ring
  have root := sqrt_pos.mpr pos
  have dk := (hasDerivAt_const t (a*b)).div ((dv.sqrt pos.ne').pow 3) (pow_ne_zero 3 root.ne')
  have ab : a^2-b^2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr ne)
  have crit : deriv (ellipseK a b) t = 0 ↔ sin (2*t) = 0 := by
    rw [formula]
    change deriv ((fun _ : ℝ => a*b) / (fun u => √(v u))^3) t = 0 ↔ _
    rw [dk.deriv]
    simp [div_eq_zero_iff, ha.ne',hb.ne',root.ne',ab]
  rw [crit,sin_eq_zero_iff]
  constructor
  · rintro ⟨n,e⟩
    have lo : (0:ℝ) ≤ n := nonneg_of_mul_nonneg_left (by linarith [ht.1] : 0 ≤ n*π) pi_pos
    have hi : (n:ℝ) < 4 := lt_of_mul_lt_mul_right (by linarith [ht.2] : (n:ℝ)*π < 4*π) pi_pos.le
    have i : 0 ≤ n := by exact_mod_cast lo
    have j : n < 4 := by exact_mod_cast hi
    interval_cases n <;> norm_num at e <;> solve
      | left; linarith
      | right; left; linarith
      | right; right; left; linarith
      | right; right; right; linarith
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by push_cast; ring⟩
    · exact ⟨2,by push_cast; ring⟩
    · exact ⟨3,by push_cast; ring⟩

end Arche.Lessons.Curves.FourVertex
