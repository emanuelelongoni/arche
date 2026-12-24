import Mathlib
open Set Filter Topology Metric
namespace Arche.Lessons.Contractions.ImplicitPlane

private lemma mv {f d : ℝ → ℝ} {a b x z : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt f (d t) t) (hx : x ∈ Icc a b) (hz : z ∈ Icc a b) :
    ∃ t ∈ uIcc x z, f z - f x = d t * (z-x) := by
  have aux (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (lt : u < v) :
      ∃ t ∈ Icc u v, f v - f u = d t * (v-u) := by
    have sub := Icc_subset_Icc hu.1 hv.2
    obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f d lt
      (fun t ht => (h t (sub ht)).continuousAt.continuousWithinAt)
      (fun t ht => h t (sub (Ioo_subset_Icc_self ht)))
    exact ⟨t,Ioo_subset_Icc_self ht,((eq_div_iff (sub_ne_zero.mpr lt.ne')).mp eq).symm⟩
  rcases lt_trichotomy x z with l|e|l
  · obtain ⟨t,ht,eq⟩ := aux x z hx hz l
    exact ⟨t,Icc_subset_uIcc ht,eq⟩
  · subst z; exact ⟨x,left_mem_uIcc,by simp⟩
  · obtain ⟨t,ht,eq⟩ := aux z x hz hx l
    exact ⟨t,Icc_subset_uIcc' ht,by linarith⟩

private lemma betweenLimit {x y : ℝ} {g t : ℝ → ℝ}
    (hg : Tendsto g (𝓝 x) (𝓝 y)) (ht : ∀ᶠ z in 𝓝 x, t z ∈ uIcc y (g z)) :
    Tendsto t (𝓝 x) (𝓝 y) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp hg)
  filter_upwards [ht] with z hz
  rw [dist_comm (g z)]
  exact Real.dist_le_of_mem_uIcc hz left_mem_uIcc

private lemma slopeAt {F X Y : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {a b k h m M x : ℝ}
    (mp : 0 < m)
    (box : ∀ u ∈ Icc (a-k) (a+k), ∀ v ∈ Icc (b-h) (b+h),
      HasDerivAt (fun z => F (z,v)) (X (u,v)) u ∧
      HasDerivAt (fun z => F (u,z)) (Y (u,v)) v ∧
      |X (u,v)| ≤ M ∧ m ≤ Y (u,v) ∧ ContinuousAt X (u,v) ∧ ContinuousAt Y (u,v))
    (root : ∀ u ∈ Ioo (a-k) (a+k), g u ∈ Ioo (b-h) (b+h) ∧ F (u,g u) = 0)
    (hx : x ∈ Ioo (a-k) (a+k)) :
    HasDerivAt g (-X (x,g x) / Y (x,g x)) x := by
  let I := Ioo (a-k) (a+k)
  have ix := Ioo_subset_Icc_self hx
  have iy := Ioo_subset_Icc_self (root x hx).1
  have pair (z : ℝ) : ∃ t s : ℝ, z ∈ I →
      t ∈ uIcc x z ∧ s ∈ uIcc (g x) (g z) ∧ |X (t,g z)| ≤ M ∧ m ≤ Y (x,s) ∧
      X (t,g z)*(z-x) + Y (x,s)*(g z-g x) = 0 := by
    by_cases hz : z ∈ I
    · have iz := Ioo_subset_Icc_self hz
      have iw := Ioo_subset_Icc_self (root z hz).1
      obtain ⟨t,ht,et⟩ := mv (d := fun u => X (u,g z))
        (fun u hu => (box u hu _ iw).1) ix iz
      obtain ⟨s,hs,es⟩ := mv (d := fun v => Y (x,v))
        (fun v hv => (box _ ix v hv).2.1) iy iw
      refine ⟨t,s,fun _ => ⟨ht,hs,(box _ (uIcc_subset_Icc ix iz ht) _ iw).2.2.1,
        (box _ ix _ (uIcc_subset_Icc iy iw hs)).2.2.2.1,?_⟩⟩
      linarith [(root x hx).2,(root z hz).2]
    · exact ⟨x,g x,fun h => (hz h).elim⟩
  choose t s H using pair
  have near : ∀ᶠ z in 𝓝 x, z ∈ I := isOpen_Ioo.mem_nhds hx
  have cg : Tendsto g (𝓝 x) (𝓝 (g x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have lim : Tendsto (fun z => M/m * dist z x) (𝓝 x) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M/m)).mul
        (tendsto_iff_dist_tendsto_zero.mp (tendsto_id (α := ℝ) (x := 𝓝 x)))
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ lim
    filter_upwards [near] with z hz
    obtain ⟨_,_,ub,lb,eq⟩ := H z hz
    rw [Real.dist_eq,Real.dist_eq,div_mul_eq_mul_div,le_div_iff₀ mp,mul_comm]
    calc
      _ ≤ |Y (x,s z)| * |g z-g x| := mul_le_mul_of_nonneg_right (lb.trans (le_abs_self _)) (abs_nonneg _)
      _ = |X (t z,g z)| * |z-x| := by
        rw [← abs_mul,← abs_mul,show Y (x,s z)*(g z-g x) = -(X (t z,g z)*(z-x)) by linarith,abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right ub (abs_nonneg _)
  have ct := betweenLimit (t := t) (g := id) (y := x) (x := x) tendsto_id
    (near.mono fun z hz => (H z hz).1)
  have cs := betweenLimit (t := s) cg (near.mono fun z hz => (H z hz).2.1)
  obtain ⟨lb,cX,cY⟩ := (box _ ix _ iy).2.2.2
  have lim := ((cX.tendsto.comp (ct.prodMk_nhds cg)).neg).div
    (cY.tendsto.comp (tendsto_const_nhds.prodMk_nhds cs)) (mp.trans_le lb).ne'
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (lim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with z ne hz
  obtain ⟨_,_,_,l,eq⟩ := H z hz
  change -X (t z,g z) / Y (x,s z) = slope g x z
  rw [slope_def_field,div_eq_div_iff (mp.trans_le l).ne' (sub_ne_zero.mpr ne)]
  linarith

def Sol (F X Y : ℝ × ℝ → ℝ) (a b : ℝ) :=
  ∃ k h : ℝ, 0 < k ∧ 0 < h ∧ ∃ g : ℝ → ℝ, g a = b ∧
    ∀ x : ℝ, |x-a| < k → |g x-b| < h ∧
      (∀ y : ℝ, |y-b| < h → (F (x,y) = 0 ↔ y = g x)) ∧
      HasDerivAt g (-X (x,g x) / Y (x,g x)) x

private lemma joint {F X Y : ℝ × ℝ → ℝ} {a b : ℝ}
    (loc : ∀ᶠ p in 𝓝 (a,b), HasDerivAt (fun z => F (z,p.2)) (X p) p.1 ∧
      HasDerivAt (fun z => F (p.1,z)) (Y p) p.2 ∧ ContinuousAt X p ∧ ContinuousAt Y p) :
    ContinuousAt F (a,b) := by
  let M := |X (a,b)|+1
  let N := |Y (a,b)|+1
  obtain ⟨cx,cy⟩ := loc.self_of_nhds.2.2
  obtain ⟨r,rp,B⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem loc (inter_mem (cx.abs (gt_mem_nhds (show |X (a,b)| < M by unfold M; linarith)))
      (cy.abs (gt_mem_nhds (show |Y (a,b)| < N by unfold N; linarith)))))
  have box {x y : ℝ} (hx : x ∈ Icc (a-r) (a+r)) (hy : y ∈ Icc (b-r) (b+r)) :=
    B (show (x,y) ∈ closedBall (a,b) r by
      simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le]
      exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩)
  have lim : Tendsto (fun p : ℝ × ℝ => M*|p.1-a| + N*|p.2-b|) (𝓝 (a,b)) (𝓝 0) := by
    have c : Continuous (fun p : ℝ × ℝ => M*|p.1-a| + N*|p.2-b|) := by fun_prop
    simpa using c.tendsto (a,b)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ lim
  filter_upwards [closedBall_mem_nhds (a,b) rp] with p hp
  rcases p with ⟨x,y⟩
  simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le] at hp
  have ix : x ∈ Icc (a-r) (a+r) := ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
  have iy : y ∈ Icc (b-r) (b+r) := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have ia : a ∈ Icc (a-r) (a+r) := ⟨by linarith,by linarith⟩
  have ib : b ∈ Icc (b-r) (b+r) := ⟨by linarith,by linarith⟩
  obtain ⟨t,ht,et⟩ := mv (f := fun z => F (z,y)) (d := fun z => X (z,y))
    (fun z hz => (box hz iy).1.1) ia ix
  obtain ⟨s,hs,es⟩ := mv (f := fun z => F (a,z)) (d := fun z => Y (a,z))
    (fun z hz => (box ia hz).1.2.1) ib iy
  apply (dist_triangle _ (F (a,y)) _).trans
  rw [Real.dist_eq,Real.dist_eq,et,es,abs_mul,abs_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_of_lt (box (uIcc_subset_Icc ia ix ht) iy).2.1) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (le_of_lt (box ia (uIcc_subset_Icc ib iy hs)).2.2) (abs_nonneg _))

private lemma posCase {F X Y : ℝ × ℝ → ℝ} {a b : ℝ}
    (loc : ∀ᶠ p in 𝓝 (a,b), HasDerivAt (fun z => F (z,p.2)) (X p) p.1 ∧
      HasDerivAt (fun z => F (p.1,z)) (Y p) p.2 ∧ ContinuousAt X p ∧ ContinuousAt Y p)
    (zero : F (a,b) = 0) (pos : 0 < Y (a,b)) : Sol F X Y a b := by
  have cont : ∀ᶠ p in 𝓝 (a,b), ContinuousAt F p :=
    (eventually_eventually_nhds.mpr loc).mono fun ⟨_,_⟩ h => joint h
  let m := Y (a,b)/2
  let M := |X (a,b)|+1
  have mp : 0 < m := half_pos pos
  obtain ⟨cx,cy⟩ := loc.self_of_nhds.2.2
  obtain ⟨h,hp,B⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (loc.and cont) (inter_mem (cx.abs (gt_mem_nhds (show |X (a,b)| < M by unfold M; linarith)))
      (cy (lt_mem_nhds (show m < Y (a,b) from half_lt_self pos)))))
  let I := Icc (a-h) (a+h)
  let J := Icc (b-h) (b+h)
  have box {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :=
    B (show (x,y) ∈ closedBall (a,b) h by
      simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le]
      obtain ⟨l,r⟩ := hx
      obtain ⟨u,v⟩ := hy
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩)
  have inc {x : ℝ} (hx : x ∈ I) : StrictMonoOn (fun y => F (x,y)) J := by
    intro u hu v hv lt
    obtain ⟨t,ht,eq⟩ := mv (f := fun y => F (x,y)) (d := fun y => Y (x,y))
      (fun y hy => (box hx hy).1.1.2.1) hu hv
    have l : m < Y (x,t) := (box hx (uIcc_subset_Icc hu hv ht)).2.2
    exact sub_pos.mp (eq.symm ▸ mul_pos (mp.trans l) (sub_pos.mpr lt))
  have ai : a ∈ I := ⟨by linarith,by linarith⟩
  have bj : b ∈ J := ⟨by linarith,by linarith⟩
  have lo : b-h ∈ J := left_mem_Icc.mpr (by linarith)
  have hi : b+h ∈ J := right_mem_Icc.mpr (by linarith)
  have neg : F (a,b-h) < 0 := (inc ai lo bj (by linarith)).trans_eq zero
  have plus : 0 < F (a,b+h) := zero.symm.trans_lt (inc ai bj hi (by linarith))
  obtain ⟨k,kp,K⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds a hp)
      (inter_mem (((box ai lo).1.2.comp (f := fun x => (x,b-h)) (by fun_prop)) (gt_mem_nhds neg))
        (((box ai hi).1.2.comp (f := fun x => (x,b+h)) (by fun_prop)) (lt_mem_nhds plus))))
  have small {x : ℝ} (hx : x ∈ Icc (a-k) (a+k)) :=
    K (show x ∈ closedBall a k by
      rw [mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> linarith [hx.1,hx.2])
  have incl {x : ℝ} (hx : x ∈ Icc (a-k) (a+k)) : x ∈ I := by
    have h' := (small hx).1
    rw [mem_closedBall,Real.dist_eq,abs_le] at h'
    constructor <;> linarith [h'.1,h'.2]
  have solve (x : ℝ) : ∃ y : ℝ, x ∈ Ioo (a-k) (a+k) → y ∈ Ioo (b-h) (b+h) ∧ F (x,y) = 0 := by
    by_cases hx : x ∈ Ioo (a-k) (a+k)
    · have h' := Ioo_subset_Icc_self hx
      have l : F (x,b-h) < 0 := (small h').2.1
      have u : 0 < F (x,b+h) := (small h').2.2
      have cont : ContinuousOn (fun y => F (x,y)) J :=
        fun y hy => (box (incl h') hy).1.1.2.1.continuousAt.continuousWithinAt
      obtain ⟨y,hy,eq⟩ := intermediate_value_Icc (by linarith) cont ⟨l.le,u.le⟩
      refine ⟨y,fun _ => ⟨⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩,eq⟩⟩
      · intro e; subst y; exact l.ne eq
      · intro e; subst y; exact u.ne' eq
    · exact ⟨b,fun h => (hx h).elim⟩
  choose g root using solve
  have unq {x y : ℝ} (hx : x ∈ Ioo (a-k) (a+k)) (hy : y ∈ J) (e : F (x,y) = 0) :
      y = g x := (inc (incl (Ioo_subset_Icc_self hx))).injOn hy
        (Ioo_subset_Icc_self (root x hx).1) (e.trans (root x hx).2.symm)
  refine ⟨k,h,kp,hp,g,(unq ⟨by linarith,by linarith⟩ bj zero).symm,?_⟩
  intro x hx
  rw [abs_lt] at hx
  have ix : x ∈ Ioo (a-k) (a+k) := ⟨by linarith,by linarith⟩
  refine ⟨?_,?_,slopeAt mp (M := M) ?_ root ix⟩
  · rw [abs_lt]; constructor <;> linarith [(root x ix).1.1,(root x ix).1.2]
  · intro y hy
    rw [abs_lt] at hy
    exact ⟨unq ix ⟨by linarith,by linarith⟩,fun e => e.symm ▸ (root x ix).2⟩
  · intro u hu v hv
    have d := box (incl hu) hv
    exact ⟨d.1.1.1,d.1.1.2.1,le_of_lt d.2.1,le_of_lt d.2.2,d.1.1.2.2⟩

/-- ana.contract.implicit-plane.proof -/
theorem plane {U : Set (ℝ × ℝ)} (ho : IsOpen U) {F X Y : ℝ × ℝ → ℝ}
    (dx : ∀ p ∈ U, HasDerivAt (fun z => F (z,p.2)) (X p) p.1)
    (dy : ∀ p ∈ U, HasDerivAt (fun z => F (p.1,z)) (Y p) p.2)
    (cx : ContinuousOn X U) (cy : ContinuousOn Y U)
    {a b : ℝ} (ha : (a,b) ∈ U) (zero : F (a,b) = 0) (nz : Y (a,b) ≠ 0) :
    Sol F X Y a b := by
  rcases lt_or_gt_of_ne nz with h|h
  · have s : Sol (-F) (-X) (-Y) a b := by
      apply posCase _ (by simp [zero]) (neg_pos.mpr h)
      filter_upwards [ho.mem_nhds ha] with p hp
      exact ⟨(dx p hp).neg,(dy p hp).neg,(cx.neg.continuousAt (ho.mem_nhds hp)),
        (cy.neg.continuousAt (ho.mem_nhds hp))⟩
    obtain ⟨k,r,hk,hr,g,ga,H⟩ := s
    refine ⟨k,r,hk,hr,g,ga,fun x hx => ?_⟩
    simpa [div_neg,neg_div] using H x hx
  · apply posCase _ zero h
    filter_upwards [ho.mem_nhds ha] with p hp
    exact ⟨dx p hp,dy p hp,cx.continuousAt (ho.mem_nhds hp),cy.continuousAt (ho.mem_nhds hp)⟩
end Arche.Lessons.Contractions.ImplicitPlane


