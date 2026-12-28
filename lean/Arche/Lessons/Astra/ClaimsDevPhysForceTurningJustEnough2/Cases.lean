import Arche.Lessons.Astra.PhysForce1.Summit

open Real Set Filter Topology Arche.Lessons.Astra.PhysForce1
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough2.Cases

variable {m E a b w : ℝ} {U V x v : ℝ → ℝ} {J I : Set ℝ}

/-- For the cut-off potential, find the first hit and a positive speed floor. -/
private lemma hit (hm : 0 < m) (lt : a < b) (p : Shared.Path m U x v)
    (cu : ContDiff ℝ 2 U) (x0 : x 0 = a) (v0 : 0 < v 0)
    (en : m/2*v 0^2 + U a = E) (high : ∀ z ∈ Icc a b, U z ≤ U b)
    (above : U b < E) :
    ∃ T d : ℝ, 0 < T ∧ 0 < d ∧ x T = b ∧
      ∀ t ∈ Icc 0 T, x t ∈ Icc a b ∧ d ≤ v t := by
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (p.dx t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (p.dv t).continuousAt
  let d := √(2/m*(E-U b))
  have hd : 0 < d := sqrt_pos.mpr (mul_pos (by positivity) (sub_pos.mpr above))
  let S := {t : ℝ | x t ∈ Icc a b ∧ 0 ≤ v t}
  have cl : IsClosed S := (isClosed_Icc.preimage cx).inter (isClosed_Ici.preimage cv)
  have start : 0 ∈ S := ⟨by rw [x0]; exact left_mem_Icc.mpr lt.le,v0.le⟩
  have floor (s : ℝ) (hs : s ∈ S) : d ≤ v s := by
    have e := p.energy hm cu s
    rw [x0,en] at e
    apply (sqrt_le_iff).mpr
    refine ⟨hs.2,?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ hm]
    linarith [high _ hs.1]
  have climb (T : ℝ) (miss : ∀ t ∈ Ico 0 T, x t ≠ b) : Icc 0 T ⊆ S := by
    refine (cl.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin start ?_
    intro s hs
    have pos := hd.trans_le (floor s hs.1)
    have low := hs.1.1.2.lt_of_ne (miss s hs.2)
    have r := (hasDerivAt_iff_tendsto_slope_left_right.mp (p.dx s)).2
    filter_upwards [r.eventually (lt_mem_nhds pos),self_mem_nhdsWithin,
      ((cx.continuousAt (x := s)).continuousWithinAt (s := Ioi s)).eventually (gt_mem_nhds low),
      ((cv.continuousAt (x := s)).continuousWithinAt (s := Ioi s)).eventually (lt_mem_nhds pos)]
      with t rt ht xt vt
    rw [slope_def_field] at rt
    have h : 0 < x t - x s := (div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp rt
    exact ⟨⟨hs.1.1.1.trans (sub_pos.mp h).le,le_of_lt xt⟩,le_of_lt vt⟩
  obtain ⟨L,hL⟩ := exists_gt ((b-a)/d)
  have pl : 0 < L := (div_pos (sub_pos.mpr lt) hd).trans hL
  have exists_hit : ∃ s ∈ Ico 0 L, x s = b := by
    by_contra! h
    have sub := climb L h
    have line := (convex_Icc 0 L).mul_sub_le_image_sub_of_le_deriv cx.continuousOn
      (fun t _ => (p.dx t).differentiableAt.differentiableWithinAt) (C := d)
      (fun t ht => by rw [(p.dx t).deriv]; exact floor t (sub (interior_subset ht)))
      0 (left_mem_Icc.mpr pl.le) L (right_mem_Icc.mpr pl.le) pl.le
    nlinarith [(sub (right_mem_Icc.mpr pl.le)).1.2,(div_lt_iff₀ hd).mp hL]
  obtain ⟨s,hs,eq⟩ := exists_hit
  have hc : IsCompact (Icc 0 L ∩ x ⁻¹' {b}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage cx)
  obtain ⟨T,hT⟩ := hc.exists_isLeast ⟨s,Ico_subset_Icc_self hs,eq⟩
  have first := climb T fun t ht e => ht.2.not_ge
    (hT.2 ⟨⟨ht.1,ht.2.le.trans hT.1.1.2⟩,e⟩)
  have e : x T = b := hT.1.2
  refine ⟨T,d,hT.1.1.1.lt_of_ne ?_,hd,e,fun t ht => ⟨(first ht).1, floor t (first ht)⟩⟩
  rintro rfl
  exact lt.ne (x0.symm.trans e)

structure Motion (m : ℝ) (J : Set ℝ) (V : ℝ → ℝ) (I : Set ℝ) (x v : ℝ → ℝ) : Prop where
  loc : MapsTo x I J
  dx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t
  dv : ∀ t ∈ I, HasDerivWithinAt v (-deriv V (x t)/m) I t

/-- The given forward solution cannot be extended to a larger time interval. -/
def MaxMotion (m : ℝ) (J : Set ℝ) (V : ℝ → ℝ) (I : Set ℝ) (x v : ℝ → ℝ) :=
  ∀ (K : Set ℝ) (y u : ℝ → ℝ), Convex ℝ K → K ⊆ Ici 0 → I ⊆ K →
    Motion m J V K y u → EqOn x y I → EqOn v u I → K ⊆ I

private lemma compare (op : IsOpen J) (sm : ContDiffOn ℝ 2 V J)
    (dom : Convex ℝ I) (zero : 0 ∈ I) (fwd : I ⊆ Ici 0)
    (p : Motion m J V I x v) (maxi : MaxMotion m J V I x v)
    {K : Set ℝ} {y u : ℝ → ℝ} (co : Convex ℝ K) (z : 0 ∈ K) (sub : K ⊆ Ici 0)
    (q : Motion m J V K y u) (init : x 0 = y 0) (vel : v 0 = u 0) :
    K ⊆ I ∧ EqOn x y K ∧ EqOn v u K := by
  obtain ⟨e,g⟩ := Shared.unique (m := m) op sm (dom.inter co) ⟨zero,z⟩
    (p.loc.mono_left inter_subset_left) (q.loc.mono_left inter_subset_right)
    (fun t ht => (p.dx t ht.1).mono inter_subset_left)
    (fun t ht => (p.dv t ht.1).mono inter_subset_left)
    (fun t ht => (q.dx t ht.2).mono inter_subset_right)
    (fun t ht => (q.dv t ht.2).mono inter_subset_right) init vel
  have ki : K ⊆ I := by
    by_contra h
    obtain ⟨t,ht,nt⟩ := not_subset.mp h
    have ik : I ⊆ K := by
      intro s hs
      rcases le_total s t with st|ts
      · exact co.ordConnected.out z ht ⟨fwd hs,st⟩
      exact (nt (dom.ordConnected.out zero hs ⟨sub ht,ts⟩)).elim
    exact nt (maxi K y u co sub ik q (fun _ hs => e ⟨hs,ik hs⟩)
      (fun _ hs => g ⟨hs,ik hs⟩) ht)
  exact ⟨ki,fun _ ht => e ⟨ki ht,ht⟩,fun _ ht => g ⟨ki ht,ht⟩⟩

theorem certificate (hm : 0 < m) (op : IsOpen J) (co : Convex ℝ J)
    (sm : ContDiffOn ℝ 2 V J) (ha : a ∈ J) (hb : b ∈ J) (db : deriv V b = 0)
    (lt : a < b) (low : ∀ s ∈ Ico a b, V s < V b)
    (dom : Convex ℝ I) (zero : 0 ∈ I) (fwd : I ⊆ Ici 0)
    (p : Motion m J V I x v) (maxi : MaxMotion m J V I x v)
    (x0 : x 0 = a) (v0 : 0 < v 0) (en : m/2*v 0^2 + V a = E) :
    (E < V b → ∀ t ∈ I, x t < b) ∧
    (E = V b → I = Ici 0 ∧ (∀ t ≥ 0, x t < b ∧ 0 < v t) ∧ Tendsto x atTop (𝓝 b)) ∧
    (V b < E → ∃ T ∈ I, 0 < T ∧ x T = b ∧
      (∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc 0 T, d ≤ v t) ∧ ∃ s ∈ I, T < s ∧ b < x s) := by
  constructor
  · intro below t ht
    by_contra! h
    obtain ⟨s,hs,e⟩ := dom.isPreconnected.intermediate_value zero ht
      (show ContinuousOn x I from fun r hr => (p.dx r hr).continuousWithinAt)
      (show b ∈ Icc (x 0) (x t) from ⟨(x0.trans_lt lt).le,h⟩)
    have he := Energy.conserved dom hm p.dx p.dv p.loc
      (fun z hz => ((sm.contDiffAt (op.mem_nhds hz)).differentiableAt
        (by decide)).hasDerivAt.hasDerivWithinAt) hs zero
    rw [x0,en,e] at he
    exact below.not_ge (he ▸ le_add_of_nonneg_left (by positivity))
  constructor
  · intro critical
    have vel : v 0 = √(2/m*(V b-V a)) := by
      rw [← critical, ← en, add_sub_cancel_right,
        show 2/m*(m/2*v 0^2) = v 0^2 by field_simp,sqrt_sq v0.le]
    obtain ⟨y,u,y0,u0,mot,grow,_,_,lim,uniq⟩ := Summit.summit hm op co sm ha hb db lt low
    obtain ⟨ey,eu⟩ := uniq I x v dom zero fwd p.loc x0 vel p.dx p.dv
    have sub := maxi (Ici 0) y u (convex_Ici _) Subset.rfl fwd
      ⟨fun t ht => co.ordConnected.out ha hb (Ico_subset_Icc_self (grow t ht).1),
       fun t ht => (mot t ht).1.hasDerivWithinAt,fun t ht => (mot t ht).2.hasDerivWithinAt⟩
      ey.symm eu.symm
    refine ⟨Subset.antisymm fwd sub, fun t ht => ?_,lim.congr' ?_⟩
    · rw [← ey (sub ht),← eu (sub ht)]
      exact ⟨(grow t ht).1.2,(grow t ht).2⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using ey (sub ht)
  intro above
  obtain ⟨c,bc,hc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (op.mem_nhds hb))
  obtain ⟨U,cu,bd,agree⟩ := Shared.cutoff op co ha (hc (right_mem_Ioc.mpr bc)) (lt.trans bc) sm
  have same (z) (hz : z ∈ Icc a b) := (agree z ⟨hz.1,hz.2.trans bc.le⟩).eq_of_nhds
  have eb := same b (right_mem_Icc.mpr lt.le)
  have high (z) (hz : z ∈ Icc a b) : U z ≤ U b := by
    rw [same z hz,eb]
    rcases hz.2.eq_or_lt with e|e
    · rw [e]
    exact (low z ⟨hz.1,e⟩).le
  obtain ⟨y,u,path,y0,u0⟩ := Shared.global hm cu bd a (v 0)
  obtain ⟨T,d,tpos,dpos,top,climb⟩ := hit hm lt path cu y0 (v0.trans_eq u0.symm)
    (by rw [u0,same a (left_mem_Icc.mpr lt.le)]; exact en) high (eb.trans_lt above)
  have after : {s | y s ∈ Ioo b c} ∈ 𝓝[>] T := by
    have vp := dpos.trans_le (climb T (right_mem_Icc.mpr tpos.le)).2
    have slope := (hasDerivAt_iff_tendsto_slope_left_right.mp (path.dx T)).2
    filter_upwards [slope.eventually (lt_mem_nhds vp),self_mem_nhdsWithin,
      ((path.dx T).continuousAt.continuousWithinAt (s := Ioi T)).eventually
        (gt_mem_nhds (top.trans_lt bc))] with s hs st sc
    rw [slope_def_field,top] at hs
    exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr st)).mp hs),sc⟩
  obtain ⟨S,ts,ok⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp after
  have inside (s) (hs : s ∈ Icc 0 S) : y s ∈ Icc a c := by
    rcases le_or_gt s T with h|h
    · have k := (climb s ⟨hs.1,h⟩).1
      exact ⟨k.1,k.2.trans bc.le⟩
    have k : y s ∈ Ioo b c := ok ⟨h,hs.2⟩
    exact ⟨(lt.trans k.1).le,k.2.le⟩
  have pos := (tpos.trans ts).le
  have q : Motion m J V (Icc 0 S) y u := by
    refine ⟨fun s hs => co.ordConnected.out ha (hc (right_mem_Ioc.mpr bc)) (inside s hs),
      fun s _ => (path.dx s).hasDerivWithinAt,fun s hs => ?_⟩
    rw [← (agree _ (inside s hs)).deriv_eq]
    exact (path.dv s).hasDerivWithinAt
  obtain ⟨sub,ey,eu⟩ := compare op sm dom zero fwd p maxi (convex_Icc 0 S)
    (left_mem_Icc.mpr pos) Icc_subset_Ici_self q (x0.trans y0.symm) u0.symm
  have it : T ∈ Icc 0 S := ⟨tpos.le,ts.le⟩
  have is' := right_mem_Icc.mpr pos
  refine ⟨T,sub it,tpos,(ey it).trans top,⟨d,dpos,fun t ht => ?_⟩,S,sub is',ts,?_⟩
  · rw [eu (show t ∈ Icc 0 S from ⟨ht.1,ht.2.trans ts.le⟩)]
    exact (climb t ht).2
  rw [ey is']
  exact (show y S ∈ Ioo b c from ok (right_mem_Ioc.mpr ts)).1

end Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough2.Cases
