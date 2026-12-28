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
    by_contra! h
    obtain ⟨t,ht,nt⟩ := not_subset.mp h
    have ik : I ⊆ K := by
      intro s hs
      rcases le_total s t with st|ts
      · exact co.ordConnected.out z ht ⟨fwd hs,st⟩
      exact (nt (dom.ordConnected.out zero hs ⟨sub ht,ts⟩)).elim
    exact nt (maxi K y u co sub ik q (fun _ hs => e ⟨hs,ik hs⟩)
      (fun _ hs => g ⟨hs,ik hs⟩) ht)
  exact ⟨ki,fun _ ht => e ⟨ki ht,ht⟩,fun _ ht => g ⟨ki ht,ht⟩⟩
