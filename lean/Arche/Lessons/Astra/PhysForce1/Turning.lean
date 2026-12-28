import Arche.Lessons.Astra.PhysForce1.Symmetry
import Arche.Lessons.Astra.PhysForce1.Clock
import Arche.Lessons.Astra.PhysForce1.Integrable
open Set Filter Real MeasureTheory Topology Arche.Lessons.Mechanics
noncomputable section
namespace Arche.Lessons.Astra.PhysForce1.Turning

variable {a b m E : ℝ} {J : Set ℝ} {U V x v : ℝ → ℝ}

/-- The sign of the endpoint slopes prevents crossing either wall. -/
lemma trapped (x0 : x 0 = a) (cx : Continuous x) (lt : a < b) (cu : ContDiff ℝ 2 U)
    (left : U a = E) (right : U b = E) (da : deriv U a < 0) (db : 0 < deriv U b)
    (bound : ∀ t, U (x t) ≤ E) (t : ℝ) : x t ∈ Icc a b := by
  have d (z) := ((cu.differentiable (by decide)) z).hasDerivAt
  constructor
  · by_contra! h
    have low := (hasDerivAt_iff_tendsto_slope_left_right.mp (d a)).1
    obtain ⟨y,⟨hy,hy'⟩,hs⟩ := ((eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds h))).and
      (low.eventually (gt_mem_nhds da))).exists
    obtain ⟨s,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ t)
      (mem_univ 0) cx.continuousOn ⟨le_of_lt hy',by rw [x0]; exact le_of_lt hy⟩
    rw [slope_def_field,left,← e] at hs
    exact hs.not_ge (div_nonneg_of_nonpos (sub_nonpos.mpr (bound s))
      (sub_nonpos.mpr (by rw [e]; exact le_of_lt hy)))
  · by_contra! h
    have high := (hasDerivAt_iff_tendsto_slope_left_right.mp (d b)).2
    obtain ⟨y,⟨hy,hy'⟩,hs⟩ := ((eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h))).and
      (high.eventually (lt_mem_nhds db))).exists
    obtain ⟨s,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ 0)
      (mem_univ t) cx.continuousOn ⟨by rw [x0]; exact (lt.trans hy).le,le_of_lt hy'⟩
    rw [slope_def_field,right,← e] at hs
    exact hs.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bound s))
      (sub_nonneg.mpr (by rw [e]; exact le_of_lt hy)))


lemma crossing (hm : 0 < m) (lt : a < b) (cu : ContDiff ℝ 2 U)
    (left : U a = E) (right : U b = E) (low : ∀ s ∈ Ioo a b, U s < E)
    (da : deriv U a < 0) (db : 0 < deriv U b)
    (i : IntervalIntegrable (fun s => √(m/(2*(E-U s)))) volume a b)
    (p : Shared.Path m U x v) (x0 : x 0 = a) (v0 : v 0 = 0) :
    Set.range x = Icc a b ∧
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic x T} (2*Clock.F m a E U b) := by
  let H := Clock.F m a E U b
  have en (t) : m/2*v t^2 + U (x t) = E := by
    simpa [x0,v0,left] using p.energy hm cu t
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (p.dx t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (p.dv t).continuousAt
  have box := trapped x0 cx lt cu left right da db (fun t => by
    rw [← en t]; exact le_add_of_nonneg_left (by positivity))
  obtain ⟨_,mono,clock⟩ := Clock.clock hm lt cu low i
  have hh : 0 < H := by
    simpa [H,Clock.F] using mono (left_mem_Icc.mpr lt.le) (right_mem_Icc.mpr lt.le) lt
  have wall (s) (hz : v s = 0) : x s = a ∨ x s = b := by
    have e : U (x s) = E := by simpa [hz] using en s
    by_contra! h
    exact (low _ ⟨(box s).1.lt_of_ne h.1.symm,(box s).2.lt_of_ne h.2⟩).ne e
  have interior {t} (ok : ∀ s ∈ Icc 0 t, 0 ≤ v s) (s) (hs : s ∈ Ioo 0 t) :
      x s ∈ Ioo a b ∧ 0 < v s := by
    have pos : 0 < v s := by
      refine (ok _ (Ioo_subset_Icc_self hs)).lt_of_ne (fun z => ?_)
      have extremum : IsLocalMin v s := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
        exact z ▸ ok _ hu
      have e := extremum.hasDerivAt_eq_zero (p.dv s)
      rcases wall s z.symm with l | r
      · rw [l] at e
        exact (div_pos (neg_pos.mpr da) hm).ne e.symm
      · rw [r] at e
        exact (div_neg_of_neg_of_pos (neg_neg_of_pos db) hm).ne e
    have ne : U (x s) ≠ E := by
      have h := mul_pos (half_pos hm) (sq_pos_of_pos pos)
      linarith [en s]
    exact ⟨⟨(box s).1.lt_of_ne (fun e => ne (by rw [← e,left])),
      (box s).2.lt_of_ne (fun e => ne (by rw [e,right]))⟩,pos⟩
  have up : Icc 0 H ⊆ {s | 0 ≤ v s} := by
    apply ((isClosed_le continuous_const cv).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      (show 0 ≤ v 0 by rw [v0])
    intro t ht ok
    rcases (show 0 ≤ v t from ok (right_mem_Icc.mpr ht.1)).eq_or_lt with z|pos
    · rcases wall t z.symm with l|r
      · have d := p.dv t
        rw [l] at d
        have h := (hasDerivAt_iff_tendsto_slope_left_right.mp d).2
        filter_upwards [self_mem_nhdsWithin,h.eventually (lt_mem_nhds
          (div_pos (neg_pos.mpr da) hm))] with s hs hsl
        rw [slope_def_field,← z,sub_zero] at hsl
        exact (div_pos_iff_of_pos_right (sub_pos.mpr hs)).mp hsl |>.le
      · have pt := ht.1.lt_of_ne (fun e => lt.ne (x0.symm.trans (e.symm ▸ r)))
        have e := clock pt x0 p.dx (fun s _ => box s) (interior (fun _ h => ok h)) en
        rw [r] at e
        exact (ht.2.ne e.symm).elim
    · exact (cv.continuousAt.eventually (lt_mem_nhds pos)).filter_mono nhdsWithin_le_nhds
        |>.mono (fun s h => le_of_lt h)
  have ins := interior (t := H) (fun _ h => up h)
  have xt : x H = b := mono.injOn (box H) (right_mem_Icc.mpr lt.le)
    (clock hh x0 p.dx (fun s _ => box s) ins en)
  have vt : v H = 0 := by
    have e := en H
    rw [xt,right] at e
    by_contra h
    linarith [mul_pos (half_pos hm) (sq_pos_of_ne_zero h)]
  refine ⟨Subset.antisymm (range_subset_iff.mpr box) ?_,
    Symmetry.period p cu x0 v0 xt vt hh lt (fun s h => (ins s h).1.1)⟩
  intro y hy
  obtain ⟨s,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ 0)
    (mem_univ H) cx.continuousOn (show y ∈ Icc (x 0) (x H) by rwa [x0,xt])
  exact ⟨s,e⟩


/-- The integral converges jointly at the two walls. The unique global motion
fills the interval and returns for the first time after two crossings. -/
theorem turning (op : IsOpen J) (co : Convex ℝ J) (ca : a ∈ J) (cb : b ∈ J)
    (lt : a < b) (smooth : ContDiffOn ℝ 2 V J) (hm : 0 < m)
    (left : V a = E) (right : V b = E) (low : ∀ s ∈ Ioo a b, V s < E)
    (da : deriv V a < 0) (db : 0 < deriv V b) :
    let f := fun s => √(m/(2*(E-V s)))
    IntervalIntegrable f volume a b ∧
    Tendsto (fun p : ℝ × ℝ => ∫ s in p.1..p.2, f s)
      (𝓝[(Icc a b) ×ˢ (Icc a b)] (a,b)) (𝓝 (∫ s in a..b, f s)) ∧
    ∃ x v : ℝ → ℝ, x 0 = a ∧ v 0 = 0 ∧ Shared.Path m V x v ∧
      (∀ t, x t ∈ J) ∧ range x = Icc a b ∧
      IsLeast {T : ℝ | 0 < T ∧ Function.Periodic x T} (2*(∫ s in a..b, f s)) ∧
      (∀ y u, y 0 = a → u 0 = 0 → Shared.Path m V y u → (∀ t, y t ∈ J) → y = x ∧ u = v) := by
  intro f
  have i := Integrable.integrable op co ca cb lt smooth hm left right low da db
  obtain ⟨U,cu,bound,agree⟩ := Shared.cutoff op co ca cb lt smooth
  obtain ⟨x,v,p,x0,v0⟩ := Shared.global hm cu bound a 0
  have ea := agree a (left_mem_Icc.mpr lt.le)
  have eb := agree b (right_mem_Icc.mpr lt.le)
  have l := ea.eq_of_nhds.trans left
  have r := eb.eq_of_nhds.trans right
  have less (s) (hs : s ∈ Ioo a b) := (agree s (Ioo_subset_Icc_self hs)).eq_of_nhds.trans_lt (low s hs)
  have neg := ea.deriv_eq.trans_lt da
  have pos := db.trans_eq eb.deriv_eq.symm
  have j := Integrable.integrable isOpen_univ convex_univ (mem_univ _) (mem_univ _) lt
    cu.contDiffOn hm l r less neg pos
  obtain ⟨ran,per⟩ := crossing hm lt cu l r less neg pos j p x0 v0
  have stays (t) : x t ∈ Icc a b := ran ▸ mem_range_self t
  have maps (t) := co.ordConnected.out ca cb (stays t)
  have path : Shared.Path m V x v := ⟨p.dx,fun t => by
    rw [← (agree _ (stays t)).deriv_eq]; exact p.dv t⟩
  refine ⟨i,Clock.lim lt i,x,v,x0,v0,path,maps,ran,?_,?_⟩
  · have eq : Clock.F m a E U b = ∫ s in a..b, f s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le lt.le] at hs
      simp only [f,(agree s hs).eq_of_nhds]
    rwa [← eq]
  · intro y u y0 u0 q mq
    obtain ⟨ex,ev⟩ := Shared.unique op smooth convex_univ (mem_univ 0)
      (x := y) (y := x) (fun {t} _ => mq t) (fun {t} _ => maps t)
      (fun t _ => (q.dx t).hasDerivWithinAt) (fun t _ => (q.dv t).hasDerivWithinAt)
      (fun t _ => (path.dx t).hasDerivWithinAt) (fun t _ => (path.dv t).hasDerivWithinAt)
      (y0.trans x0.symm) (u0.trans v0.symm)
    exact ⟨funext fun t => ex (mem_univ t),funext fun t => ev (mem_univ t)⟩

end Arche.Lessons.Astra.PhysForce1.Turning
