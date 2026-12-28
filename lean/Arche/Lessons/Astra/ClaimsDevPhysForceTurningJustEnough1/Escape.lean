import Arche.Lessons.Astra.PhysForce1.Shared

open Real Set Filter Topology Arche.Lessons.Astra.PhysForce1
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough1.Escape

structure Flight (g R : ℝ) (I : Set ℝ) (x u : ℝ → ℝ) : Prop where
  pos : ∀ t ∈ I, 0 < x t
  dx : ∀ t ∈ I, HasDerivWithinAt x (u t) I t
  du : ∀ t ∈ I, HasDerivWithinAt u (-(g * R^2) / x t ^ 2) I t

/-- No extension to a strictly larger forward interval. -/
def MaximalFlight (g R : ℝ) (I : Set ℝ) (x u : ℝ → ℝ) : Prop :=
  ∀ (T : ℝ) (y w : ℝ → ℝ), I ⊆ Ico 0 T → Flight g R (Ico 0 T) y w →
    EqOn x y I → EqOn u w I → Ico 0 T ⊆ I

variable {g R v : ℝ} {I : Set ℝ} {x u : ℝ → ℝ}

private lemma potential (g R : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun s => -(g * R^2) / s) (g * R^2 / z^2) z := by
  simp only [div_eq_mul_inv]
  exact ((hasDerivAt_inv hz.ne').const_mul (-(g * R^2))).congr_deriv (by ring)

private lemma energy (_hR : 0 < R) (co : Convex ℝ I) (zero : 0 ∈ I)
    (m : Flight g R I x u) (x0 : x 0 = R) (u0 : u 0 = v) (t : ℝ) (ht : t ∈ I) :
    u t ^ 2 = v^2 - 2*g*R + 2*g*R^2/x t := by
  have h := Energy.conserved (D := fun z => g*R^2/z^2) (J := Ioi 0) co
    (by norm_num : (0:ℝ) < 1) m.dx (fun s hs => by simpa [neg_div] using m.du s hs)
    (fun {_} h => m.pos _ h) (fun z hz => (potential g R hz).hasDerivWithinAt) ht zero
  rw [x0,u0] at h
  have hx := m.pos t ht
  field_simp at h ⊢
  linarith

private lemma decreasing (co : Convex ℝ I) {f d : ℝ → ℝ}
    (hd : ∀ t ∈ I, HasDerivWithinAt f (d t) I t)
    (hn : ∀ t ∈ I, d t ≤ 0) : AntitoneOn f I :=
  antitoneOn_of_hasDerivWithinAt_nonpos co (f' := d)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))

/-- If the flight always ascends, the singularity cannot obstruct continuation.
On a bounded time interval we cut off the potential beyond the entire path. -/
private lemma forever (hg : 0 < g) (hR : 0 < R) (hv : 0 < v)
    (co : Convex ℝ I) (zero : 0 ∈ I) (forward : I ⊆ Ici 0)
    (m : Flight g R I x u) (x0 : x 0 = R) (u0 : u 0 = v)
    (maxi : MaximalFlight g R I x u) (up : ∀ t ∈ I, 0 < u t)
    (inc : MonotoneOn x I) : ¬ BddAbove I := by
  intro bdd
  let T := sSup I
  have hT : 0 ≤ T := le_csSup bdd zero
  have dec := decreasing (d := fun t => -(g*R^2)/x t^2) co m.du
    (fun t _ => div_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
      (sq_nonneg _))
  have bounds (t) (ht : t ∈ I) : x t ∈ Icc R (R+v*T) := by
    have ht0 : 0 ≤ t := forward ht
    have h := co.norm_image_sub_le_of_norm_hasDerivWithin_le (C := v) m.dx
      (fun s hs => by
        rw [norm_eq_abs, abs_of_pos (up s hs), ← u0]
        exact dec zero hs (forward hs)) zero ht
    rw [norm_eq_abs, x0, sub_zero, norm_eq_abs, abs_of_nonneg ht0] at h
    exact ⟨x0 ▸ inc zero ht ht0, by
      linarith [(le_abs_self _).trans h, mul_le_mul_of_nonneg_left
        (show t ≤ T from le_csSup bdd ht) hv.le]⟩
  let a := R/2
  let b := R+v*T+1
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := by unfold a b; linarith [mul_nonneg hv.le hT]
  have inside : Icc R (R+v*T) ⊆ Ioo a b := by
    rintro z ⟨hz,hz'⟩
    unfold a b
    exact ⟨by linarith,by linarith⟩
  have smooth : ContDiffOn ℝ 2 (fun z : ℝ => -(g*R^2)/z) (Ioi 0) :=
    contDiffOn_const.div contDiffOn_id (fun _ hz => (show (0:ℝ) < _ from hz).ne')
  obtain ⟨U,cu,lower,agree⟩ := Shared.cutoff isOpen_Ioi (convex_Ioi 0) ha
    (ha.trans hab) hab smooth
  obtain ⟨y,w,path,y0,w0⟩ := Shared.global (by norm_num : (0:ℝ) < 1) cu lower R v
  have force {z : ℝ} (hz : z ∈ Ioo a b) :
      -deriv U z / 1 = -(g*R^2)/z^2 := by
    rw [(agree _ (Ioo_subset_Icc_self hz)).deriv_eq, (potential g R (ha.trans hz.1)).deriv,
      div_one, neg_div]
  obtain ⟨ey,ew⟩ := Shared.unique (m := 1) isOpen_univ cu.contDiffOn co zero
    (mapsTo_univ x I) (mapsTo_univ y I) m.dx
    (fun t ht => by rw [force (inside (bounds t ht))]; exact m.du t ht)
    (fun t _ => (path.dx t).hasDerivWithinAt) (fun t _ => (path.dv t).hasDerivWithinAt)
    (x0.trans y0.symm) (u0.trans w0.symm)
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (path.dx t).continuousAt
  have sub : I ⊆ y ⁻¹' Icc R (R+v*T) := fun t ht => by
    rw [mem_preimage, ← ey ht]; exact bounds t ht
  have lim : y T ∈ Ioo a b := inside (closure_minimal sub (isClosed_Icc.preimage cy)
    (csSup_mem_closure ⟨0,zero⟩ bdd))
  obtain ⟨δ,hd,hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_Ioo.preimage cy).mem_nhds
    (show T ∈ y ⁻¹' Ioo a b from lim))
  have loc (t) (ht : t ∈ Ico 0 (T+δ)) : y t ∈ Ioo a b := by
    by_cases lt : t < T
    · obtain ⟨s,hs,ts⟩ := exists_lt_of_lt_csSup (show I.Nonempty from ⟨0,zero⟩) lt
      exact inside (sub (co.ordConnected.out zero hs (show t ∈ Icc 0 s from ⟨ht.1,ts.le⟩)))
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.2]
  have ext := maxi (T+δ) y w (fun t ht => ⟨forward ht,
    (show t ≤ T from le_csSup bdd ht).trans_lt (by linarith)⟩)
    ⟨fun t ht => ha.trans (loc t ht).1,fun t _ => (path.dx t).hasDerivWithinAt,
      fun t ht => by rw [← force (loc t ht)]; exact (path.dv t).hasDerivWithinAt⟩ ey ew
  have : T+δ/2 ≤ T := le_csSup bdd (ext ⟨by linarith,by linarith⟩)
  linarith

private lemma escape (hg : 0 < g) (hR : 0 < R) (hv : 0 < v)
    (co : Convex ℝ I) (zero : 0 ∈ I) (forward : I ⊆ Ici 0)
    (m : Flight g R I x u) (x0 : x 0 = R) (u0 : u 0 = v)
    (maxi : MaximalFlight g R I x u) (nz : ∀ t ∈ I, u t ≠ 0) :
    I = Ici 0 ∧ (∀ t ∈ I, 0 < u t) ∧ Tendsto x atTop atTop := by
  have up (t) (ht : t ∈ I) : 0 < u t := by
    by_contra! e
    obtain ⟨s,hs,us⟩ := co.isPreconnected.intermediate_value ht zero
      (show ContinuousOn u I from fun z hz => (m.du z hz).continuousWithinAt)
      (show (0:ℝ) ∈ Icc (u t) (u 0) from ⟨e,by rw [u0]; exact hv.le⟩)
    exact nz s hs us
  have inc : MonotoneOn x I := (strictMonoOn_of_hasDerivWithinAt_pos (f' := u) co
    (fun t ht => (m.dx t ht).continuousWithinAt)
    (fun t ht => (m.dx t (interior_subset ht)).mono interior_subset)
    (fun t ht => up t (interior_subset ht))).monotoneOn
  have times := not_bddAbove_iff.mp (forever hg hR hv co zero forward m x0 u0 maxi up inc)
  have full : Ici 0 ⊆ I := by
    intro t ht
    obtain ⟨s,hs,ts⟩ := times t
    exact co.ordConnected.out zero hs ⟨ht,ts.le⟩
  refine ⟨Subset.antisymm forward full, up, tendsto_atTop.2 fun C => ?_⟩
  have unbounded : ∃ s ∈ I, C ≤ x s := by
    by_contra! h
    have cp := (m.pos 0 zero).trans (h 0 zero)
    let k := g*R^2/C^2
    have kp : 0 < k := by unfold k; positivity
    have anti : AntitoneOn (fun t => u t + k*t) I := by
      apply decreasing (d := fun t => -(g*R^2)/x t^2 + k*1) co
      · exact fun t ht => (m.du t ht).add (((hasDerivAt_id' t).const_mul k).hasDerivWithinAt)
      intro t ht
      rw [mul_one, neg_div, add_comm, ← sub_eq_add_neg, sub_nonpos]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (m.pos t ht) 2)
        (pow_le_pow_left₀ (m.pos t ht).le (h t ht).le 2)
    obtain ⟨t,ht,lt⟩ := times (v/k)
    have le := anti zero ht (forward ht)
    simp only [u0,mul_zero,add_zero] at le
    nlinarith [(div_lt_iff₀ kp).mp lt, up t ht]
  obtain ⟨s,hs,cs⟩ := unbounded
  filter_upwards [eventually_ge_atTop s] with t ht
  exact cs.trans (inc hs (full (le_trans (show 0 ≤ s from forward hs) ht)) ht)

theorem m8 :
    (∀ (g R v : ℝ) (I : Set ℝ) (x u : ℝ → ℝ), 0 < g → 0 < R → 0 < v →
      Convex ℝ I → 0 ∈ I → I ⊆ Ici 0 → Flight g R I x u → x 0 = R → u 0 = v →
      MaximalFlight g R I x u →
      (v^2 < 2*g*R → (∃ C, ∀ t ∈ I, x t ≤ C) ∧ ∃ t ∈ I, u t = 0) ∧
      (2*g*R ≤ v^2 → I = Ici 0 ∧ (∀ t ∈ I, 0 < u t) ∧ Tendsto x atTop atTop ∧
        (v^2 = 2*g*R → Tendsto u atTop (𝓝 0)))) ∧
    √(2*9.8*6371000) ∈ Ioo (11100:ℝ) 11200 := by
  constructor
  · intro g R v I x u hg hR hv co zero forward m x0 u0 maxi
    have e := energy hR co zero m x0 u0
    have run := escape hg hR hv co zero forward m x0 u0 maxi
    constructor
    · intro h
      let C := 2*g*R^2/(2*g*R-v^2)
      have bound (t) (ht : t ∈ I) : x t ≤ C := by
        have hle : 2*g*R-v^2 ≤ 2*g*R^2/x t := by linarith [e t ht,sq_nonneg (u t)]
        rw [le_div_iff₀ (m.pos t ht)] at hle
        exact (le_div_iff₀ (sub_pos.mpr h)).mpr (by rwa [mul_comm])
      refine ⟨⟨C,bound⟩,?_⟩
      by_contra! nz
      obtain ⟨full,_,lim⟩ := run nz
      obtain ⟨t,ht,lt⟩ := ((eventually_ge_atTop (0:ℝ)).and (lim.eventually
        (eventually_gt_atTop C))).exists
      exact lt.not_ge (bound t (by rw [full]; exact ht))
    intro h
    have nz (t) (ht : t ∈ I) : u t ≠ 0 := by
      intro eq
      have hx := m.pos t ht
      have pe : 0 < 2*g*R^2/x t := by positivity
      nlinarith [e t ht]
    obtain ⟨full,up,lim⟩ := run nz
    refine ⟨full,up,lim,fun eq => ?_⟩
    have l : Tendsto (fun t => 2*g*R^2/x t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop lim
    have ls := l.sqrt
    rw [sqrt_zero] at ls
    apply ls.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have ht' : t ∈ I := by rw [full]; exact ht
    have sq := e t ht'
    rw [eq, sub_self, zero_add] at sq
    rw [← sq, sqrt_sq (up t ht').le]
  · rw [mem_Ioo, lt_sqrt (by norm_num), sqrt_lt (by norm_num) (by norm_num)]
    norm_num

end Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough1.Escape
