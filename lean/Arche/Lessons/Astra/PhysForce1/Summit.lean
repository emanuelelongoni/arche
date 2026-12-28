import Arche.Lessons.Astra.PhysForce1.Shared

open Set Filter Real
open scoped Topology
noncomputable section

namespace Arche.Lessons.Astra.PhysForce1.Summit
open Shared

variable {m a b : ℝ} {U x v : ℝ → ℝ}

/-- Attaining the summit with exactly its potential energy would give
the equilibrium's initial data after translating the time origin. -/
lemma miss (p : Shared.Path m U x v) (cu : ContDiff ℝ 2 U) (db : deriv U b = 0)
    (lt : x 0 < b) (hm : 0 < m)
    (en : ∀ t, m/2*v t^2 + U (x t) = U b) (s : ℝ) : x s ≠ b := by
  intro e
  have h := en s
  rw [e,add_eq_right] at h
  have rest : v s = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by positivity))
  have eq : Shared.Path m U (fun _ => b) (fun _ => 0) := by
    exact ⟨fun t => hasDerivAt_const _ _, fun t => by simpa [db] using hasDerivAt_const t (0:ℝ)⟩
  have shift : Shared.Path m U (fun r => x (s+r)) (fun r => v (s+r)) := by
    constructor
    · intro r
      exact ((p.dx _).comp r ((hasDerivAt_id' r).const_add s)).congr_deriv (by simp)
    · intro r
      exact ((p.dv _).comp r ((hasDerivAt_id' r).const_add s)).congr_deriv (by simp)
  have he := (shift.unique cu eq (by simp [e]) (by simp [rest])).1
  apply lt.ne
  simpa using congrFun he (-s)

lemma climb (p : Shared.Path m U x v) (cu : ContDiff ℝ 2 U) (hm : 0 < m)
    (db : deriv U b = 0) (x0 : x 0 = a) (lt : a < b) (v0 : 0 < v 0)
    (low : ∀ z ∈ Ico a b, U z < U b)
    (en : ∀ t, m/2*v t^2 + U (x t) = U b) :
    ∀ t ≥ 0, x t ∈ Ico a b ∧ 0 < v t := by
  have ne := miss p cu db (x0.trans_lt lt) hm en
  let S := {t : ℝ | x t ∈ Icc a b ∧ 0 ≤ v t}
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (p.dx t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (p.dv t).continuousAt
  have cl : IsClosed S := (isClosed_Icc.preimage cx).inter (isClosed_Ici.preimage cv)
  have start : 0 ∈ S := ⟨by rw [x0]; exact left_mem_Icc.mpr lt.le,v0.le⟩
  have strict (s : ℝ) (hs : s ∈ S) : x s ∈ Ico a b ∧ 0 < v s := by
    have mem : x s ∈ Ico a b := ⟨hs.1.1,lt_of_le_of_ne hs.1.2 (ne s)⟩
    refine ⟨mem,lt_of_le_of_ne hs.2 ?_⟩
    intro hv
    have e := en s
    rw [← hv] at e
    simp at e
    exact (low _ mem).ne e
  intro t ht
  apply strict
  refine (cl.inter (isClosed_Icc (a := 0) (b := t))).Icc_subset_of_forall_mem_nhdsWithin
    start ?_ (right_mem_Icc.mpr ht)
  intro s hs
  obtain ⟨mem,pos⟩ := strict s hs.1
  have d := (hasDerivAt_iff_tendsto_slope_left_right.mp (p.dx s)).2
  filter_upwards [d.eventually (lt_mem_nhds pos),self_mem_nhdsWithin,
    ((cx.continuousAt (x := s)).continuousWithinAt (s := Ioi s)).eventually (gt_mem_nhds mem.2),
    ((cv.continuousAt (x := s)).continuousWithinAt (s := Ioi s)).eventually (lt_mem_nhds pos)]
    with r dr hr xr vr
  rw [slope_def_field] at dr
  have h : 0 < x r - x s := (div_pos_iff_of_pos_right (sub_pos.mpr hr)).mp dr
  exact ⟨⟨mem.1.trans (sub_pos.mp h).le,le_of_lt xr⟩,le_of_lt vr⟩

lemma summit_limit (p : Shared.Path m U x v) (cu : ContDiff ℝ 2 U) (hm : 0 < m)
    (low : ∀ z ∈ Ico a b, U z < U b)
    (en : ∀ t, m/2*v t^2 + U (x t) = U b)
    (grow : ∀ t ≥ 0, x t ∈ Ico a b ∧ 0 < v t) (mono : StrictMonoOn x (Ici 0)) :
    Tendsto x atTop (𝓝 b) := by
  let y := fun t : ℝ => x (max t 0)
  have hy : Monotone y := fun s t h =>
    mono.monotoneOn (mem_Ici.mpr (le_max_right s 0)) (mem_Ici.mpr (le_max_right t 0)) (max_le_max h le_rfl)
  have bd : BddAbove (range y) :=
    ⟨b,forall_mem_range.mpr fun t => (grow _ (le_max_right t 0)).1.2.le⟩
  let c := ⨆ t, y t
  have lim : Tendsto x atTop (𝓝 c) := by
    refine (tendsto_atTop_ciSup hy bd).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [y,max_eq_left ht]
  have ca : a ≤ c := le_of_tendsto_of_tendsto tendsto_const_nhds lim
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (grow t ht).1.1)
  have cb : c ≤ b := le_of_tendsto_of_tendsto lim tendsto_const_nhds
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (grow t ht).1.2.le)
  rcases cb.eq_or_lt with rfl|lt
  · exact lim
  let d := √(2/m*(U b-U c))
  have hd : 0 < d := sqrt_pos.mpr (mul_pos (by positivity) (sub_pos.mpr (low c ⟨ca,lt⟩)))
  have vel : Tendsto v atTop (𝓝 d) := by
    refine (((((cu.continuous.tendsto c).comp lim).const_sub (U b)).const_mul (2/m)).sqrt).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    change √(2/m*(U b-U (x t))) = v t
    rw [← en t,add_sub_cancel_right,show 2/m*(m/2*v t^2) = v t^2 by field_simp, sqrt_sq (grow t ht).2.le]
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((vel.eventually (lt_mem_nhds (half_lt_self hd))).and
    (eventually_ge_atTop (0:ℝ)))
  have dx : Differentiable ℝ x := fun t => (p.dx t).differentiableAt
  have line := (convex_Ici s).mul_sub_le_image_sub_of_le_deriv dx.continuous.continuousOn
    dx.differentiableOn (C := d/2)
    (fun t ht => by rw [(p.dx t).deriv]; exact le_of_lt (hs t (interior_subset ht)).1)
  obtain ⟨t,ht,ht'⟩ := exists_gt (max s (s+(b-x s)/(d/2))) |>.imp fun _ h => max_lt_iff.mp h
  have large := (div_lt_iff₀ (half_pos hd)).mp (lt_sub_iff_add_lt'.mpr ht')
  have small := line s self_mem_Ici t (mem_Ici.mpr ht.le) ht.le
  exfalso
  nlinarith [(grow t (hs t ht.le).2).1.2]

theorem summit {J : Set ℝ} {V : ℝ → ℝ} (hm : 0 < m)
    (op : IsOpen J) (co : Convex ℝ J) (sm : ContDiffOn ℝ 2 V J)
    (ha : a ∈ J) (hb : b ∈ J) (db : deriv V b = 0)
    (lt : a < b) (low : ∀ s ∈ Ico a b, V s < V b) :
    ∃ x v : ℝ → ℝ, x 0 = a ∧ v 0 = √(2/m*(V b-V a)) ∧
      (∀ t ≥ 0, HasDerivAt x (v t) t ∧ HasDerivAt v (-deriv V (x t)/m) t) ∧
      (∀ t ≥ 0, x t ∈ Ico a b ∧ 0 < v t) ∧
      (∃ C : ℝ, ∀ t ≥ 0, |v t| ≤ C) ∧
      StrictMonoOn x (Ici 0) ∧ Tendsto x atTop (𝓝 b) ∧
      ∀ (I : Set ℝ) (y u : ℝ → ℝ), Convex ℝ I → 0 ∈ I → I ⊆ Ici 0 →
        MapsTo y I J → y 0 = a → u 0 = √(2/m*(V b-V a)) →
        (∀ t ∈ I, HasDerivWithinAt y (u t) I t) →
        (∀ t ∈ I, HasDerivWithinAt u (-deriv V (y t)/m) I t) →
        EqOn x y I ∧ EqOn v u I := by
  obtain ⟨U,cu,bound,agree⟩ := cutoff op co ha hb lt sm
  have ea := (agree a (left_mem_Icc.mpr lt.le)).eq_of_nhds
  have eb := agree b (right_mem_Icc.mpr lt.le)
  have du : deriv U b = 0 := eb.deriv_eq.trans db
  have lo : ∀ z ∈ Ico a b, U z < U b := by
    intro z hz
    rw [(agree z (Ico_subset_Icc_self hz)).eq_of_nhds,eb.eq_of_nhds]
    exact low _ hz
  obtain ⟨x,v,p,x0,v0⟩ := Shared.global hm cu bound a (√(2/m*(V b-V a)))
  have pos : 0 < 2/m*(V b-V a) := mul_pos (by positivity)
    (sub_pos.mpr (low a (left_mem_Ico.mpr lt)))
  have en (t : ℝ) : m/2*v t^2 + U (x t) = U b := by
    rw [p.energy hm cu t,x0,v0,ea,eb.eq_of_nhds,sq_sqrt pos.le]
    field_simp
    ring
  have grow := climb p cu hm du x0 lt (v0.symm ▸ sqrt_pos.mpr pos) lo en
  have mono : StrictMonoOn x (Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun t _ => (p.dx t).continuousAt.continuousWithinAt)
    (fun t _ => (p.dx t).hasDerivWithinAt) (fun t ht => (grow t (interior_subset ht)).2)
  have motion (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt x (v t) t ∧ HasDerivAt v (-deriv V (x t)/m) t := by
    rw [← (agree _ (Ico_subset_Icc_self (grow t ht).1)).deriv_eq]
    exact ⟨p.dx t,p.dv t⟩
  refine ⟨x,v,x0,v0,motion,grow,?_,mono,summit_limit p cu hm lo en grow mono,?_⟩
  · obtain ⟨M,lower⟩ := bound
    refine ⟨√(2/m*(U b+M)),fun t _ => le_sqrt_of_sq_le ?_⟩
    rw [sq_abs,div_mul_eq_mul_div,le_div_iff₀ hm]
    linarith [en t,lower (x t)]
  · intro I y u dom zero sub loc y0 u0 dy du'
    have inside : MapsTo x I J := fun t ht =>
      co.ordConnected.out ha hb (Ico_subset_Icc_self (grow t (sub ht)).1)
    exact Shared.unique op sm dom zero inside loc
      (fun t ht => (motion t (sub ht)).1.hasDerivWithinAt)
      (fun t ht => (motion t (sub ht)).2.hasDerivWithinAt)
      dy du' (x0.trans y0.symm) (v0.trans u0.symm)

end Arche.Lessons.Astra.PhysForce1.Summit
