import Arche.Lessons.Astra.PhysForce1.Energy
import Arche.Lessons.Mechanics.Global

open Real Set Filter Metric Arche.Lessons.Mechanics
open scoped Topology
noncomputable section
namespace Arche.Lessons.Astra.PhysForce1.Shared

variable {a b m w : ℝ} {J : Set ℝ} {V : ℝ → ℝ}

/-- Cut off outside a neighbourhood of the two relevant endpoints. -/
lemma cutoff (op : IsOpen J) (co : Convex ℝ J) (ca : a ∈ J) (cb : b ∈ J)
    (lt : a < b) (smooth : ContDiffOn ℝ 2 V J) :
    ∃ U : ℝ → ℝ, ContDiff ℝ 2 U ∧ (∃ M, ∀ x, -M ≤ U x) ∧
      ∀ x ∈ Icc a b, U =ᶠ[𝓝 x] V := by
  obtain ⟨l,_,⟨hl,ha⟩,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds ca)
  obtain ⟨l,hl',hl⟩ := exists_between hl
  have lJ := H (show l ∈ Ioo _ _ from ⟨hl',hl.trans ha⟩)
  obtain ⟨_,r,⟨hb,hr⟩,G⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds cb)
  obtain ⟨r,hr,hr'⟩ := exists_between hr
  have rJ := G (show r ∈ Ioo _ _ from ⟨hb.trans hr,hr'⟩)
  let c := (a+b)/2
  let δ := min (a-l) (r-b)
  have pd : 0 < δ := lt_min (by linarith) (by linarith)
  let B : ContDiffBump c := ⟨(b-a)/2+δ/2,(b-a)/2+δ,by linarith,by linarith⟩
  let U := fun x => B x * V x
  have inside : closedBall c B.rOut ⊆ J := by
    intro x hx
    rw [mem_closedBall,Real.dist_eq,abs_le] at hx
    change -((b-a)/2+δ) ≤ x-(a+b)/2 ∧ x-(a+b)/2 ≤ (b-a)/2+δ at hx
    exact co.ordConnected.out lJ rJ (show x ∈ Icc l r from
      ⟨by linarith [show δ ≤ a-l from min_le_left _ _],
       by linarith [show δ ≤ r-b from min_le_right _ _]⟩)
  have cd : ContDiff ℝ 2 U := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ closedBall c B.rOut
    · exact B.contDiffAt.mul (smooth.contDiffAt (op.mem_nhds (inside h)))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with z hz
      have hh : B.rOut ≤ dist z c := le_of_not_ge (fun e => hz (mem_closedBall.mpr e))
      simp [U,B.zero_of_le_dist hh]
  obtain ⟨M,hM⟩ := (isCompact_closedBall c B.rOut).exists_bound_of_continuousOn cd.continuous.continuousOn
  refine ⟨U,cd,⟨|M|,fun x => ?_⟩,?_⟩
  · by_cases h : x ∈ closedBall c B.rOut
    · exact (abs_le.mp (le_trans (hM x h) (le_abs_self M))).1
    · simp [U,B.zero_of_le_dist (le_of_not_ge (fun e => h (mem_closedBall.mpr e)))]
  · rintro x ⟨h,k⟩
    have mem : x ∈ ball c B.rIn := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      change -((b-a)/2+δ/2) < x-(a+b)/2 ∧ x-(a+b)/2 < (b-a)/2+δ/2
      constructor <;> linarith
    filter_upwards [B.eventuallyEq_one_of_mem_ball mem] with z hz
    simp [U,hz]


structure Path (m : ℝ) (U x v : ℝ → ℝ) : Prop where
  dx : ∀ t, HasDerivAt x (v t) t
  dv : ∀ t, HasDerivAt v (-deriv U (x t)/m) t

variable {U x v : ℝ → ℝ}

def field (m : ℝ) (U : ℝ → ℝ) (p : ℝ × ℝ) := (p.2,-deriv U p.1/m)

lemma smooth_field (m : ℝ) (h : ContDiff ℝ 2 U) : ContDiff ℝ 1 (field m U) := by
  have d : ContDiff ℝ 1 (deriv U) := h.deriv'
  unfold field
  fun_prop

lemma Path.energy (h : Path m U x v) (hm : 0 < m) (cu : ContDiff ℝ 2 U) (t : ℝ) :
    m/2*v t^2 + U (x t) = m/2*v 0^2 + U (x 0) :=
  Energy.conserved convex_univ hm (fun s _ => (h.dx s).hasDerivWithinAt)
    (fun s _ => (h.dv s).hasDerivWithinAt) (mapsTo_univ _ _)
    (fun s _ => ((cu.differentiable (by decide)) s).hasDerivAt.hasDerivWithinAt)
    (mem_univ t) (mem_univ 0)

lemma Path.unique (h : Path m U x v) (cu : ContDiff ℝ 2 U) {y u : ℝ → ℝ}
    (k : Path m U y u) (x0 : x 0 = y 0) (v0 : v 0 = u 0) : x = y ∧ v = u := by
  have e := Global.unique_global (smooth_field m cu)
    (y := fun t => (y t,u t)) (z := fun t => (x t,v t))
    (fun t => (k.dx t).prodMk (k.dv t)) (fun t => (h.dx t).prodMk (h.dv t)) (by simp [x0,v0])
  exact ⟨funext fun t => congrArg Prod.fst (congrFun e t),
    funext fun t => congrArg Prod.snd (congrFun e t)⟩

lemma global (hm : 0 < m) (cu : ContDiff ℝ 2 U) (bound : ∃ M, ∀ x, -M ≤ U x) (a w : ℝ) :
    ∃ x v, Path m U x v ∧ x 0 = a ∧ v 0 = w := by
  obtain ⟨M,lo⟩ := bound
  let L := √(2/m*(m/2*w^2+U a+M))
  obtain ⟨y,y0,hy⟩ := Global.exists_global (x := (a,w)) (smooth_field m cu) fun T => by
    refine ⟨max (L*T+|a|) L, fun τ hτ z z0 hz => ?_⟩
    obtain ⟨σ,hs,d⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ s ∈ Icc 0 τ,
        HasDerivWithinAt z (σ • field m U (z s)) (Icc 0 τ) s := by
      rcases hz with hz | hz
      · exact ⟨1,abs_one,fun s h => by simpa using (hz s h).2⟩
      · exact ⟨-1,by simp,fun s h => by simpa using (hz s h).2⟩
    have dx : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s => (z s).1) (σ*(z s).2) (Icc 0 τ) s :=
      fun s h => (d s h).fst
    have dv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s => (z s).2)
        (σ*(-deriv U (z s).1/m)) (Icc 0 τ) s := fun s h => (d s h).snd
    have h0 := left_mem_Icc.mpr hτ.1
    have speed (s) (h : s ∈ Icc 0 τ) : |(z s).2| ≤ L := by
      have e := Energy.constant (f := fun t => m/2*(z t).2^2 + U (z t).1) (convex_Icc 0 τ)
        (fun t ht => by
          refine ((((dv t ht).pow 2).const_mul (m/2)).add
            (((cu.differentiable (by decide)) _).hasDerivAt.comp_hasDerivWithinAt t
              (dx t ht))).congr_deriv ?_
          field_simp
          ring) h h0
      simp only [z0] at e
      apply le_sqrt_of_sq_le
      rw [sq_abs,div_mul_eq_mul_div,le_div_iff₀ hm]
      linarith [lo (z s).1]
    have place := (convex_Icc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L) dx
      (fun s h => by rw [norm_mul,norm_eq_abs,hs,one_mul]; exact speed s h) h0
      (right_mem_Icc.mpr hτ.1)
    simp only [z0,sub_zero,norm_eq_abs,abs_of_nonneg hτ.1] at place
    refine max_le_max ?_ (speed τ (right_mem_Icc.mpr hτ.1))
    have aux := (abs_sub_abs_le_abs_sub (z τ).1 a).trans place
    change |(z τ).1| ≤ _
    linarith [mul_le_mul_of_nonneg_left hτ.2 (show 0 ≤ L by unfold L; positivity)]
  exact ⟨fun t => (y t).1,fun t => (y t).2,⟨fun t => (hy t).fst,fun t => (hy t).snd⟩,
    by simp [y0],by simp [y0]⟩


/-- Uniqueness for the original field on the actual open state interval. -/
lemma unique {I : Set ℝ} (op : IsOpen J) (smooth : ContDiffOn ℝ 2 V J)
    (dom : Convex ℝ I) (zero : 0 ∈ I) {y u : ℝ → ℝ}
    (loc : MapsTo x I J) (loc' : MapsTo y I J)
    (dx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (dv : ∀ t ∈ I, HasDerivWithinAt v (-deriv V (x t)/m) I t)
    (dy : ∀ t ∈ I, HasDerivWithinAt y (u t) I t)
    (du : ∀ t ∈ I, HasDerivWithinAt u (-deriv V (y t)/m) I t)
    (init : x 0 = y 0) (vel : v 0 = u 0) :
    EqOn x y I ∧ EqOn v u I := by
  let Ω : Set (ℝ × ℝ) := Prod.fst ⁻¹' J
  have ho : IsOpen Ω := op.preimage continuous_fst
  have cd : ContDiffOn ℝ 1 (field m V) Ω := by
    have d : ContDiffOn ℝ 1 (deriv V) J := smooth.deriv_of_isOpen op (by decide)
    exact contDiff_snd.contDiffOn.prodMk
      ((d.comp contDiff_fst.contDiffOn (fun _ h => h)).neg.div_const m)
  have e (t) (ht : t ∈ I) : (x t,v t) = (y t,u t) := by
    have sub := dom.ordConnected.uIcc_subset zero ht
    exact FlowMap.unique_path (t := t) (y := fun r => (y r,u r)) (z := fun r => (x r,v r))
      ho cd (fun s h => ⟨loc' (sub h), ((dy _ (sub h)).prodMk (du _ (sub h))).mono sub⟩)
      (fun s h => ⟨loc (sub h), ((dx _ (sub h)).prodMk (dv _ (sub h))).mono sub⟩)
      (by simp [init,vel])
  exact ⟨fun _ h => congrArg Prod.fst (e _ h),fun _ h => congrArg Prod.snd (e _ h)⟩

end Arche.Lessons.Astra.PhysForce1.Shared
