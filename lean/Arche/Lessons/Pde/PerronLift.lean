import Mathlib
import Arche.Lessons.Pde.Shared
import Arche.Lessons.Pde.Harnack

/-! ana.pde.perron.proof, Steps 1 and 2: averages over spheres, subharmonic
functions, the harmonic lift in a ball, and increasing limits. -/

open MeasureTheory Metric Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Pde.PerronLift
open Arche.Lessons.Pde.MeanValue Arche.Lessons.Pde.Shared
open Arche.Lessons.Pde.PoissonBall (area areaPos areaEq)
variable {n : ℕ} {U : Set (E n)} {u v w V W : E n → ℝ} {x a : E n} {r R : ℝ}

/-- The average over the sphere around `x` with the radius `r`. -/
def mean (v : E n → ℝ) (x : E n) (r : ℝ) := (area n)⁻¹ * surface (fun y => v (x+y)) r

/-- Continuous on the closure and at most the average over each small sphere. -/
structure Sub (U : Set (E n)) (v : E n → ℝ) : Prop where
  cont : ContinuousOn v (closure U)
  le : ∀ x ∈ U, ∀ᶠ r in 𝓝[>] 0, v x ≤ mean v x r

/-! ### Averages over spheres -/

lemma onSphere (hr : 0 ≤ r) (θ : S n) : x + r • θ.val ∈ sphere x r := by
  simp [norm_smul,abs_of_nonneg hr]

lemma sphereC (hr : 0 ≤ r) (cv : ContinuousOn v (sphere x r)) :
    Continuous (fun θ : S n => v (x + r • θ.val)) :=
  cv.comp_continuous (by fun_prop) (onSphere hr)

lemma sphereI (hr : 0 ≤ r) (cv : ContinuousOn v (sphere x r)) :
    Integrable (fun θ : S n => v (x + r • θ.val)) (σ n) :=
  (sphereC hr cv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma meanMul (c : ℝ) (v : E n → ℝ) (x : E n) (r : ℝ) :
    mean (fun z => c * v z) x r = c * mean v x r := by
  unfold mean surface
  rw [integral_const_mul]
  ring

lemma meanSub (hr : 0 ≤ r) (cv : ContinuousOn v (sphere x r)) (cw : ContinuousOn w (sphere x r)) :
    mean (fun z => v z - w z) x r = mean v x r - mean w x r := by
  unfold mean surface
  rw [integral_sub (sphereI hr cv) (sphereI hr cw),mul_sub]

lemma near (op : IsOpen U) (hx : x ∈ U) : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ closedBall x r ⊆ U := by
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with r pr hr
  exact ⟨pr,(closedBall_subset_closedBall (le_of_lt hr)).trans sub⟩

lemma restr (cv : ContinuousOn v (closure U)) (sub : closedBall x r ⊆ U) :
    ContinuousOn v (sphere x r) :=
  cv.mono ((sphere_subset_closedBall.trans sub).trans subset_closure)

variable [Nonempty (Fin n)]

lemma meanConst (c : ℝ) (x : E n) (r : ℝ) : mean (fun _ => c) x r = c := by
  unfold mean surface
  rw [integral_const,areaEq,smul_eq_mul,inv_mul_cancel_left₀ areaPos.ne']

lemma meanMono (hr : 0 ≤ r) (cv : ContinuousOn v (sphere x r)) (cw : ContinuousOn w (sphere x r))
    (le : ∀ z ∈ sphere x r, v z ≤ w z) : mean v x r ≤ mean w x r :=
  mul_le_mul_of_nonneg_left (integral_mono (sphereI hr cv) (sphereI hr cw)
    fun θ => le _ (onSphere hr θ)) (inv_nonneg.mpr areaPos.le)

/-- A harmonic function is equal to its averages. -/
lemma meanHarm (op : IsOpen U) (hu : Harm U u) (hr : 0 < r) (sub : closedBall x r ⊆ U) :
    mean u x r = u x := by
  unfold mean
  rw [(means op hu hr sub).2]
  exact inv_mul_cancel_left₀ areaPos.ne' _

lemma harmonicSub (op : IsOpen U) (cu : ContinuousOn u (closure U)) (hu : Harm U u) : Sub U u :=
  ⟨cu,fun _ hx => (near op hx).mono fun _ h => (meanHarm op hu h.1 h.2).ge⟩

lemma constSub (c : ℝ) : Sub U (fun _ => c) :=
  ⟨continuousOn_const,fun _ _ => Eventually.of_forall fun _ => (meanConst c _ _).ge⟩

/-- ana.pde.perron.proof, Step 1, second claim. -/
lemma maxSub (op : IsOpen U) (hv : Sub U v) (hw : Sub U w) :
    Sub U (fun z => max (v z) (w z)) := by
  have c : ContinuousOn (fun z => max (v z) (w z)) (closure U) := hv.cont.sup hw.cont
  refine ⟨c,fun x hx => ?_⟩
  filter_upwards [near op hx,hv.le x hx,hw.le x hx] with r h a b
  exact max_le
    (a.trans (meanMono h.1.le (restr hv.cont h.2) (restr c h.2) fun _ _ => le_max_left _ _))
    (b.trans (meanMono h.1.le (restr hw.cont h.2) (restr c h.2) fun _ _ => le_max_right _ _))

/-- ana.pde.perron.proof, Step 1, first claim. Take a point of the maximum with
the largest first coordinate. -/
theorem maximum (op : IsOpen U) (bd : Bornology.IsBounded U) (hv : Sub U v) {m : ℝ}
    (hm : ∀ z ∈ frontier U, v z ≤ m) : ∀ z ∈ closure U, v z ≤ m := by
  by_contra! h
  obtain ⟨y,hy,ly⟩ := h
  obtain ⟨p,hp,mp⟩ := bd.isCompact_closure.exists_isMaxOn ⟨y,hy⟩ hv.cont
  have big : m < v p := ly.trans_le (mp hy)
  let A := closure U ∩ v ⁻¹' {v p}
  have kA : IsCompact A := bd.isCompact_closure.of_isClosed_subset
    (hv.cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) inter_subset_left
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  obtain ⟨q,hq,mq⟩ := kA.exists_isMaxOn ⟨p,hp,rfl⟩
    (show ContinuousOn (fun z : E n => z i) A by fun_prop)
  have eq : v q = v p := hq.2
  have qU : q ∈ U := by
    by_contra a
    exact (hm q ⟨hq.1,fun b => a (interior_subset b)⟩).not_gt (eq ▸ big)
  obtain ⟨r,⟨pr,sub⟩,le⟩ := ((near op qU).and (hv.le q qU)).exists
  let f := fun θ : S n => v p - v (q + r • θ.val)
  have cq := restr hv.cont sub
  have cf : Continuous f := continuous_const.sub (sphereC pr.le cq)
  have nn : 0 ≤ f := fun θ => sub_nonneg.mpr
    (mp (subset_closure (sub (sphere_subset_closedBall (onSphere pr.le θ)))))
  have small : (area n)⁻¹ * ∫ θ, f θ ∂σ n ≤ 0 := by
    have a := meanSub (v := fun _ => v p) pr.le continuousOn_const cq
    rw [meanConst] at a
    change mean (fun z => v p - v z) q r ≤ 0
    rw [a]
    linarith
  let θ : S n := ⟨e i,by simp [S,e]⟩
  have z : f θ = 0 := by
    by_contra ne
    have pos := integral_pos_of_integrable_nonneg_ne_zero (μ := σ n) cf
      (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) nn ne
    exact (mul_pos (inv_pos.mpr areaPos) pos).not_ge small
  have l : q + r • e i ∈ A := ⟨subset_closure (sub (sphere_subset_closedBall (onSphere pr.le θ))),
    (sub_eq_zero.mp z).symm⟩
  have b : (q + r • e i) i ≤ q i := mq l
  simp [e] at b
  linarith

/-! ### The harmonic lift -/

/-- `V` is `v_B` for the ball `B` around `a` with the radius `R`. -/
structure Lift (U : Set (E n)) (a : E n) (R : ℝ) (v V : E n → ℝ) : Prop where
  cont : ContinuousOn V (closure U)
  harm : Harm (ball a R) V
  off : ∀ x ∉ ball a R, V x = v x

omit [Nonempty (Fin n)] in
/-- Poisson's formula after a shift and a change of scale. -/
lemma solveBall (hn : 2 ≤ n) (hR : 0 < R) (cv : ContinuousOn v (sphere a R)) :
    ∃ f : E n → ℝ, ContinuousOn f (closedBall a R) ∧ Harm (ball a R) f ∧
      EqOn f v (sphere a R) := by
  obtain ⟨f,cf,hf,bf,_⟩ := PoissonBall.poisson hn (fun θ : S n => v (a + R • θ.val))
    (sphereC hR.le cv)
  let T := fun y : E n => -(R⁻¹ • a) + R⁻¹ • y
  have nT (y) : ‖T y‖ = R⁻¹ * dist y a := by
    rw [show T y = R⁻¹ • (y-a) by simp only [T,smul_sub]; abel,norm_smul,dist_eq_norm,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  refine ⟨fun y => f (T y),cf.comp (by unfold T; fun_prop) fun y hy => ?_,
    harmAffine hf _ _ fun y hy => ?_,fun y hy => ?_⟩
  · rw [mem_closedBall_zero_iff,nT,inv_mul_le_iff₀ hR,mul_one]
    exact hy
  · change T y ∈ ball 0 1
    rw [mem_ball_zero_iff,nT,inv_mul_lt_iff₀ hR,mul_one]
    exact hy
  have h : ‖T y‖ = 1 := by rw [nT,mem_sphere.mp hy,inv_mul_cancel₀ hR.ne']
  refine (bf ⟨T y,by simp [S,h]⟩).trans ?_
  change v (a + R • T y) = v y
  congr 1
  simp [T,smul_inv_smul₀ hR.ne']

omit [Nonempty (Fin n)] in
lemma liftExists (hn : 2 ≤ n) (cv : ContinuousOn v (closure U)) (hR : 0 < R)
    (sub : closedBall a R ⊆ U) : ∃ V, Lift U a R v V := by
  classical
  obtain ⟨f,cf,hf,bf⟩ := solveBall hn hR (restr cv sub)
  let V := (ball a R).piecewise f v
  have on : EqOn V f (closedBall a R) := by
    intro x hx
    by_cases h : x ∈ ball a R
    · exact piecewise_eq_of_mem _ _ _ h
    exact (piecewise_eq_of_notMem _ _ _ h).trans
      (bf (le_antisymm (mem_closedBall.mp hx) (not_lt.mp h))).symm
  have off (x) (h : x ∉ ball a R) : V x = v x := piecewise_eq_of_notMem _ _ _ h
  refine ⟨V,?_,harmCongr isOpen_ball hf (on.mono ball_subset_closedBall),off⟩
  have c := (cf.congr on).union_of_isClosed
    ((cv.mono (sdiff_subset (t := ball a R))).congr fun x hx => off x hx.2)
    isClosed_closedBall (isClosed_closure.sdiff isOpen_ball)
  exact c.mono fun x hx => or_iff_not_imp_left.mpr fun h =>
    ⟨hx,fun b => h (ball_subset_closedBall b)⟩

/-- Comparison in the ball from the first claim. -/
lemma compare (hR : 0 < R) (hv : Sub (ball a R) v) (hV : Harm (ball a R) V)
    (cV : ContinuousOn V (closedBall a R)) (le : ∀ x ∈ sphere a R, v x ≤ V x) :
    ∀ x ∈ closedBall a R, v x ≤ V x := by
  have cl := closure_ball a hR.ne'
  have s : Sub (ball a R) (fun z => v z - V z) := by
    have cV' : ContinuousOn V (closure (ball a R)) := by rwa [cl]
    refine ⟨hv.cont.sub cV',fun x hx => ?_⟩
    filter_upwards [near isOpen_ball hx,hv.le x hx] with r h l
    rw [meanSub h.1.le (restr hv.cont h.2) (restr cV' h.2),meanHarm isOpen_ball hV h.1 h.2]
    linarith
  have m := maximum isOpen_ball isBounded_ball s (m := 0) (by
    rw [frontier_ball a hR.ne']
    exact fun x hx => sub_nonpos.mpr (le x hx))
  rw [cl] at m
  exact fun x hx => sub_nonpos.mp (m x hx)

omit [Nonempty (Fin n)] in
lemma Sub.mono (hv : Sub U v) {V : Set (E n)} (h : V ⊆ U) : Sub V v :=
  ⟨hv.cont.mono (closure_mono h),fun x hx => hv.le x (h hx)⟩

omit [Nonempty (Fin n)] in
lemma offSphere (hx : x ∈ sphere a R) : x ∉ ball a R := by
  simp [mem_sphere.mp hx]

/-- ana.pde.perron.proof, Step 1. `v ≤ v_B`. -/
lemma Lift.above (hV : Lift U a R v V) (hv : Sub U v) (hR : 0 < R) (sub : closedBall a R ⊆ U)
    (x : E n) : v x ≤ V x := by
  by_cases h : x ∈ ball a R
  · exact compare hR (hv.mono (ball_subset_closedBall.trans sub)) hV.harm
      (hV.cont.mono (sub.trans subset_closure)) (fun y hy => (hV.off y (offSphere hy)).ge) x
      (ball_subset_closedBall h)
  exact (hV.off x h).ge

/-- ana.pde.perron.proof, Step 1. `v_B` is subharmonic. -/
lemma Lift.sub (hV : Lift U a R v V) (op : IsOpen U) (hv : Sub U v) (hR : 0 < R)
    (sub : closedBall a R ⊆ U) : Sub U V := by
  refine ⟨hV.cont,fun x hx => ?_⟩
  by_cases h : x ∈ ball a R
  · exact (near isOpen_ball h).mono fun _ h => (meanHarm isOpen_ball hV.harm h.1 h.2).ge
  filter_upwards [near op hx,hv.le x hx] with r k l
  rw [hV.off x h]
  exact l.trans (meanMono k.1.le (restr hv.cont k.2) (restr hV.cont k.2)
    fun z _ => hV.above hv hR sub z)

/-- ana.pde.perron.proof, Step 1. The lift preserves order. -/
lemma Lift.mono (hV : Lift U a R v V) (hW : Lift U a R w W) (hR : 0 < R)
    (sub : closedBall a R ⊆ U) (le : ∀ x ∈ closure U, v x ≤ w x) :
    ∀ x ∈ closure U, V x ≤ W x := by
  intro x hx
  have cc := sub.trans (subset_closure (s := U))
  by_cases h : x ∈ ball a R
  · refine compare hR (harmonicSub isOpen_ball ?_ hV.harm) hW.harm (hW.cont.mono cc)
      (fun y hy => ?_) x (ball_subset_closedBall h)
    · rw [closure_ball a hR.ne']
      exact hV.cont.mono cc
    rw [hV.off y (offSphere hy),hW.off y (offSphere hy)]
    exact le y (cc (sphere_subset_closedBall hy))
  rw [hV.off x h,hW.off x h]
  exact le x hx

/-! ### Increasing limits -/

omit [Nonempty (Fin n)] in
/-- Harnack's inequality with one constant on a smaller closed ball. -/
lemma harnackBall (hn : 2 ≤ n) {s : ℝ} (hs : s < R) : ∃ C : ℝ, ∀ f : E n → ℝ,
    Harm (ball a R) f → (∀ z ∈ ball a R, 0 ≤ f z) → ∀ x ∈ closedBall a s, f x ≤ C * f a := by
  refine ⟨R^(n-2)*(R+s)/(R-s)^(n-1),fun f hf pf x hx => ?_⟩
  have d : dist x a ≤ s := hx
  have p : 0 < R := (dist_nonneg.trans d).trans_lt hs
  have q : 0 < R-s := sub_pos.mpr hs
  refine ((Harnack.harnack hn).1 a R f hf pf x (d.trans_lt hs)).2.trans
    (mul_le_mul_of_nonneg_right ?_ (pf a (mem_ball_self p)))
  have z := dist_nonneg (x := x) (y := a)
  have s0 := z.trans d
  gcongr

omit [Nonempty (Fin n)] in
/-- ana.pde.perron.proof, Step 2. A bounded increasing sequence of harmonic
functions in a ball has a harmonic limit. -/
theorem increasing (hn : 2 ≤ n) (hR : 0 < R) {h : ℕ → E n → ℝ} (hh : ∀ k, Harm (ball a R) (h k))
    (mono : ∀ x ∈ ball a R, Monotone fun k => h k x) {M : ℝ}
    (bound : ∀ x ∈ ball a R, ∀ k, h k x ≤ M) :
    ∃ H : E n → ℝ, Harm (ball a R) H ∧ ∀ x ∈ ball a R, Tendsto (fun k => h k x) atTop (𝓝 (H x)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let H := fun x => ⨆ k, h k x
  have lim (x) (hx : x ∈ ball a R) : Tendsto (fun k => h k x) atTop (𝓝 (H x)) :=
    tendsto_atTop_ciSup (mono x hx) ⟨M,by rintro _ ⟨k,rfl⟩; exact bound x hx k⟩
  have ca := mem_ball_self (x := a) hR
  have ch (k) : ContinuousOn (h k) (ball a R) :=
    fun x hx => (hh k x hx).1.continuousAt.continuousWithinAt
  have uni {s : ℝ} (hs : s < R) : TendstoUniformlyOn h H atTop (closedBall a s) := by
    obtain ⟨C,hC⟩ := harnackBall (a := a) hn hs
    have inc : closedBall a s ⊆ ball a R := closedBall_subset_ball hs
    have est (k) (x) (hx : x ∈ closedBall a s) : H x - h k x ≤ C * (H a - h k a) := by
      refine le_of_tendsto_of_tendsto ((lim x (inc hx)).sub_const _)
        (((lim a ca).sub_const _).const_mul C) ?_
      filter_upwards [eventually_ge_atTop k] with l hl
      exact hC _ (Maximum.harmSub (hh l) (hh k) isOpen_ball)
        (fun z hz => sub_nonneg.mpr (mono z hz hl)) x hx
    have z : Tendsto (fun k => C * (H a - h k a)) atTop (𝓝 0) := by
      simpa using ((lim a ca).const_sub (H a)).const_mul C
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε pe
    filter_upwards [z.eventually (gt_mem_nhds pe)] with k hk x hx
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((mono x (inc hx)).ge_of_tendsto (lim x (inc hx)) k))]
    exact (est k x hx).trans_lt hk
  have cH : ContinuousOn H (ball a R) := by
    intro x hx
    obtain ⟨s,xs,sR⟩ := exists_between (mem_ball.mp hx)
    have c := (uni sR).continuousOn (Eventually.of_forall fun k =>
      (ch k).mono (closedBall_subset_ball sR)).frequently
    exact (c.continuousAt (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr xs))
      ball_subset_closedBall)).continuousWithinAt
  refine ⟨H,(converse isOpen_ball cH fun x t pt sub => ?_).2,lim⟩
  have cx : x ∈ ball a R := sub (mem_closedBall_self pt.le)
  have int (k) : IntegrableOn (h k) (ball x t) := (((ch k).mono sub).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have left : Tendsto (fun k => ∫ y in ball x t, h k y) atTop (𝓝 (∫ y in ball x t, H y)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => |h 0 y| + |M|)
      (fun k => (int k).aestronglyMeasurable) ((int 0).abs.add (integrableOn_const measure_ball_lt_top.ne))
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have i := sub (ball_subset_closedBall hy)
      have l : h 0 y ≤ h k y := mono y i (Nat.zero_le k)
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [neg_abs_le (h 0 y),le_abs_self M,abs_nonneg M,abs_nonneg (h 0 y),bound y i k]
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact lim y (sub (ball_subset_closedBall hy))
  refine tendsto_nhds_unique left ?_
  simp_rw [fun k => (means isOpen_ball (hh k) pt sub).1]
  exact ((lim x cx).const_mul _).const_mul _

end Arche.Lessons.Pde.PerronLift
