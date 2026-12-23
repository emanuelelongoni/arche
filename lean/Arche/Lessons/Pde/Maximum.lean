import Mathlib
import Arche.Lessons.Pde.MeanValue
open MeasureTheory Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Pde.Maximum
open Arche.Lessons.Pde.MeanValue
variable {n : ℕ} {U : Set (E n)} {u : E n → ℝ}
variable [Nonempty (Fin n)]
lemma plateau (op : IsOpen U) (hu : Harm U u) {x : E n} (hx : x ∈ U)
    (mx : IsMaxOn u U x) : ∀ᶠ z in 𝓝 x, u z = u x := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  obtain ⟨R,hR,incl,f,cf,eq,hf⟩ := localize op hu hr sub
  let t := r
  have pt : 0 < t := hr
  have pr := hr.trans hR
  have inside {t : ℝ} (ht : t ∈ ball 0 R) {y : E n} (hy : y ∈ B n) :
      x+t • y ∈ ball x R := by
    have a : ‖t‖ < R := by simpa using ht
    have b : ‖y‖ < 1 := by simpa [B] using hy
    simpa [dist_eq_norm,norm_smul] using (mul_le_of_le_one_right (norm_nonneg t) b.le).trans_lt a
  have ht : t ∈ ball (0:ℝ) R := by simpa [abs_of_pos pt]
  have a := fixedMean f cf x hf pt hR
  let g := fun y : E n => f x - f (x+t • y)
  have c := cf.continuous
  have cg : Continuous g := by unfold g; fun_prop
  have nn : 0 ≤ᵐ[volume.restrict (B n)] g := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    unfold g
    rw [eq (mem_ball_self pr),eq (inside ht hy)]
    exact sub_nonneg.mpr (mx (incl (inside ht hy)))
  have zero : (∫ y in B n, g y) = 0 := by
    unfold g
    rw [integral_sub (intB continuous_const) (intB (by fun_prop)),sub_eq_zero]
    simpa [t] using a.symm
  have van (y : E n) (hy : y ∈ B n) : g y = 0 := by
    by_contra ne
    have pos := (setIntegral_pos_iff_support_of_nonneg_ae nn (intB cg)).mpr
      ((cg.isOpen_support.inter isOpen_ball).measure_pos volume ⟨y,ne,hy⟩)
    exact pos.ne' zero
  have ct : Continuous (fun z : E n => t⁻¹ • (z-x)) := by fun_prop
  filter_upwards [ct.continuousAt.eventually (isOpen_ball.mem_nhds
    (show t⁻¹ • (x-x) ∈ B n by simp [B])),isOpen_ball.mem_nhds (mem_ball_self pr : x ∈ ball x R)]
    with z hz hz'
  rw [← eq hz',← eq (mem_ball_self pr)]
  simpa [g,smul_inv_smul₀ pt.ne'] using (sub_eq_zero.mp (van _ hz)).symm

/-- ana.pde.maximum.proof, step 1. Propagate equality over the component,
then pass to its closure and a point of the boundary. -/
theorem elliptic (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (cu : ContinuousOn u (closure U)) (hu : Harm U u) :
    (∃ z ∈ frontier U, IsMaxOn u (closure U) z) ∧
    (IsConnected U → ∀ x ∈ U, IsMaxOn u (closure U) x → ∀ y ∈ closure U, u y = u x) := by
  have prop (x) (hx : x ∈ U) (mx : IsMaxOn u (closure U) x)
      (V : Set (E n)) (sub : V ⊆ U) (hv : x ∈ V) (con : IsPreconnected V) :
      ∀ y ∈ closure V, u y = u x := by
    let A := U ∩ u ⁻¹' {u x}
    let C := closure U ∩ u ⁻¹' {u x}
    have cl : IsClosed C := cu.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
    have oa : IsOpen A := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      have ez : u z = u x := hz.2
      have mz : IsMaxOn u U z := fun y hy => (mx (subset_closure hy)).trans_eq ez.symm
      filter_upwards [op.mem_nhds hz.1,plateau op hu hz.1 mz] with y hy ey
      exact ⟨hy,ey.trans ez⟩
    have ac : A ⊆ C := fun _ h => ⟨subset_closure h.1,h.2⟩
    have va : V ⊆ A := con.subset_left_of_subset_union oa cl.isOpen_compl
      (disjoint_left.mpr fun _ h k => k (ac h))
      (fun z hz => or_iff_not_imp_right.mpr fun h => ⟨sub hz,(not_not.mp h : z ∈ C).2⟩)
      ⟨x,hv,hx,rfl⟩
    exact fun _ hy => (closure_minimal (va.trans ac) cl hy).2
  refine ⟨?_,fun h x hx mx => prop x hx mx U Subset.rfl hx h.isPreconnected⟩
  obtain ⟨x,hx,mx⟩ := bd.isCompact_closure.exists_isMaxOn ne.closure cu
  by_cases a : x ∈ U
  · let V := connectedComponentIn U x
    have sub : V ⊆ U := connectedComponentIn_subset _ _
    have hv : x ∈ V := mem_connectedComponentIn a
    have nv : V ≠ univ := by
      intro h
      have k := bd.subset sub
      rw [h] at k
      obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp k
      obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
      have l := hC ((C+1) • e i) (mem_univ _)
      simp [norm_smul,e] at l
      linarith [le_abs_self (C+1)]
    obtain ⟨y,hy⟩ := nonempty_frontier_iff.mpr (And.intro (show V.Nonempty from ⟨x,hv⟩) nv)
    have ey := prop x a mx V sub hv isPreconnected_connectedComponentIn y hy.1
    refine ⟨y,⟨closure_mono sub hy.1,?_⟩,fun z hz => (mx hz).trans_eq ey.symm⟩
    intro iy
    obtain ⟨r,hr,incl⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp iy)
    obtain ⟨z,hv',hz⟩ := Metric.mem_closure_iff.mp hy.1 r hr
    apply hy.2
    apply mem_interior_iff_mem_nhds.mpr
    change connectedComponentIn U x ∈ 𝓝 y
    rw [connectedComponentIn_eq hv']
    exact mem_of_superset (ball_mem_nhds y hr)
      ((convex_ball y r).isPreconnected.subset_connectedComponentIn (mem_ball.mpr ((dist_comm z y).trans_lt hz)) incl)
  exact ⟨x,⟨hx,fun h => a (interior_subset h)⟩,mx⟩

omit [Nonempty (Fin n)] in
lemma second {f g : ℝ → ℝ} {a : ℝ} (mx : IsLocalMax f 0)
    (df : ∀ᶠ s in 𝓝 0, HasDerivAt f (g s) s) (dg : HasDerivAt g a 0) : a ≤ 0 := by
  by_contra! h
  have z := mx.hasDerivAt_eq_zero df.self_of_nhds
  have pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s := by
    filter_upwards [dg.tendsto_slope_zero_right.eventually (lt_mem_nhds h),
      self_mem_nhdsWithin] with s hs ps
    simp [z,mul_pos_iff_of_pos_left
      (inv_pos.mpr (show 0 < s from ps))] at hs
    exact hs
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp
    (df.and ((show ∀ᶠ s in 𝓝 (0:ℝ), f s ≤ f 0 from mx).and
      (eventually_nhdsWithin_iff.mp pos)))
  have ok (s : ℝ) (hs : s ∈ Icc 0 (r/2)) := hR
    (show s ∈ ball (0:ℝ) r by simp [abs_of_nonneg hs.1]; linarith [hs.2])
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g (half_pos hr)
    (fun s hs => (ok s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (ok s (Ioo_subset_Icc_self hs)).1)
  exact ((ok c (Ioo_subset_Icc_self hc)).2.2 hc.1).not_ge (he.trans_le
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (ok _ (right_mem_Icc.mpr (half_pos hr).le)).2.1) (by linarith)))

def Q (U : Set (E n)) (T : ℝ) := closure U ×ˢ Icc 0 T
def P (U : Set (E n)) (T : ℝ) := Q U T ∩ {p | p.2 = 0 ∨ p.1 ∈ frontier U}

/-- Only the pure spatial derivatives are needed. At each point specify the first
derivatives along the coordinate lines near zero and their derivatives at zero. -/
def Heat (U : Set (E n)) (T : ℝ) (v : E n × ℝ → ℝ) :=
  ∀ x ∈ U, ∀ t ∈ Ioc 0 T, ∃ d : Fin n → ℝ,
    (∀ i, ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 0, HasDerivAt
      (fun r => v (x+r • e i,t)) (g s) s) ∧ HasDerivAt g (d i) 0) ∧
    HasDerivWithinAt (fun s => v (x,s)) (∑ i, d i) (Iio t) t

variable {T : ℝ} {v : E n × ℝ → ℝ}
omit [Nonempty (Fin n)] in
/-- ana.pde.maximum.proof, step 2. Perturb by minus epsilon times time and
use left slopes even at the terminal time. -/
theorem parabolic (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (ht : 0 < T) (cv : ContinuousOn v (Q U T)) (hv : Heat U T v) :
    ∃ p ∈ P U T, IsMaxOn v (Q U T) p := by
  obtain ⟨z,hz⟩ := ne
  have k : IsCompact (Q U T) := bd.isCompact_closure.prod isCompact_Icc
  have kp : IsCompact (P U T) := k.inter_right
    ((isClosed_eq continuous_snd continuous_const).union (isClosed_frontier.preimage continuous_fst))
  have np : (P U T).Nonempty := ⟨(z,0),⟨subset_closure hz,le_rfl,ht.le⟩,Or.inl rfl⟩
  obtain ⟨p,hp,mp⟩ := kp.exists_isMaxOn np (cv.mono inter_subset_left)
  refine ⟨p,hp,fun q hq => ?_⟩
  have bound (ε : ℝ) (he : 0 < ε) : v q ≤ v p + ε*T := by
    let w := fun a : E n × ℝ => v a - ε*a.2
    obtain ⟨⟨x,t⟩,h,m⟩ := k.exists_isMaxOn ⟨p,hp.1⟩
      (show ContinuousOn w (Q U T) by unfold w; fun_prop)
    have b : (x,t) ∈ P U T := by
      refine ⟨h,?_⟩
      change t = 0 ∨ x ∈ frontier U
      by_contra! bad
      have pt : 0 < t := lt_of_le_of_ne h.2.1 (Ne.symm bad.1)
      have a : x ∈ U := interior_subset (not_not.mp fun hn => bad.2 ⟨h.1,hn⟩)
      obtain ⟨d,hd,dt⟩ := hv x a t ⟨pt,h.2.2⟩
      have time : 0 ≤ (∑ i, d i) - ε := by
        have der : HasDerivWithinAt (fun s => w (x,s)) ((∑ i, d i)-ε) (Iio t) t := by
          have lin : HasDerivAt (fun s : ℝ => ε*s) ε t := by
            simpa using (hasDerivAt_id' t).const_mul ε
          exact dt.sub lin.hasDerivWithinAt
        apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Iio t)).mp der)
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds pt)] with s hs ps
        rw [slope_def_field]
        exact div_nonneg_of_nonpos (sub_nonpos.mpr (m (show (x,s) ∈ Q U T from
          ⟨h.1,le_of_lt ps,(le_of_lt hs).trans h.2.2⟩))) (sub_nonpos.mpr (le_of_lt hs))
      have space : ∑ i, d i ≤ 0 := by
        apply Finset.sum_nonpos
        intro i _
        obtain ⟨g,dg,dd⟩ := hd i
        refine second ?_ dg dd
        have ct : Continuous (fun r : ℝ => x+r • e i) := by fun_prop
        have ax : x+(0:ℝ) • e i ∈ U := by simpa
        filter_upwards [ct.continuousAt.eventually (op.mem_nhds ax)] with s hs
        have l : w (x+s • e i,t) ≤ w (x,t) := m ⟨subset_closure hs,h.2⟩
        simpa [w] using l
      linarith
    have l : w q ≤ w (x,t) := m hq
    have r : v (x,t) ≤ v p := mp b
    unfold w at l
    dsimp only at l
    nlinarith [show 0 ≤ t from h.2.1,show q.2 ≤ T from hq.2.2]
  have lim : Tendsto (fun ε : ℝ => v p + ε*T) (𝓝[>] 0) (𝓝 (v p)) := by
    simpa using (tendsto_const_nhds (x := v p)).add
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const T)
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ε he => bound ε he)

omit [Nonempty (Fin n)] in
lemma harmSub {f g : E n → ℝ} (hf : Harm U f) (hg : Harm U g) (op : IsOpen U) :
    Harm U (f-g) := by
  intro x hx
  refine ⟨(hf x hx).1.sub (hg x hx).1,?_⟩
  have eq (i : Fin n) : D (f-g) i =ᶠ[𝓝 x] D f i - D g i := by
    filter_upwards [op.mem_nhds hx] with y hy
    unfold D
    rw [fderiv_sub ((hf y hy).1.differentiableAt (by decide))
      ((hg y hy).1.differentiableAt (by decide))]
    rfl
  have step (i : Fin n) : D (D (f-g) i) i x = D (D f i) i x - D (D g i) i x := by
    have d {a : E n → ℝ} (ha : Harm U a) : DifferentiableAt ℝ (D a i) x :=
      ((ha x hx).1.fderiv_right (m := 1) (by decide) |>.clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    change fderiv ℝ (D (f-g) i) x (e i) = _
    rw [(eq i).fderiv_eq,fderiv_sub (d hf) (d hg)]
    rfl
  simp_rw [step,Finset.sum_sub_distrib,(hf x hx).2,(hg x hx).2,sub_self]

omit [Nonempty (Fin n)] in
lemma heatSub {f g : E n × ℝ → ℝ} (hf : Heat U T f) (hg : Heat U T g) :
    Heat U T (f-g) := by
  intro x hx t ht
  obtain ⟨a,da,ta⟩ := hf x hx t ht
  obtain ⟨b,db,tb⟩ := hg x hx t ht
  refine ⟨fun i => a i - b i,fun i => ?_,?_⟩
  · obtain ⟨p,hp,dp⟩ := da i
    obtain ⟨q,hq,dq⟩ := db i
    refine ⟨p-q,?_,dp.sub dq⟩
    filter_upwards [hp,hq] with s h k
    exact h.sub k
  rw [Finset.sum_sub_distrib]
  exact ta.sub tb

/-- ana.pde.maximum.proof, uniqueness by applying either maximum principle
to both differences. -/
theorem uniqueness (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty) :
    (∀ f g, ContinuousOn f (closure U) → ContinuousOn g (closure U) →
      Harm U f → Harm U g → EqOn f g (frontier U) → EqOn f g (closure U)) ∧
    (∀ T, 0 < T → ∀ f g, ContinuousOn f (Q U T) → ContinuousOn g (Q U T) →
      Heat U T f → Heat U T g → EqOn f g (P U T) → EqOn f g (Q U T)) := by
  have cmp {X : Type} {S A : Set X} {f g : X → ℝ} (eq : EqOn f g A)
      (ex : ∃ p ∈ A, IsMaxOn (f-g) S p) {x} (hx : x ∈ S) : f x ≤ g x := by
    obtain ⟨p,hp,m⟩ := ex
    exact sub_nonpos.mp ((m hx).trans_eq (sub_eq_zero.mpr (eq hp)))
  constructor
  · intro f g cf cg hf hg eq x hx
    exact le_antisymm (cmp eq (elliptic op bd ne (cf.sub cg) (harmSub hf hg op)).1 hx)
      (cmp eq.symm (elliptic op bd ne (cg.sub cf) (harmSub hg hf op)).1 hx)
  intro t ht f g cf cg hf hg eq x hx
  exact le_antisymm (cmp eq (parabolic op bd ne ht (cf.sub cg) (heatSub hf hg)) hx)
    (cmp eq.symm (parabolic op bd ne ht (cg.sub cf) (heatSub hg hf)) hx)

/-- The classical hypotheses. The first partial along each coordinate line is
specified near its base point. All mixed partials are continuous, and time is
differentiated from the left at the top face. -/
def ClassicalHeat (U : Set (E n)) (T : ℝ) (v : E n × ℝ → ℝ) :=
  ∃ (d : Fin n → E n × ℝ → ℝ) (dd : Fin n → Fin n → E n × ℝ → ℝ)
    (dt : E n × ℝ → ℝ),
    ContinuousOn dt (U ×ˢ Ioc 0 T) ∧ (∀ i j, ContinuousOn (dd i j) (U ×ˢ Ioc 0 T)) ∧
    ∀ x ∈ U, ∀ t ∈ Ioc 0 T,
      (∀ i, ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun r => v (x+r • e i,t)) (d i (x+s • e i,t)) s) ∧
      (∀ i j, HasDerivAt (fun r : ℝ => d i (x+r • e j,t)) (dd i j (x,t)) 0) ∧
      (if t = T then HasDerivWithinAt (fun r => v (x,r)) (dt (x,t)) (Iio t) t
        else HasDerivAt (fun r => v (x,r)) (dt (x,t)) t) ∧
      dt (x,t) = ∑ i, dd i i (x,t)

omit [Nonempty (Fin n)] in
lemma weaken (h : ClassicalHeat U T v) : Heat U T v := by
  obtain ⟨d,dd,dt,_,_,h⟩ := h
  intro x hx t ht
  obtain ⟨a,b,c,l⟩ := h x hx t ht
  refine ⟨fun i => dd i i (x,t),fun i => ⟨fun r => d i (x+r • e i,t),a i,b i i⟩,?_⟩
  rw [← l]
  split_ifs at c
  · exact c
  exact c.hasDerivWithinAt

/-- ana.pde.maximum.proof. Both maxima and both uniqueness assertions for the stated data. -/
theorem principles (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty) :
    (∀ f, ContinuousOn f (closure U) → Harm U f →
      (∃ z ∈ frontier U, IsMaxOn f (closure U) z) ∧
      (IsConnected U → ∀ x ∈ U, IsMaxOn f (closure U) x → ∀ y ∈ closure U, f y = f x)) ∧
    (∀ T, 0 < T → ∀ f, ContinuousOn f (Q U T) → ClassicalHeat U T f →
      ∃ p ∈ P U T, IsMaxOn f (Q U T) p) ∧
    (∀ f g, ContinuousOn f (closure U) → ContinuousOn g (closure U) →
      Harm U f → Harm U g → EqOn f g (frontier U) → EqOn f g (closure U)) ∧
    (∀ T, 0 < T → ∀ f g, ContinuousOn f (Q U T) → ContinuousOn g (Q U T) →
      ClassicalHeat U T f → ClassicalHeat U T g → EqOn f g (P U T) → EqOn f g (Q U T)) :=
  ⟨fun _ => elliptic op bd ne,
    fun _ ht _ cf hf => parabolic op bd ne ht cf (weaken hf),
    (uniqueness op bd ne).1,
    fun t ht f g cf cg hf hg => (uniqueness op bd ne).2 t ht f g cf cg (weaken hf) (weaken hg)⟩

end Arche.Lessons.Pde.Maximum
