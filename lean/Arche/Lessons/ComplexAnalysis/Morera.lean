import Mathlib

open Set Filter Metric Function Complex Real
open scoped Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.ComplexAnalysis.Morera

open scoped ContDiff
variable {U : Set ℂ} {f : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {a b : ℂ} {r : ℝ}

def L := StrongDual.smulRightL ℂ ℂ ℂ 1
def edge (f : ℂ → ℂ) (a b : ℂ) := curveIntegral (L ∘ f) (Path.segment a b)

-- Quantify over all convex subsets, equivalently over the hulls of triples.
def Triangles (f : ℂ → ℂ) (U : Set ℂ) :=
  ∀ V ⊆ U, Convex ℝ V → ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
    edge f x y + edge f y z = edge f x z

private lemma onDisc (cf : ContinuousOn f (ball a r)) (ha : a ∈ ball a r)
    (tri : ∀ x ∈ ball a r, ∀ y ∈ ball a r, ∀ z ∈ ball a r,
      edge f x y + edge f y z = edge f x z) : DifferentiableOn ℂ f (ball a r) := by
  let G := edge f a
  have prim (z) (hz : z ∈ ball a r) : HasDerivAt G (f z) z := by
    have d : HasFDerivAt (edge f z) (L (f z)) z := by
      apply HasFDerivAt.curveIntegral_segment_source' («ω» := L ∘ f)
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact L.continuous.continuousAt.comp (cf.continuousAt (isOpen_ball.mem_nhds hy))
    have dg : HasFDerivAt G (L (f z)) z := by
      apply (d.const_add (G z)).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (tri a ha z hz y hy).symm
    exact dg
  have hol : DifferentiableOn ℂ G (ball a r) :=
    fun z hz => (prim z hz).differentiableAt.differentiableWithinAt
  exact (hol.deriv isOpen_ball).congr fun z hz => (prim z hz).deriv.symm

/-- ana.complex.morera.proof (a). Integrate from each disc centre to obtain a primitive. -/
theorem morera (o : IsOpen U) (cf : ContinuousOn f U) (tri : Triangles f U) :
    DifferentiableOn ℂ f U := by
  intro z hz
  obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp o z hz
  have h := onDisc (cf.mono sub) (mem_ball_self hs) (tri _ sub (convex_ball _ _))
  exact (h.differentiableAt (ball_mem_nhds _ hs)).differentiableWithinAt

private lemma triangleIntegral (df : DifferentiableOn ℂ f (ball a r))
    {x y z : ℂ} (hx : x ∈ ball a r) (hy : y ∈ ball a r) (hz : z ∈ ball a r) :
    edge f x y + edge f y z = edge f x z := by
  refine (convex_ball a r).curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
    («ω» := L ∘ f) (fun w hw =>
      (L.hasFDerivAt.comp_hasDerivWithinAt w (df w hw).hasDerivWithinAt).restrictScalars ℝ)
    ?_ hx hy hz
  · intro w hw u _ v _
    simp [L,mul_left_comm]

private lemma integrable (cf : ContinuousOn f U) (cv : Convex ℝ U) (ha : a ∈ U) (hb : b ∈ U) :
    CurveIntegrable (L ∘ f) (Path.segment a b) := by
  rw [curveIntegrable_segment]
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht => ?_
  have h := L.continuous.comp_continuousOn cf
  refine ((h _ (cv.segment_subset ha hb (lineMap_mem_segment ℝ a b ht))).eval_const _).comp
    AffineMap.lineMap_continuous.continuousWithinAt ?_
  rw [mapsTo_iff_image_subset, ← segment_eq_image_lineMap]
  exact cv.segment_subset ha hb

private lemma edgeLimit (cv : Convex ℝ U) (cf : ContinuousOn f U) (cn : ∀ n, ContinuousOn (F n) U)
    (lim : TendstoUniformlyOn F f atTop U) (ha : a ∈ U) (hb : b ∈ U) :
    Tendsto (fun n => edge (F n) a b) atTop (𝓝 (edge f a b)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let C := ‖L‖ * ‖b-a‖
  have pos : 0 < C+1 := by unfold C; positivity
  let δ := ε/(C+1)
  have pd : 0 < δ := div_pos he pos
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim δ pd] with n hn
  rw [dist_comm,dist_eq_norm,edge,edge,← curveIntegral_sub
    (integrable cf cv ha hb) (integrable (cn n) cv ha hb)]
  refine (norm_curveIntegral_segment_le (C := ‖L‖*δ) ?_).trans_lt ?_
  · intro z hz
    change ‖L (f z) - L (F n z)‖ ≤ _
    rw [← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact (hn z (cv.segment_subset ha hb hz)).le) (norm_nonneg _))
  · calc
      _ = δ*C := by unfold C; ring
      _ < δ*(C+1) := by nlinarith
      _ = ε := div_mul_cancel₀ _ pos.ne'

def DiscLimit (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (U : Set ℂ) :=
  ∀ a r, 0 ≤ r → closedBall a r ⊆ U → TendstoUniformlyOn F f atTop (closedBall a r)

private lemma limitHol (o : IsOpen U) (df : ∀ n, DifferentiableOn ℂ (F n) U)
    (lim : DiscLimit F f U) : DifferentiableOn ℂ f U := by
  intro a ha
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds ha)
  have incl := ball_subset_closedBall.trans sub
  have l := (lim a s hs.le sub).mono ball_subset_closedBall
  have cn := fun n => (df n).continuousOn.mono incl
  have cf := l.continuousOn (Eventually.of_forall cn).frequently
  have d : DifferentiableOn ℂ f (ball a s) := by
    apply onDisc cf (mem_ball_self hs)
    intro x hx y hy z hz
    have t := fun {u v} (hu : u ∈ ball a s) (hv : v ∈ ball a s) =>
      edgeLimit (convex_ball _ _) cf cn l hu hv
    exact tendsto_nhds_unique (((t hx hy).add (t hy hz)).congr'
      (.of_forall fun n => triangleIntegral ((df n).mono incl) hx hy hz)) (t hx hz)
  exact (d.differentiableAt (ball_mem_nhds _ hs)).differentiableWithinAt

/-- ana.complex.morera.proof (b). Pass triangle integrals to the limit, then use Cauchy estimates. -/
theorem uniformLimit (o : IsOpen U) (df : ∀ n, DifferentiableOn ℂ (F n) U)
    (lim : DiscLimit F f U) : DifferentiableOn ℂ f U ∧
    DiscLimit (fun n => deriv (F n)) (deriv f) U := by
  have d := limitHol o df lim
  refine ⟨d,fun a r hr sub => Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_⟩
  obtain ⟨δ,hd,big⟩ := (isCompact_closedBall a r).exists_cthickening_subset_open o sub
  have l : TendstoUniformlyOn F f atTop (cthickening δ (closedBall a r)) := by
    rw [cthickening_closedBall hd.le hr] at big ⊢
    exact lim _ _ (by positivity) big
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp l (ε/2*δ) (by positivity)] with n hn
  intro z hz
  have inc := closedBall_subset_cthickening hz δ
  have mem := o.mem_nhds (sub hz)
  rw [dist_eq_norm,← deriv_sub (d.differentiableAt mem) ((df n).differentiableAt mem)]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    ((d.sub (df n)).diffContOnCl_ball (inc.trans big)) (C := ε/2*δ) ?_).trans_lt ?_
  · intro w hw
    simpa [dist_eq_norm] using (hn w (inc (sphere_subset_closedBall hw))).le
  · rw [mul_div_cancel_right₀ _ hd.ne']
    exact half_lt_self he

def smooth (n : ℕ) (x : ℝ) := √(x^2 + (1/((n:ℝ)+1))^2)

/-- ana.complex.false-real-limit.witness. Positive indices are enumerated by n+1. -/
theorem corner : (∀ n, ContDiff ℝ ∞ (smooth n)) ∧
    (∀ n x, |x| ≤ smooth n x ∧ smooth n x ≤ |x|+1/((n:ℝ)+1)) ∧
    TendstoUniformly smooth abs atTop ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  have bounds (n : ℕ) (x : ℝ) : |x| ≤ smooth n x ∧ smooth n x ≤ |x|+1/((n:ℝ)+1) := by
    unfold smooth
    constructor
    · exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
    · apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity,by nlinarith [sq_abs x,show 0 ≤ |x| *(1/((n:ℝ)+1)) by positivity]⟩
  refine ⟨fun n => ?_,bounds,Metric.tendstoUniformly_iff.mpr ?_,not_differentiableAt_abs_zero⟩
  · unfold smooth
    exact ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => by dsimp; positivity)
  intro ε he
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds he)] with n hn
  intro x
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (bounds n x).1)]
  exact (sub_le_iff_le_add'.mpr (bounds n x).2).trans_lt hn

/-- ana.complex.morera.proof. Triangle criterion and convergence on closed discs. -/
theorem moreraAndLimits (o : IsOpen U) :
    (ContinuousOn f U → Triangles f U → DifferentiableOn ℂ f U) ∧
    (∀ F : ℕ → ℂ → ℂ, (∀ n, DifferentiableOn ℂ (F n) U) → DiscLimit F f U →
      DifferentiableOn ℂ f U ∧ DiscLimit (fun n => deriv (F n)) (deriv f) U) :=
  ⟨morera o,fun _ => uniformLimit o⟩

