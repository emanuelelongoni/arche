import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Thick
import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.TestDisc
import Arche.Lessons.Pde.Maximum

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Compare
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal
open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
open Arche.Lessons.Pde.MeanValue
open Arche.Lessons.Potential.Subharmonic
variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1 Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Kernel
open Arche.Lessons.Pde.Maximum

variable {u w : X → ℝ} {D c ε : ℝ}

lemma harm_cont (h : Harm U u) : ContinuousOn u U :=
  fun _ hx => (h _ hx).1.continuousAt.continuousWithinAt

lemma sub_compare [IsFiniteMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ)
    (o : IsOpen U) (hu : Harm U u) (p : 0 < ε) (c M : ℝ) :
    Sub U (fun x => ((u x - ε*(pot M μ x - c) : ℝ) : EReal)) := by
  have ct : ContinuousOn (fun x => u x - ε*(pot M μ x - c)) U :=
    (harm_cont hu).sub (continuousOn_const.mul ((pot_cont hK hμ M).continuousOn.sub continuousOn_const))
  apply (subReal ct).mpr
  intro x hx
  obtain ⟨ρ,pρ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hx)
  refine ⟨ρ,pρ,h,fun r hr hr' => ?_⟩
  have s := (closedBall_subset_closedBall hr'.le).trans h
  have := nbProb x hr
  have i := nbIntegrable hr
    (((harm_cont hu).mono s).integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
      ball_subset_closedBall)
  have j := int_car (isCompact_closedBall x r) (ae_closed x r) (pot_cont hK hμ M)
  have l : Integrable (fun y => ε*(pot M μ y-c)) (nb x r) := (j.sub (integrable_const c)).const_mul ε
  rw [integral_sub i l, integral_const_mul,
    integral_sub j (integrable_const _), nbHarm o hu hr s,integral_const,probReal_univ,one_smul]
  linarith [mul_le_mul_of_nonneg_left (mean_pot hK hμ M hr x) p.le]

lemma low [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ)
    (hr : 0 < r) (s : K ⊆ ball a r) (b : -Real.log (2*r) ≤ M)
    (hx : x ∈ closedBall a r) : -Real.log (2*r) ≤ pot M μ x := by
  calc
    _ = ∫ _y, -Real.log (2*r) ∂μ := by simp
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) (int_tr hK hμ _ _)
      filter_upwards [carried hμ] with z hz
      have u := mem_ball.mp (s hz)
      refine tr_lower (by positivity) ?_ b
      linarith [dist_triangle_right x (C.symm z) a, mem_closedBall.mp hx]

lemma away [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : OnSet (car K) μ)
    (p : 0 < D) (s : ∀ y ∈ K, D ≤ dist x y) (M : ℝ) : pot M μ x ≤ -Real.log D := by
  calc
    _ ≤ ∫ _z, -Real.log D ∂μ := by
      apply integral_mono_ae (int_tr hK hμ _ _) (integrable_const _)
      filter_upwards [carried hμ] with z hz
      rw [tr_eq,neg_le_neg_iff]
      exact Real.log_le_log p ((s _ hz).trans (le_max_left _ _))
    _ = _ := by simp

/-- A continuous truncation suffices for comparison. An arbitrarily small
positive multiple dominates the prescribed bound on an open set around K,
and is small at x with a constant independent of the thickening. -/
theorem barrier (hK : IsCompact K) (ne : K.Nonempty) (z : capacityOf K = 0)
    (s : K ⊆ ball a r) (hr : 0 < r) (hx : x ∉ K) (B : ℝ) :
    ∃ L : ℝ, ∀ ε > (0:ℝ), ∃ g : X → ℝ, Continuous g ∧
      (∀ y ∈ closedBall a r, 0 ≤ g y) ∧ (∀ y ∈ K, B < g y) ∧ g x ≤ ε*L ∧
      (∀ f, Harm (ball a r \ K) f →
        Sub (ball a r \ K) (fun y => ((f y - g y : ℝ) : EReal))) := by
  obtain ⟨D,pD,f⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hK.isClosed.isOpen_compl.mem_nhds hx)
  let c := -Real.log (2*r)
  refine ⟨-Real.log D-c,fun ε p => ?_⟩
  have far : K ⊆ (closedBall x D)ᶜ := fun _ h h' => f h' h
  obtain ⟨n,hv,sub,t⟩ := ((Thick.high hK ne z (c+B/ε)).and
    ((Thick.eventually_sub hK isOpen_ball s).and
    (Thick.eventually_sub hK isClosed_closedBall.isOpen_compl far))).exists
  have ck : IsCompact (Thick.thick K n) := hK.cthickening
  have nk := ne.mono ((Thick.inside K n).trans interior_subset)
  obtain ⟨μ,pμ,hμ,e⟩ := attained (car_comp ck) (car_ne nk)
  let v := (V (car (Thick.thick K n))).toReal
  have ev : V (car (Thick.thick K n)) = (v:EReal) :=
    (EReal.coe_toReal ((capPos (car_comp ck) (car_ne nk)).mp (Thick.large hK ne n))
      (VnotBot (car_comp ck) (car_ne nk))).symm
  rw [ev,EReal.coe_lt_coe_iff] at hv
  obtain ⟨N,hN⟩ := TestDisc.all_at_once ck hμ ev (e.trans ev) hv hK (Thick.inside K n)
  let M := max N c
  refine ⟨fun y => ε*(pot M μ y-c),continuous_const.mul
    ((pot_cont ck hμ M).sub continuous_const),fun y hy => mul_nonneg p.le
    (sub_nonneg.mpr (low ck hμ hr sub (le_max_right _ _) hy)),?_,?_,?_⟩
  · intro y hy
    have h := (hN y hy).trans_le (pot_mono ck hμ (le_max_left N c) y)
    change B < ε * (pot M μ y - c)
    rw [mul_comm,← div_lt_iff₀ p]
    exact lt_sub_iff_add_lt'.mpr h
  · apply mul_le_mul_of_nonneg_left _ p.le
    have d : ∀ y ∈ Thick.thick K n, D ≤ dist x y := by
      intro y hy
      rw [dist_comm]
      exact le_of_not_ge fun le => t hy (mem_closedBall.mpr le)
    linarith [away ck hμ pD d M]
  · exact fun _ h => sub_compare ck hμ (isOpen_ball.sdiff hK.isClosed) h p c M

theorem compare (hK : IsCompact K) (ne : K.Nonempty) (z : capacityOf K = 0)
    (s : K ⊆ ball a r) (hr : 0 < r)
    (hu : Harm (ball a r \ K) u) (cu : ContinuousOn u (closedBall a r \ K))
    (top : ∀ y ∈ ball a r \ K, u y ≤ D) (eq : ∀ y ∈ sphere a r, u y = 0)
    (hx : x ∈ ball a r \ K) : u x ≤ 0 := by
  let W := ball a r \ K
  have o : IsOpen W := isOpen_ball.sdiff hK.isClosed
  have sub : W ⊆ closedBall a r \ K := fun _ h => ⟨ball_subset_closedBall h.1,h.2⟩
  obtain ⟨L,hL⟩ := barrier hK ne z s hr hx.2 D
  have lim : Tendsto (fun ε : ℝ => ε*L) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const L
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε p
  obtain ⟨g,cg,lo,hi,b,su⟩ := hL ε p
  have border : MaximumPrinciple.Border W (fun y => ((u y - g y : ℝ) : EReal)) 0 := by
    intro y hy δ pd
    by_cases h : y ∈ K
    · refine ⟨{v | D < g v},(isOpen_lt continuous_const cg).mem_nhds (hi y h),?_⟩
      intro t ht
      rw [EReal.coe_le_coe_iff]
      linarith [top t ht.1,show D < g t from ht.2]
    · have hcl := closure_minimal (sub.trans sdiff_subset) isClosed_closedBall hy.1
      have on : y ∈ sphere a r := by
        apply mem_sphere.mpr
        exact le_antisymm (mem_closedBall.mp hcl) (le_of_not_gt fun lt =>
          hy.2 (o.interior_eq.symm ▸ (show y ∈ W from ⟨mem_ball.mpr lt,h⟩)))
      have e : ∀ᶠ t in 𝓝[closedBall a r \ K] y, u t < δ :=
        (cu y ⟨hcl,h⟩).eventually (gt_mem_nhds (by rw [eq y on]; exact pd))
      obtain ⟨V,hV,d⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e
      refine ⟨V,hV,fun t ht => ?_⟩
      rw [EReal.coe_le_coe_iff]
      have lu : u t < δ := d ⟨ht.2,sub ht.1⟩
      linarith [lo t (sub ht.1).1]
  have ok := MaximumPrinciple.partB o (isBounded_ball.subset sdiff_subset) (su u hu) border x hx
  rw [EReal.coe_le_coe_iff] at ok
  exact (sub_nonpos.mp ok).trans b

lemma ball_bound (hr : 0 < r) (cw : ContinuousOn w (closedBall a r))
    (hw : Harm (ball a r) w) (b : ∀ y ∈ sphere a r, w y ≤ D) :
    ∀ y ∈ closedBall a r, w y ≤ D := by
  rw [← closure_ball a hr.ne'] at cw ⊢
  obtain ⟨z,hz,h⟩ := (elliptic isOpen_ball isBounded_ball
    ⟨a,mem_ball_self hr⟩ cw hw).1
  exact fun _ hy => (h hy).trans (b z (frontier_ball_subset_sphere hz))

/-- The extension in one disc. On the outer circle the solution agrees
with the data, and the two comparisons force agreement inside. -/
theorem one_disc (hK : IsCompact K) (ne : K.Nonempty) (z : capacityOf K = 0)
    (s : K ⊆ ball a r) (hr : 0 < r)
    (hu : Harm (ball a r \ K) u) (cu : ContinuousOn u (closedBall a r \ K))
    (b : ∀ y ∈ closedBall a r \ K, |u y| ≤ D) :
    ∃ w, Harm (ball a r) w ∧ EqOn w u (ball a r \ K) := by
  have circ : sphere a r ⊆ closedBall a r \ K := fun y hy =>
    ⟨sphere_subset_closedBall hy,fun h => (mem_ball.mp (s h)).ne (mem_sphere.mp hy)⟩
  obtain ⟨w,cw,hw,eq,_⟩ := Ball.dirichlet (by decide) a hr (cu.mono circ)
  have bd (y) (hy : y ∈ sphere a r) : |w y| ≤ D := (eq hy).symm ▸ b _ (circ hy)
  have lo : ∀ y ∈ closedBall a r, -w y ≤ D := ball_bound hr cw.neg
    (Ball.harmNeg isOpen_ball hw) (fun y hy => (neg_le_abs _).trans (bd y hy))
  have hi := ball_bound hr cw hw (D := D) (fun y hy => (le_abs_self _).trans (bd y hy))
  have op := isOpen_ball (x := a) (ε := r) |>.sdiff hK.isClosed
  have wh := Ball.harmMono hw (sdiff_subset (t := K))
  have wc : ContinuousOn w (closedBall a r \ K) := cw.mono sdiff_subset
  refine ⟨w,hw,fun x hx => le_antisymm ?_ ?_⟩
  · apply sub_nonpos.mp
    apply compare hK ne z s hr (harmSub wh hu op) (wc.sub cu) (D := D+D) _ _ hx
    · intro y hy
      rw [Pi.sub_apply]
      linarith [hi y (ball_subset_closedBall hy.1),
        (abs_le.mp (b y ⟨ball_subset_closedBall hy.1,hy.2⟩)).1]
    · intro y hy; exact sub_eq_zero.mpr (eq hy)
  · apply sub_nonpos.mp
    apply compare hK ne z s hr (harmSub hu wh op) (cu.sub wc) (D := D+D) _ _ hx
    · intro y hy
      rw [Pi.sub_apply]
      linarith [lo y (ball_subset_closedBall hy.1),
        (abs_le.mp (b y ⟨ball_subset_closedBall hy.1,hy.2⟩)).2]
    · intro y hy; exact sub_eq_zero.mpr (eq hy).symm

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Compare
