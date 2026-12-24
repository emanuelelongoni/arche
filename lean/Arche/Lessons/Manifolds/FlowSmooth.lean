import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.VariationalEquation

/-! Solutions of `y' = f(y)` depend smoothly on time and start
(the atom `geo.manifolds.flow-smooth.proof`).

The existence of the derivative in the start value and its linear equation (the atom
`geo.mechanics.flow-derivative`), and the dependence on the start for a globally Lipschitz right
side (the atom `ana.contract.dependence`), are taken from TauCeti; Gronwall's inequality too. The
cut-off, the openness of the domain, the continuity of the derivative and the induction with the
enlarged equation are carried out here. Gronwall's inequality is used in its two-sided form, so
both signs of the time are treated together. -/

noncomputable section
open Set Filter Function Metric ODE
open TauCeti (norm_le_gronwallBound_of_norm_derivWithin_le gronwallBound_zero_le_mul_exp)
open scoped Topology ContDiff NNReal
namespace Arche.Lessons.Manifolds.FlowSmooth

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E} {U : Set E}

/-- `y` solves `y' = f(y)` in `U` on the open interval `(a, b)`, which contains `0`. -/
structure Sol (f : E → E) (U : Set E) (y : ℝ → E) (a b : ℝ) : Prop where
  neg : a < 0
  pos : 0 < b
  mem : ∀ t ∈ Ioo a b, y t ∈ U
  eq : ∀ t ∈ Ioo a b, HasDerivAt y (f (y t)) t

/-- The pairs `(t, x)` such that the solution that starts at `x` reaches the time `t`. -/
def D (f : E → E) (U : Set E) : Set (ℝ × E) :=
  {p | ∃ y a b, Sol f U y a b ∧ p.1 ∈ Ioo a b ∧ y 0 = p.2}

open Classical in
/-- The value at the time `t` of the solution that starts at `x` (and `x` outside of `D`). -/
def flow (f : E → E) (U : Set E) (t : ℝ) (x : E) : E :=
  if h : (t, x) ∈ D f U then h.choose t else x

/-! ### The cut-off -/

/-- Near a compact set `f` agrees with a Lipschitz map of class `C¹` on the whole space. -/
lemma cutoff (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ (F : E → E) (L : ℝ≥0) (ρ : ℝ), 0 < ρ ∧ ContDiff ℝ 1 F ∧ LipschitzWith L F ∧
      ∀ p ∈ cthickening ρ K, p ∈ U ∧ F p = f p := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, h1, -, h3, h4⟩ := exists_contMDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ E) (isOpen_thickening (δ := r) (E := K))
    (isClosed_cthickening (δ := r / 2) (E := K))
    (cthickening_subset_thickening' hr (by linarith) K)
  have hχ : ContDiff ℝ 1 χ := h1.contDiff.of_le (by simp)
  have hts : tsupport χ ⊆ cthickening r K := by
    rw [tsupport, h3]; exact closure_thickening_subset_cthickening r K
  have hF : ContDiff ℝ 1 fun p => χ p • f p := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hp))
    · have : (fun p => χ p • f p) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hp (hrU (hts h))]
          with q hq
        rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hc : HasCompactSupport fun p => χ p • f p :=
    (HasCompactSupport.intro (K := cthickening r K) hK.cthickening fun p hp =>
      image_eq_zero_of_notMem_tsupport fun h => hp (hts h)).smul_right
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hF (by simp)
  refine ⟨_, L, r / 2, by linarith, hF, hL, fun p hp => ⟨hrU (cthickening_mono (by linarith) K hp),
    ?_⟩⟩
  rw [(h4 p).1 hp, one_smul]

variable {F : E → E} {L : ℝ≥0}

/-- A solution is the solution of any Lipschitz equation with the same right side along it. -/
lemma eq_global (hF : LipschitzWith L F) {y : ℝ → E} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : 0 ∈ J) (hy : ∀ t ∈ J, HasDerivAt y (f (y t)) t) (h : ∀ t ∈ J, F (y t) = f (y t)) :
    ∀ t ∈ J, y t = globalSolution F hF (y 0) t :=
  eqOn_nonautonomousSolution_of_hasDerivWithinAt (fun _ => F) (fun _ => continuous_const)
    (fun _ => hF) hJ h0 fun s hs => by
      show HasDerivWithinAt y (F (y s)) J s
      rw [h s hs]; exact (hy s hs).hasDerivWithinAt

lemma uIcc_sub {a b t : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) (ht : t ∈ Ioo a b) : uIcc 0 t ⊆ Ioo a b :=
  ordConnected_Ioo.uIcc_subset h0 ht

/-- Two solutions with the same start agree wherever both are defined. -/
lemma unique (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {y z : ℝ → E} {a b a' b' t : ℝ}
    (hy : Sol f U y a b) (hz : Sol f U z a' b') (h0 : y 0 = z 0) (ht : t ∈ Ioo a b)
    (ht' : t ∈ Ioo a' b') : y t = z t := by
  have hs := uIcc_sub ⟨hy.neg, hy.pos⟩ ht
  have hs' := uIcc_sub ⟨hz.neg, hz.pos⟩ ht'
  have hK : IsCompact (y '' uIcc 0 t ∪ z '' uIcc 0 t) :=
    (isCompact_uIcc.image_of_continuousOn fun s h =>
      (hy.eq s (hs h)).continuousAt.continuousWithinAt).union
    (isCompact_uIcc.image_of_continuousOn fun s h =>
      (hz.eq s (hs' h)).continuousAt.continuousWithinAt)
  obtain ⟨F, L, ρ, hρ, -, hF, h⟩ := cutoff hU hf hK (by
    rintro _ (⟨s, h, rfl⟩ | ⟨s, h, rfl⟩)
    exacts [hy.mem s (hs h), hz.mem s (hs' h)])
  have h1 := eq_global hF ordConnected_uIcc left_mem_uIcc (fun s h => hy.eq s (hs h))
    (fun s hs => (h _ (self_subset_cthickening _ (.inl ⟨s, hs, rfl⟩))).2) t right_mem_uIcc
  have h2 := eq_global hF ordConnected_uIcc left_mem_uIcc (fun s h => hz.eq s (hs' h))
    (fun s hs => (h _ (self_subset_cthickening _ (.inr ⟨s, hs, rfl⟩))).2) t right_mem_uIcc
  rw [h1, h2, h0]

/-- The flow follows every solution. -/
lemma flow_eq (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {y : ℝ → E} {a b t : ℝ}
    (hy : Sol f U y a b) (ht : t ∈ Ioo a b) : (t, y 0) ∈ D f U ∧ flow f U t (y 0) = y t := by
  have h : (t, y 0) ∈ D f U := ⟨y, a, b, hy, ht, rfl⟩
  refine ⟨h, ?_⟩
  rw [flow, dite_eq_left h]
  obtain ⟨a', b', h1, h2, h3⟩ := h.choose_spec
  exact unique hU hf h1 hy h3 h2 ht

/-! ### Step 1: the domain is open and the flow is continuous -/

/-- Around a point of `D` the flow is the flow of an equation on the whole space. -/
lemma near (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {t₀ : ℝ} {x₀ : E} (h : (t₀, x₀) ∈ D f U) :
    ∃ (F : E → E) (L : ℝ≥0) (hF : LipschitzWith L F) (a b δ : ℝ), ContDiff ℝ 1 F ∧ 0 < δ ∧
      a < 0 ∧ 0 < b ∧ t₀ ∈ Ioo a b ∧ ∀ x ∈ ball x₀ δ, Sol f U (globalSolution F hF x) a b ∧
        ∀ t ∈ Ioo a b, F =ᶠ[𝓝 (globalSolution F hF x t)] f := by
  obtain ⟨y, a, b, hy, ht, h0⟩ := h
  have hy1 := hy.neg
  have hy2 := hy.pos
  simp only at ht h0
  -- the solution exists on a compact interval with `0` and `t₀` in its interior
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min ht.1 hy1)
  obtain ⟨d, hd, hd'⟩ := exists_between (max_lt ht.2 hy2)
  have hcd : Icc c d ⊆ Ioo a b := fun s hs => ⟨hc.trans_le hs.1, hs.2.trans_lt hd'⟩
  have hK : IsCompact (y '' Icc c d) := isCompact_Icc.image_of_continuousOn fun s h =>
    (hy.eq s (hcd h)).continuousAt.continuousWithinAt
  obtain ⟨F, L, ρ, hρ, hF1, hF, hFf⟩ := cutoff hU hf hK (by
    rintro _ ⟨s, h, rfl⟩; exact hy.mem s (hcd h))
  have c0 : c < 0 := hc'.trans_le (min_le_right _ _)
  have d0 : 0 < d := (le_max_right _ _).trans_lt hd
  have hyz := eq_global hF ordConnected_Icc ⟨c0.le, d0.le⟩ (fun s h => hy.eq s (hcd h))
    (fun s hs => (hFf _ (self_subset_cthickening _ ⟨s, hs, rfl⟩)).2)
  -- the dependence on the start keeps the neighbouring solutions where `F = f`
  set T := max |c| |d|
  have hT : 0 < Real.exp (L * T) := Real.exp_pos _
  refine ⟨F, L, hF, c, d, ρ / Real.exp (L * T), hF1, by positivity, c0, d0,
    ⟨hc'.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hd⟩, fun x hx => ?_⟩
  have key : ∀ t ∈ Ioo c d, globalSolution F hF x t ∈ thickening ρ (y '' Icc c d) := by
    intro t ht
    refine mem_thickening_iff.2 ⟨y t, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
    rw [hyz t (Ioo_subset_Icc_self ht), h0]
    calc _ ≤ dist x x₀ * Real.exp (L * |t|) := dist_globalSolution_le F hF x x₀ t
      _ ≤ dist x x₀ * Real.exp (L * T) := by
        gcongr
        exact abs_le_max_abs_abs ht.1.le ht.2.le
      _ < ρ := by rwa [mem_ball, lt_div_iff₀ hT] at hx
  have hth : thickening ρ (y '' Icc c d) ⊆ cthickening ρ (y '' Icc c d) :=
    thickening_subset_cthickening _ _
  refine ⟨⟨c0, d0, fun t ht => (hFf _ (hth (key t ht))).1, fun t ht => ?_⟩, fun t ht => ?_⟩
  · rw [← (hFf _ (hth (key t ht))).2]; exact hasDerivAt_globalSolution F hF x t
  · filter_upwards [isOpen_thickening.mem_nhds (key t ht)] with q hq using (hFf q (hth hq)).2

/-- The solution of the cut-off equation is continuous in time and start together. -/
lemma continuous_global (hF : LipschitzWith L F) :
    Continuous fun p : ℝ × E => globalSolution F hF p.2 p.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  -- `|φ_t(x) - φ_{t₀}(x₀)| ≤ |x - x₀| e^{L|t|} + |y(t) - y(t₀)|`
  refine squeeze_zero (g := fun p : ℝ × E => dist p.2 x₀ * Real.exp (L * |p.1|) +
    dist (globalSolution F hF x₀ p.1) (globalSolution F hF x₀ t₀)) (fun _ => dist_nonneg)
    (fun p => (dist_triangle _ (globalSolution F hF x₀ p.1) _).trans
      (add_le_add_left (dist_globalSolution_le F hF p.2 x₀ p.1) _)) ?_
  have hy : Continuous (globalSolution F hF x₀) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_globalSolution F hF x₀ t).continuousAt
  have : Continuous fun p : ℝ × E => dist p.2 x₀ * Real.exp (L * |p.1|) +
    dist (globalSolution F hF x₀ p.1) (globalSolution F hF x₀ t₀) := by fun_prop
  simpa using this.tendsto (t₀, x₀)

lemma near_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {p : ℝ × E} (h : p ∈ D f U) :
    ∃ (F : E → E) (L : ℝ≥0) (hF : LipschitzWith L F), ContDiff ℝ 1 F ∧
      ∀ᶠ q in 𝓝 p, q ∈ D f U ∧ flow f U q.1 q.2 = globalSolution F hF q.2 q.1 ∧
        F =ᶠ[𝓝 (flow f U q.1 q.2)] f := by
  obtain ⟨F, L, hF, a, b, δ, hF1, hδ, -, -, ht, h⟩ := near hU hf (t₀ := p.1) (x₀ := p.2) h
  refine ⟨F, L, hF, hF1, ?_⟩
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (ball_mem_nhds p.2 hδ)] with q hq
  have h1 := flow_eq hU hf (h q.2 hq.2).1 hq.1
  rw [globalSolution_zero] at h1
  exact ⟨h1.1, h1.2, h1.2 ▸ (h q.2 hq.2).2 q.1 hq.1⟩

lemma isOpen_D (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : IsOpen (D f U) :=
  isOpen_iff_mem_nhds.2 fun _ hp => by
    obtain ⟨_, _, _, _, h⟩ := near_flow hU hf hp
    exact h.mono fun _ h => h.1

lemma continuousOn_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (fun p : ℝ × E => flow f U p.1 p.2) (D f U) := fun p hp => by
  obtain ⟨F, L, hF, _, h⟩ := near_flow hU hf hp
  exact ((continuous_global hF).continuousAt.congr
    (h.mono fun _ h => h.2.1.symm)).continuousWithinAt

/-! ### Step 2: one continuous derivative -/

/-- The derivative in the start value, for the cut-off equation. -/
def M (hF : LipschitzWith L F) (t : ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (fun z => globalSolution F hF z t) x

lemma hasFDerivAt_M (hF : LipschitzWith L F) (hF1 : ContDiff ℝ 1 F) (t : ℝ) (x : E) :
    HasFDerivAt (fun z => globalSolution F hF z t) (M hF t x) x :=
  (differentiable_nonautonomousSolution (v := fun _ => F) (K := L) (fun _ => continuous_const)
    (fun _ => hF) (fun _ => hF1.differentiable (by simp))
    ((hF1.continuous_fderiv (by simp)).comp continuous_snd) 0 t x).hasFDerivAt

lemma M_zero (hF : LipschitzWith L F) (x : E) : M hF 0 x = 1 := by
  have : (fun z => globalSolution F hF z 0) = id := funext fun z => globalSolution_zero F hF z
  rw [M, this, fderiv_id]; rfl

/-- The linear equation `M' = Df(φ_t(x)) M`. -/
lemma M_eq (hF : LipschitzWith L F) (hF1 : ContDiff ℝ 1 F) (t : ℝ) (x : E) :
    HasDerivAt (fun s => M hF s x)
      ((fderiv ℝ F (globalSolution F hF x t)).comp (M hF t x)) t :=
  hasDerivAt_fderiv_nonautonomousSolution (v := fun _ => F) (K := L) (fun _ => continuous_const)
    (fun _ => hF) (fun _ => hF1.differentiable (by simp))
    ((hF1.continuous_fderiv (by simp)).comp continuous_snd) 0 x t

lemma M_bound (hF : LipschitzWith L F) (hF1 : ContDiff ℝ 1 F) (x : E) {T t : ℝ}
    (ht : t ∈ Icc (-T) T) : ‖M hF t x‖ ≤ ‖(1 : E →L[ℝ] E)‖ * Real.exp (L * T) := by
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  have h := norm_le_gronwallBound_of_norm_derivWithin_le (f := fun s => M hF s x)
    (δ := ‖(1 : E →L[ℝ] E)‖) (K := L) (ε := 0) (a := -T) (b := T) (t₀ := 0) ⟨by linarith, hT⟩
    (fun s _ => (M_eq hF hF1 s x).hasDerivWithinAt) (by rw [M_zero])
    (fun s _ => by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hF) (norm_nonneg _))) t ht
  rw [gronwallBound_ε0, sub_zero] at h
  refine h.trans ?_
  gcongr
  exact abs_le.2 ht

/-- The derivative in the start value is continuous, by Gronwall's inequality for the difference
of two solutions of the linear equation. -/
lemma continuous_M (hF : LipschitzWith L F) (hF1 : ContDiff ℝ 1 F) :
    Continuous fun p : ℝ × E => M hF p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  set T := |t₀| + 1
  have hT : 0 < T := by positivity
  let A : ℝ → E → E →L[ℝ] E := fun t x => fderiv ℝ F (globalSolution F hF x t)
  have hA : Continuous fun p : E × ℝ => A p.2 p.1 :=
    (hF1.continuous_fderiv (by simp)).comp ((continuous_global hF).comp continuous_swap)
  set C := ‖(1 : E →L[ℝ] E)‖ * Real.exp (L * T)
  have hC : 0 ≤ C := by positivity
  set G := C * T * Real.exp (L * T)
  have hG : 0 ≤ G := by positivity
  -- `‖M(t, x) - M(t, x₀)‖ ≤ η C T e^{LT}` as soon as `‖A(t, x) - A(t, x₀)‖ ≤ η` on `[-T, T]`
  have hE : ∀ η > 0, ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc (-T) T, ‖M hF t x - M hF t x₀‖ ≤ η * G := by
    intro η hη
    have hu : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc (-T) T, ‖A t x - A t x₀‖ < η := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : Continuous fun p : E × ℝ => ‖A p.2 p.1 - A p.2 x₀‖ :=
        (hA.sub (hA.comp (continuous_const.prodMk continuous_snd))).norm
      exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hη)
    filter_upwards [hu] with x hx t ht
    have h := norm_le_gronwallBound_of_norm_derivWithin_le
      (f := fun s => M hF s x - M hF s x₀) (δ := 0) (K := L) (ε := η * C) (a := -T) (b := T)
      (t₀ := 0) ⟨by linarith, hT.le⟩
      (fun s _ => ((M_eq hF hF1 s x).sub (M_eq hF hF1 s x₀)).hasDerivWithinAt)
      (by simp [M_zero]) (fun s hs => by
        -- `E' = A(t, x) E + (A(t, x) - A(t, x₀)) M(t, x₀)`
        have e1 : (A s x).comp (M hF s x) - (A s x₀).comp (M hF s x₀)
            = (A s x).comp (M hF s x - M hF s x₀) + (A s x - A s x₀).comp (M hF s x₀) := by
          rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
        show ‖(A s x).comp (M hF s x) - (A s x₀).comp (M hF s x₀)‖ ≤ _
        rw [e1]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hF) (norm_nonneg _))
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hx s hs).le (M_bound hF hF1 x₀ hs) (norm_nonneg _) hη.le)) t ht
    refine h.trans ((gronwallBound_zero_le_mul_exp L.2 (by positivity)).trans ?_)
    rw [sub_zero]
    have : |t| ≤ T := abs_le.2 ht
    calc η * C * |t| * Real.exp (L * |t|) ≤ η * C * T * Real.exp (L * T) := by gcongr
      _ = η * G := by ring
  have hm : Continuous fun t => M hF t x₀ :=
    continuous_iff_continuousAt.2 fun t => (M_eq hF hF1 t x₀).continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := hE (ε / 2 / (G + 1)) (by positivity)
  have h2 : ∀ᶠ t in 𝓝 t₀, t ∈ Icc (-T) T := by
    refine Icc_mem_nhds ?_ ?_ <;> simp only [T] <;> linarith [neg_abs_le t₀, le_abs_self t₀]
  have h3 := (Metric.tendsto_nhds.1 (hm.tendsto t₀)) (ε / 2) (by positivity)
  rw [nhds_prod_eq]
  filter_upwards [(h2.and h3).prod_mk h1] with p hp
  have h4 := hp.2 p.1 hp.1.1
  have h5 : ε / 2 / (G + 1) * G ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc dist (M hF p.1 p.2) (M hF t₀ x₀)
      ≤ dist (M hF p.1 p.2) (M hF p.1 x₀) + dist (M hF p.1 x₀) (M hF t₀ x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (by rw [dist_eq_norm]; exact h4.trans h5) hp.1.2
    _ = ε := by ring

/-- The derivative of the flow in both variables. -/
lemma hasFDerivAt_global (hF : LipschitzWith L F) (hF1 : ContDiff ℝ 1 F) (p : ℝ × E) :
    HasFDerivAt (fun p : ℝ × E => globalSolution F hF p.2 p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (F (globalSolution F hF p.2 p.1))).coprod
        (M hF p.1 p.2)) p := by
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p)
    (f := fun t x => globalSolution F hF x t)
    (f₁ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (F (globalSolution F hF x t)))
    (f₂ := fun t x => M hF t x)
    (.of_forall fun q => (hasDerivAt_globalSolution F hF q.2 q.1).hasFDerivAt)
    (.of_forall fun q => hasFDerivAt_M hF hF1 q.1 q.2)
    ((ContinuousLinearMap.toSpanSingletonCLE.continuous.comp
      (hF1.continuous.comp (continuous_global hF))).continuousAt)
    (continuous_M hF hF1).continuousAt
  exact h.hasFDerivAt

/-- The derivative of the flow of `f`, for `f` of class `C¹`. -/
lemma hasFDerivAt_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {p : ℝ × E} (h : p ∈ D f U) :
    HasFDerivAt (fun p : ℝ × E => flow f U p.1 p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (f (flow f U p.1 p.2))).coprod
        (fderiv ℝ (flow f U p.1) p.2)) p := by
  obtain ⟨F, L, hF, hF1, h⟩ := near_flow hU hf h
  have hp := h.self_of_nhds
  have h2 : fderiv ℝ (flow f U p.1) p.2 = M hF p.1 p.2 :=
    Filter.EventuallyEq.fderiv_eq
      (((continuous_const (y := p.1)).prodMk continuous_id).continuousAt.eventually h |>.mono
        fun _ h => h.2.1)
  rw [h2, ← hp.2.2.self_of_nhds, hp.2.1]
  exact (hasFDerivAt_global hF hF1 p).congr_of_eventuallyEq (h.mono fun _ h => h.2.1)

/-- The flow of a `C¹` map is of class `C¹`. -/
lemma contDiffOn_one (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContDiffOn ℝ 1 (fun p : ℝ × E => flow f U p.1 p.2) (D f U) := fun p hp => by
  obtain ⟨F, L, hF, hF1, h⟩ := near_flow hU hf hp
  have hc : ContDiff ℝ 1 fun p : ℝ × E => globalSolution F hF p.2 p.1 := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun p => (hasFDerivAt_global hF hF1 p).differentiableAt, ?_⟩
    rw [funext fun p => (hasFDerivAt_global hF hF1 p).fderiv]
    exact ((ContinuousLinearMap.toSpanSingletonCLE.continuous.comp
      (hF1.continuous.comp (continuous_global hF))).continuousLinearMapCoprod
        (continuous_M hF hF1))
  exact (hc.contDiffAt.congr_of_eventuallyEq (h.mono fun _ h => h.2.1)).contDiffWithinAt

/-! ### Step 3: all derivatives -/

/-- The enlarged right side `(y, v) ↦ (f(y), Df(y) v)`. -/
def hat (f : E → E) (p : E × E) : E × E := (f p.1, fderiv ℝ f p.1 p.2)

/-- The flow of the enlarged equation is `(φ_t(x), M(t, x) v)`, for the same times. -/
lemma flow_hat (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hf' : ContDiffOn ℝ 1 (hat f) (U ×ˢ univ))
    (t : ℝ) (x v : E) : ((t, (x, v)) ∈ D (hat f) (U ×ˢ univ) ↔ (t, x) ∈ D f U) ∧
      ((t, x) ∈ D f U → flow (hat f) (U ×ˢ univ) t (x, v)
        = (flow f U t x, fderiv ℝ (flow f U t) x v)) := by
  have key : (t, x) ∈ D f U → (t, (x, v)) ∈ D (hat f) (U ×ˢ univ) ∧
      flow (hat f) (U ×ˢ univ) t (x, v) = (flow f U t x, fderiv ℝ (flow f U t) x v) := by
    intro h
    obtain ⟨F, L, hF, a, b, δ, hF1, hδ, a0, b0, ht, h⟩ := near hU hf h
    obtain ⟨h1, h2⟩ := h x (mem_ball_self hδ)
    have hs : Sol (hat f) (U ×ˢ univ) (fun s => (globalSolution F hF x s, M hF s x v)) a b := by
      refine ⟨a0, b0, fun s hs => ⟨h1.mem s hs, mem_univ _⟩, fun s hs => (h1.eq s hs).prodMk ?_⟩
      have h3 := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt s (M_eq hF hF1 s x)
      show HasDerivAt _ (fderiv ℝ f (globalSolution F hF x s) (M hF s x v)) s
      rw [← (h2 s hs).fderiv_eq]
      exact h3
    have h4 := flow_eq (hU.prod isOpen_univ) hf' hs ht
    simp only [globalSolution_zero, M_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply] at h4
    refine ⟨h4.1, h4.2.trans ?_⟩
    have h5 : ∀ z ∈ ball x δ, flow f U t z = globalSolution F hF z t := fun z hz => by
      have := (flow_eq hU hf (h z hz).1 ht).2
      rwa [globalSolution_zero] at this
    have h6 : fderiv ℝ (flow f U t) x = M hF t x :=
      Filter.EventuallyEq.fderiv_eq (by
        filter_upwards [ball_mem_nhds x hδ] with z hz using h5 z hz)
    rw [h5 x (mem_ball_self hδ), h6]
  refine ⟨⟨?_, fun h => (key h).1⟩, fun h => (key h).2⟩
  rintro ⟨y, a, b, hy, ht, h0⟩
  exact ⟨fun s => (y s).1, a, b, ⟨hy.neg, hy.pos, fun s hs => (hy.mem s hs).1, fun s hs =>
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt s (hy.eq s hs)⟩, ht,
    congrArg Prod.fst h0⟩

/-- The flow of a map of class `Cᵏ` is of class `Cᵏ`, for `k ≥ 1`. -/
theorem contDiffOn_nat (k : ℕ) : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {U : Set E}, IsOpen U →
    ContDiffOn ℝ (k + 1 : ℕ) f U →
    ContDiffOn ℝ (k + 1 : ℕ) (fun p : ℝ × E => flow f U p.1 p.2) (D f U) := by
  induction k with
  | zero => intro E _ _ _ f U hU hf; simpa using contDiffOn_one hU (by simpa using hf)
  | succ k ih =>
    intro E _ _ _ f U hU hf
    have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (k + 1 + 1 : ℕ) := by exact_mod_cast Nat.le_succ _
    have h1le : (1 : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 k
    have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (h1le.trans hle)
    have hdf : ContDiffOn ℝ (k + 1 : ℕ) (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)
    -- the enlarged right side has one derivative less
    have hh : ContDiffOn ℝ (k + 1 : ℕ) (hat f) (U ×ˢ univ) :=
      ((hf.of_le hle).comp contDiffOn_fst fun (p : E × E) (hp : p ∈ U ×ˢ univ) => hp.1).prodMk
        ((hdf.comp contDiffOn_fst fun (p : E × E) (hp : p ∈ U ×ˢ univ) => hp.1).clm_apply
          contDiffOn_snd)
    have hφ := ih (hU.prod isOpen_univ) hh
    have h2 := fun t x v => flow_hat hU hf1 (hh.of_le h1le) t x v
    have hpair (v : E) : ContDiffOn ℝ (k + 1 : ℕ)
        (fun p : ℝ × E => (flow f U p.1 p.2, fderiv ℝ (flow f U p.1) p.2 v)) (D f U) :=
      (hφ.comp (g := fun p : ℝ × E × E => flow (hat f) (U ×ˢ univ) p.1 p.2)
        (f := fun p : ℝ × E => (p.1, (p.2, v)))
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        fun p hp => (h2 p.1 p.2 v).1.2 hp).congr fun p hp => ((h2 p.1 p.2 v).2 hp).symm
    have hM : ContDiffOn ℝ (k + 1 : ℕ) (fun p : ℝ × E => fderiv ℝ (flow f U p.1) p.2) (D f U) :=
      contDiffOn_clm_apply.2 fun v => (hpair v).snd
    have hT : ContDiffOn ℝ (k + 1 : ℕ) (fun p : ℝ × E => f (flow f U p.1 p.2)) (D f U) :=
      (hf.of_le hle).comp (hpair 0).fst fun p ⟨y, a, b, hy, ht, h0⟩ => by
        have := (flow_eq hU hf1 hy ht).2
        rw [h0] at this
        rw [this]; exact hy.mem _ ht
    -- both partial derivatives are of class `Cᵏ⁺¹`
    have hcast : ((k + 1 + 1 : ℕ) : WithTop ℕ∞) = (k + 1 : ℕ) + 1 := by push_cast; rfl
    rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_D hU hf1)]
    refine ⟨fun p hp => (hasFDerivAt_flow hU hf1 hp).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun p hp => (hasFDerivAt_flow hU hf1 hp).fderiv
    have hT' : ContDiffOn ℝ (k + 1 : ℕ) (fun p : ℝ × E =>
        ContinuousLinearMap.toSpanSingleton ℝ (f (flow f U p.1 p.2))) (D f U) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).contDiff.comp_contDiffOn hT
    have hC : ContDiff ℝ (k + 1 : ℕ) fun q : (ℝ →L[ℝ] E) × (E →L[ℝ] E) => q.1.coprod q.2 :=
      (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (S := ℝ) (E := ℝ) (F := E) (G := E)).contDiff
    exact hC.comp_contDiffOn (hT'.prodMk hM)

/-! ### The statement -/

/-- `flow f U` is the family of maximal solutions: for `x ∈ U` the times `t` with `(t, x) ∈ D` form
an open interval around `0` on which `t ↦ φ_t(x)` is a solution in `U` with the start `x`, and every
solution on an open interval around `0` is a part of it. -/
theorem flow_maximal (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    (∀ x ∈ U, IsOpen {t | (t, x) ∈ D f U} ∧ {t | (t, x) ∈ D f U}.OrdConnected ∧ (0, x) ∈ D f U ∧
      flow f U 0 x = x) ∧
    (∀ t x, (t, x) ∈ D f U → x ∈ U ∧ flow f U t x ∈ U ∧
      HasDerivAt (fun s => flow f U s x) (f (flow f U t x)) t) ∧
    ∀ y a b, Sol f U y a b → ∀ t ∈ Ioo a b, (t, y 0) ∈ D f U ∧ flow f U t (y 0) = y t := by
  refine ⟨fun x hx => ?_, ?_, fun y a b hy t ht => flow_eq hU hf hy ht⟩
  · have h0 : (0, x) ∈ D f U := by
      obtain ⟨F, L, ρ, hρ, -, hF, h⟩ := cutoff hU hf isCompact_singleton (singleton_subset_iff.2 hx)
      have hc := (hasDerivAt_globalSolution F hF x 0).continuousAt.preimage_mem_nhds
        (ball_mem_nhds _ hρ)
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hc
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hb
      have hb' : ∀ t ∈ Ioo (-ε) ε, globalSolution F hF x t ∈ cthickening ρ {x} := fun t ht => by
        refine thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨x, rfl, ?_⟩)
        simpa using hb ht
      exact ⟨globalSolution F hF x, -ε, ε, ⟨by linarith, hε, fun t ht => (h _ (hb' t ht)).1,
        fun t ht => by
          rw [← (h _ (hb' t ht)).2]; exact hasDerivAt_globalSolution F hF x t⟩,
        ⟨by simpa using hε, hε⟩, globalSolution_zero F hF x⟩
    refine ⟨(isOpen_D hU hf).preimage (by fun_prop : Continuous fun t : ℝ => (t, x)),
      ?_, h0, ?_⟩
    · refine ordConnected_of_uIcc_subset_left (x := 0) fun t ⟨y, a, b, hy, ht, h⟩ s hs =>
        ⟨y, a, b, hy, uIcc_sub ⟨hy.neg, hy.pos⟩ ht hs, h⟩
    · obtain ⟨y, a, b, hy, ht, h⟩ := h0
      have := (flow_eq hU hf hy ht).2
      rwa [h] at this
  · rintro t x ⟨y, a, b, hy, ht, h⟩
    simp only at ht h
    subst h
    have h1 := (flow_eq hU hf hy ht).2
    refine ⟨hy.mem 0 ⟨hy.neg, hy.pos⟩, h1 ▸ hy.mem t ht, ?_⟩
    rw [h1]
    refine (hy.eq t ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (flow_eq hU hf hy hs).2

/-- **`geo.manifolds.flow-smooth.proof`.** For a smooth `f` on an open set `U` of a
finite-dimensional real space, the domain `D` of the maximal solutions is open and
`(t, x) ↦ φ_t(x)` is smooth on `D`. That `φ` is the family of maximal solutions is
`flow_maximal`. -/
theorem flow_smooth (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    IsOpen (D f U) ∧ MapsTo (fun p : ℝ × E => flow f U p.1 p.2) (D f U) U ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × E => flow f U p.1 p.2) (D f U) := by
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by simp)
  refine ⟨isOpen_D hU hf1, fun p hp => ((flow_maximal hU hf1).2.1 p.1 p.2 hp).2.1, ?_⟩
  refine contDiffOn_infty.2 fun k => ?_
  exact (contDiffOn_nat k hU (hf.of_le (by exact_mod_cast le_top))).of_le
    (by exact_mod_cast Nat.le_succ k)

end Arche.Lessons.Manifolds.FlowSmooth
