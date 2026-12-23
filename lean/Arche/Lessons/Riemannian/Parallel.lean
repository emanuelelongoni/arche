import Arche.Lessons.Riemannian.Connection
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic

/-!
# Parallel transport

The derivative along a curve in charts, its product rule, parallel fields as the solutions of a
linear differential equation, and the symmetry of mixed derivatives.
-/

open Set Bundle Manifold Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace NNReal

noncomputable section

namespace Arche.Lessons.Riemannian.Parallel

set_option linter.unusedSectionVars false

/-! ### Solving on one interval after the other -/

section patch

variable {F : ℝ → Type*} {I : Set ℝ} {Good : (∀ t, F t) → ℝ → Prop}

/-- Two solutions that agree at one point agree, if this holds on small intervals. -/
theorem chain_unique (loc : ∀ x ∈ I, ∃ N : Set ℝ, IsOpen N ∧ x ∈ N ∧
      ∀ V W s t, s ∈ N ∩ I → t ∈ N ∩ I → (∀ r ∈ uIcc s t, Good V r) → (∀ r ∈ uIcc s t, Good W r) →
        V s = W s → V t = W t) {V W : ∀ t, F t} {s t : ℝ} (sub : uIcc s t ⊆ I)
    (hV : ∀ r ∈ uIcc s t, Good V r) (hW : ∀ r ∈ uIcc s t, Good W r) (h : V s = W s) :
    V t = W t := by
  refine isPreconnected_uIcc.induction₂' (s := uIcc s t) (fun x y => V x = W x → V y = W y) ?_
    (fun x y z _ _ _ h1 h2 h => h2 (h1 h)) left_mem_uIcc right_mem_uIcc h
  intro x hx
  obtain ⟨N, hN, hxN, hu⟩ := loc x (sub hx)
  filter_upwards [nhdsWithin_le_nhds (hN.mem_nhds hxN), self_mem_nhdsWithin] with y hy hy'
  have h1 : uIcc x y ⊆ uIcc s t := ordConnected_uIcc.uIcc_subset hx hy'
  have h2 : uIcc y x ⊆ uIcc s t := ordConnected_uIcc.uIcc_subset hy' hx
  exact ⟨hu V W x y ⟨hxN, sub hx⟩ ⟨hy, sub hy'⟩ (fun r hr => hV r (h1 hr)) fun r hr => hW r (h1 hr),
    hu V W y x ⟨hy, sub hy'⟩ ⟨hxN, sub hx⟩ (fun r hr => hV r (h2 hr)) fun r hr => hW r (h2 hr)⟩

/-- Solutions on small intervals are put together, one interval after the other, in both
directions from `t₀`. On overlapping intervals they agree because they are unique. `Adm s u` says
that `u` is a value that a solution can take at `s`. -/
theorem chain_exists (hI : I.OrdConnected)
    (germ : ∀ V W t, t ∈ I → (∀ᶠ r in 𝓝[I] t, V r = W r) → Good V t → Good W t)
    (loc : ∀ x ∈ I, ∃ N : Set ℝ, IsOpen N ∧ x ∈ N ∧
      ∀ V W s t, s ∈ N ∩ I → t ∈ N ∩ I → (∀ r ∈ uIcc s t, Good V r) → (∀ r ∈ uIcc s t, Good W r) →
        V s = W s → V t = W t)
    (Adm : ∀ t, F t → Prop)
    (sol : ∀ x ∈ I, ∃ N : Set ℝ, IsOpen N ∧ N.OrdConnected ∧ x ∈ N ∧
      ∀ s ∈ N ∩ I, ∀ u, Adm s u → ∃ W : ∀ t, F t, W s = u ∧ ∀ t ∈ N ∩ I, Good W t)
    {t₀ : ℝ} (h₀ : t₀ ∈ I) {v : F t₀} (hv : Adm t₀ v)
    (adm : ∀ V : ∀ t, F t, V t₀ = v → ∀ s ∈ I, (∀ r ∈ uIcc t₀ s, Good V r) → Adm s (V s)) :
    ∃ V : ∀ t, F t, V t₀ = v ∧ ∀ t ∈ I, Good V t := by
  classical
  -- a solution on an interval that contains `t₀` and `b`
  let A : ℝ → Prop := fun b => ∃ O : Set ℝ, IsOpen O ∧ O.OrdConnected ∧ t₀ ∈ O ∧ b ∈ O ∧
    ∃ V : ∀ t, F t, V t₀ = v ∧ ∀ t ∈ O ∩ I, Good V t
  -- one more interval
  have next : ∀ x ∈ I, ∃ N : Set ℝ, IsOpen N ∧ x ∈ N ∧ ∀ s ∈ N ∩ I, ∀ y ∈ N ∩ I, A s → A y := by
    intro x hx
    obtain ⟨N, hN, hNo, hxN, hsol⟩ := sol x hx
    refine ⟨N, hN, hxN, ?_⟩
    rintro s hs y hy ⟨O, hO, hOo, h0, hsO, V, hV0, hV⟩
    have hadm : Adm s (V s) := adm V hV0 s hs.2 fun r hr =>
      hV r ⟨hOo.uIcc_subset h0 hsO hr, hI.uIcc_subset h₀ hs.2 hr⟩
    obtain ⟨W, hWs, hW⟩ := hsol s hs _ hadm
    have agree : ∀ t ∈ O ∩ N ∩ I, V t = W t := by
      intro t ht
      have s1 := hOo.uIcc_subset hsO ht.1.1
      have s2 := hNo.uIcc_subset hs.1 ht.1.2
      have s3 := hI.uIcc_subset hs.2 ht.2
      exact chain_unique loc s3 (fun r hr => hV r ⟨s1 hr, s3 hr⟩) (fun r hr => hW r ⟨s2 hr, s3 hr⟩)
        hWs.symm
    let U : ∀ t, F t := fun t => if t ∈ O then V t else W t
    have hUO : ∀ t ∈ O, U t = V t := fun t ht => ite_eq_left ht
    have hUN : ∀ t ∈ N ∩ I, U t = W t := by
      intro t ht
      by_cases h : t ∈ O
      · rw [hUO t h, agree t ⟨⟨h, ht.1⟩, ht.2⟩]
      · exact ite_eq_right h
    refine ⟨O ∪ N, hO.union hN, ?_, .inl h0, .inr hy.1, U, (hUO _ h0).trans hV0, ?_⟩
    · exact ((hOo.isPreconnected).union s hsO hs.1 hNo.isPreconnected).ordConnected
    · rintro t ⟨ht | ht, htI⟩
      · refine germ V U t htI ?_ (hV t ⟨ht, htI⟩)
        filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds ht)] with r hr using (hUO r hr).symm
      · refine germ W U t htI ?_ (hW t ⟨ht, htI⟩)
        filter_upwards [nhdsWithin_le_nhds (hN.mem_nhds ht), self_mem_nhdsWithin] with r hr hr'
          using (hUN r ⟨hr, hr'⟩).symm
  have start : A t₀ := by
    obtain ⟨N, hN, hNo, hxN, hsol⟩ := sol t₀ h₀
    obtain ⟨W, hW, h⟩ := hsol t₀ ⟨hxN, h₀⟩ v hv
    exact ⟨N, hN, hNo, hxN, hxN, W, hW, h⟩
  have all : ∀ b ∈ I, A b := by
    intro b hb
    refine hI.isPreconnected.induction₂' (fun x y => A x → A y) ?_
      (fun x y z _ _ _ h1 h2 h => h2 (h1 h)) h₀ hb start
    intro x hx
    obtain ⟨N, hN, hxN, h⟩ := next x hx
    filter_upwards [nhdsWithin_le_nhds (hN.mem_nhds hxN), self_mem_nhdsWithin] with y hy hy'
    exact ⟨h x ⟨hxN, hx⟩ y ⟨hy, hy'⟩, h y ⟨hy, hy'⟩ x ⟨hxN, hx⟩⟩
  have : Nonempty (∀ t, F t) := let ⟨_, _, _, _, _, W, _⟩ := start; ⟨W⟩
  choose! O hO hOo h0 hb V hV0 hV using all
  have agree : ∀ b ∈ I, ∀ r ∈ O b ∩ I, V r r = V b r := by
    intro b hbI r hr
    have s1 := (hOo r hr.2).uIcc_subset (h0 r hr.2) (hb r hr.2)
    have s2 := (hOo b hbI).uIcc_subset (h0 b hbI) hr.1
    have s3 := hI.uIcc_subset h₀ hr.2
    exact chain_unique loc s3 (fun x hx => hV r hr.2 x ⟨s1 hx, s3 hx⟩)
      (fun x hx => hV b hbI x ⟨s2 hx, s3 hx⟩) ((hV0 r hr.2).trans (hV0 b hbI).symm)
  refine ⟨fun t => V t t, hV0 t₀ h₀, fun t ht => germ (V t) _ t ht ?_ (hV t ht t ⟨hb t ht, ht⟩)⟩
  filter_upwards [nhdsWithin_le_nhds ((hO t ht).mem_nhds (hb t ht)), self_mem_nhdsWithin]
    with r hr hr' using (agree t ht r ⟨hr, hr'⟩).symm

end patch

/-! ### Linear systems -/

section ode

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Gronwall, forwards. -/
theorem bound_forward {x x' : ℝ → G} {K s t : ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, HasDerivWithinAt x (x' r) (Icc s t) r)
    (hK : ∀ r ∈ Icc s t, ‖x' r‖ ≤ K * ‖x r‖) : ‖x t‖ ≤ ‖x s‖ * Real.exp (K * (t - s)) := by
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := x) (f' := x') (δ := ‖x s‖) (K := K)
    (ε := 0) (fun r hr => (h r hr).continuousWithinAt)
    (fun r hr => (h r ⟨hr.1, hr.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc_left hr.1))) le_rfl
    (fun r hr => by simpa using hK r ⟨hr.1, hr.2.le⟩) t ⟨hst, le_rfl⟩
  rwa [gronwallBound_ε0] at this

/-- Gronwall, backwards: the same for `x(-r)`. -/
theorem bound_backward {x x' : ℝ → G} {K s t : ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, HasDerivWithinAt x (x' r) (Icc s t) r)
    (hK : ∀ r ∈ Icc s t, ‖x' r‖ ≤ K * ‖x r‖) : ‖x s‖ ≤ ‖x t‖ * Real.exp (K * (t - s)) := by
  have hm : MapsTo (fun r : ℝ => -r) (Icc (-t) (-s)) (Icc s t) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have := bound_forward (x := fun r => x (-r)) (x' := fun r => -x' (-r)) (K := K) (neg_le_neg hst)
    (fun r hr => by
      have := (h (-r) (hm hr)).scomp r (hasDerivAt_neg r).hasDerivWithinAt hm
      simpa [Function.comp_def] using this)
    (fun r hr => by simpa using hK (-r) (hm hr))
  simp only [neg_neg] at this
  convert this using 3
  ring

variable {A : ℝ → G →L[ℝ] G} {I : Set ℝ}

/-- `x` solves the linear system `x' = A x` at `t`. -/
def Sol (A : ℝ → G →L[ℝ] G) (I : Set ℝ) (x : ℝ → G) (t : ℝ) : Prop :=
  HasDerivWithinAt x (A t (x t)) I t

/-- A solution is bounded by its value at one point. -/
theorem sol_bound {K : ℝ} {s t : ℝ} (sub : uIcc s t ⊆ I) (hK : ∀ r ∈ uIcc s t, ‖A r‖ ≤ K)
    {x : ℝ → G} (hx : ∀ r ∈ uIcc s t, Sol A I x r) : ‖x t‖ ≤ ‖x s‖ * Real.exp (K * |t - s|) := by
  have hb : ∀ r ∈ uIcc s t, ‖A r (x r)‖ ≤ K * ‖x r‖ := fun r hr =>
    ((A r).le_opNorm _).trans (by gcongr; exact hK r hr)
  rcases le_total s t with h | h
  · rw [uIcc_of_le h] at *
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact bound_forward h (fun r hr => (hx r hr).mono sub) hb
  · rw [uIcc_of_ge h] at *
    rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    exact bound_backward h (fun r hr => (hx r hr).mono sub) hb

theorem sol_unique (hA : ContinuousOn A I) {s t : ℝ} (sub : uIcc s t ⊆ I) {x y : ℝ → G}
    (hx : ∀ r ∈ uIcc s t, Sol A I x r) (hy : ∀ r ∈ uIcc s t, Sol A I y r) (h : x s = y s) :
    x t = y t := by
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hA.mono sub)
  have := sol_bound sub hK (x := x - y) fun r hr => by
    have := (hx r hr).sub (hy r hr)
    rwa [← map_sub] at this
  rw [Pi.sub_apply, Pi.sub_apply, h, sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- On a compact interval the linear system can be solved from every point of the interval. The
solution exists for a short time by Picard; by Gronwall it is bounded, and so the length of the time
steps has a positive lower bound. -/
theorem linear_solution [CompleteSpace G] {a b : ℝ} (hA : ContinuousOn A (Icc a b)) {s : ℝ}
    (hs : s ∈ Icc a b) (p : G) :
    ∃ x : ℝ → G, x s = p ∧ ∀ t ∈ Icc a b, Sol A (Icc a b) x t := by
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K : ℝ≥0 := ⟨max K₀ 0, le_max_right _ _⟩
  have hK : ∀ r ∈ Icc a b, ‖A r‖ ≤ K := fun r hr => (hK₀ r hr).trans (le_max_left _ _)
  -- the bound of Gronwall
  let R : ℝ≥0 := ⟨‖p‖ * Real.exp (K * (b - a)), by positivity⟩
  let L : ℝ≥0 := K * (R + 1)
  let δ : ℝ := 1 / (2 * (L + 1))
  have hδ : 0 < δ := by positivity
  have hLδ : L * (2 * δ) ≤ 1 := by
    have : (L : ℝ) * (2 * δ) = L / (L + 1) := by simp only [δ]; field_simp
    rw [this]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  refine chain_exists (F := fun _ => G) (Good := Sol A (Icc a b)) (Adm := fun _ u => ‖u‖ ≤ R)
    ordConnected_Icc ?_ ?_ ?_ hs ?_ ?_
  · intro V W t ht h hV
    have e := h.self_of_nhdsWithin ht
    unfold Sol
    rw [← e]
    exact HasDerivWithinAt.congr_of_eventuallyEq hV (h.mono fun _ h => h.symm) e.symm
  · exact fun x _ => ⟨univ, isOpen_univ, trivial, fun V W s t hs ht hV hW h =>
      sol_unique hA (ordConnected_Icc.uIcc_subset hs.2 ht.2) hV hW h⟩
  · -- Picard, with a step that does not depend on the point
    intro x hx
    refine ⟨Ioo (x - δ) (x + δ), isOpen_Ioo, ordConnected_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
    intro s hs u hu
    let c := max a (x - δ)
    let d := min b (x + δ)
    have hsc : s ∈ Icc c d := ⟨max_le hs.2.1 hs.1.1.le, le_min hs.2.2 hs.1.2.le⟩
    have sub : Icc c d ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hP : IsPicardLindelof (fun t y => A t y) (⟨s, hsc⟩ : Icc c d) u 1 0 L K := by
      refine ⟨fun t ht => ?_, fun y _ => ?_, fun t ht y hy => ?_, ?_⟩
      · refine LipschitzWith.lipschitzOnWith ((A t).lipschitzWith.weaken ?_)
        exact hK t (sub ht)
      · exact (hA.mono sub).clm_apply continuousOn_const
      · have hy' : ‖y‖ ≤ R + 1 := by
          have h1 : ‖y - u‖ ≤ 1 := by simpa [dist_eq_norm] using hy
          have h2 : ‖y‖ ≤ ‖y - u‖ + ‖u‖ := by simpa using norm_add_le (y - u) u
          linarith
        refine ((A t).le_opNorm y).trans ?_
        push_cast [L]
        gcongr
        exact hK t (sub ht)
      · have h1 : max (d - s) (s - c) ≤ 2 * δ := by
          have e1 : d ≤ x + δ := min_le_right _ _
          have e2 : x - δ ≤ c := le_max_right _ _
          have := hs.1.1; have := hs.1.2
          exact max_le (by linarith) (by linarith)
        calc (L : ℝ) * max (d - s) (s - c) ≤ L * (2 * δ) := by gcongr
          _ ≤ 1 := hLδ
          _ = _ := by simp
    obtain ⟨y, hy, hd⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨y, hy, fun t ht => ?_⟩
    refine (hd t ⟨max_le ht.2.1 ht.1.1.le, le_min ht.2.2 ht.1.2.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht.1), self_mem_nhdsWithin] with r h1 h2
    exact ⟨max_le h2.1 h1.1.le, le_min h2.2 h1.2.le⟩
  · refine le_mul_of_one_le_right (norm_nonneg p) (Real.one_le_exp ?_)
    exact mul_nonneg K.2 (by linarith [hs.1, hs.2])
  · intro V hV t ht h
    have sub := ordConnected_Icc.uIcc_subset hs ht
    refine (sol_bound sub (fun r hr => hK r (sub hr)) h).trans ?_
    rw [hV]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg p)
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) K.2 <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- The solutions of a smooth linear system are smooth. -/
theorem sol_smooth (hI : UniqueDiffOn ℝ I) (hA : ContDiffOn ℝ ∞ A I) {x : ℝ → G}
    (hx : ∀ t ∈ I, Sol A I x t) : ContDiffOn ℝ ∞ x I := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.2 fun t ht => (hx t ht).continuousWithinAt
  | succ n ih =>
    push_cast
    rw [contDiffOn_succ_iff_derivWithin hI]
    refine ⟨fun t ht => (hx t ht).differentiableWithinAt, by simp, ?_⟩
    exact ((hA.of_le (by exact_mod_cast le_top)).clm_apply ih).congr fun t ht =>
      (hx t ht).derivWithin (hI t ht)

end ode

/-! ### Vectors and fields along a curve in a chart -/

open Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The components of a tangent vector. -/
def dn (e : OpenPartialHomeomorph M E) (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x

/-- The tangent vector at `x` with given components. -/
def up (e : OpenPartialHomeomorph M E) (x : M) : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x).inverse

section vectors

variable {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
include he

theorem up_symm {u : E} (hu : u ∈ e.target) : up e (e.symm u) = vec e u := chart_inverse he hu

theorem up_dn {x : M} (hx : x ∈ e.source) (v : TangentSpace 𝓘(ℝ, E) x) : up e x (dn e x v) = v := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  rw [up_symm he hu]
  exact congrArg (fun L => L v) (symm_comp_chart he hu)

theorem dn_up {x : M} (hx : x ∈ e.source) (w : E) : dn e x (up e x w) = w := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  rw [up_symm he hu]
  exact congrArg (fun L : E →L[ℝ] E => L w) (chart_comp_symm he hu)

theorem comp_chart {x : M} (hx : x ∈ e.source) (Y : Field E M) : comp e Y (e x) = dn e x (Y x) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  rw [e.right_inv hu, comp, VectorField.mpullback_apply, symm_inverse he hu]
  rfl

theorem tangentMap_symm {x : M} (hx : x ∈ e.source) (v : TangentSpace 𝓘(ℝ, E) x) :
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm
      (TotalSpace.mk' E (E := fun y : E => TangentSpace 𝓘(ℝ, E) y) (e x) (dn e x v)) =
    TotalSpace.mk' E (E := fun y : M => TangentSpace 𝓘(ℝ, E) y) x v := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm u (dn e (e.symm u) v) = v :=
    congrArg (fun L => L v) (symm_comp_chart he hu)
  conv_rhs => rw [← h]
  rw [e.right_inv hu]
  rfl

end vectors

section curve

variable (c : ℝ → M) (I : Set ℝ)

/-- The velocity `c'(t)`; at an end point of the interval it is the one-sided one. -/
def vel (t : ℝ) : TangentSpace 𝓘(ℝ, E) (c t) := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c I t (1 : ℝ)

/-- The field `V` along `c` is smooth at `t`. -/
def Sm (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)) (t : ℝ) : Prop :=
  ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
    (fun r => TotalSpace.mk' E (E := fun y : M => TangentSpace 𝓘(ℝ, E) y) (c r) (V r)) I t

/-- The components `V^k(t)` of a field along `c`. -/
def cp (e : OpenPartialHomeomorph M E) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)) (t : ℝ) : E :=
  dn e (c t) (V t)

variable {c I} {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
  (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I)
include he hc

theorem coord_smooth {t : ℝ} (ht : t ∈ I) (hx : c t ∈ e.source) :
    ContDiffWithinAt ℝ ∞ (fun r => e (c r)) I t :=
  contMDiffWithinAt_iff_contDiffWithinAt.1
    ((chart_smoothAt he hx).comp_contMDiffWithinAt t (hc t ht))

theorem near_source {t : ℝ} (ht : t ∈ I) (hx : c t ∈ e.source) :
    ∀ᶠ r in 𝓝[I] t, c r ∈ e.source :=
  (hc t ht).continuousWithinAt.eventually (e.open_source.mem_nhds hx)

/-- A field along `c` is smooth if and only if its components are. -/
theorem sm_iff {t : ℝ} (ht : t ∈ I) (hx : c t ∈ e.source)
    {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)} :
    Sm c I V t ↔ ContDiffWithinAt ℝ ∞ (cp c e V) I t := by
  constructor
  · intro h
    have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞ (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e)
        (⟨c t, V t⟩ : TangentBundle 𝓘(ℝ, E) M) :=
      ContMDiffAt.contMDiffAt_tangentMap (n := ∞) (chart_smoothAt he hx) (by simp)
    have h2 := h1.comp_contMDiffWithinAt t h
    have h3 := ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := ∞)) _).comp_contMDiffWithinAt
      t h2
    exact contMDiffWithinAt_iff_contDiffWithinAt.1 h3
  · intro h
    have hT : e (c t) ∈ e.target := e.map_source hx
    have h1 := ContMDiffAt.contMDiffAt_tangentMap (n := ∞) (m := ∞)
      (X := TotalSpace.mk' E (E := fun y : E => TangentSpace 𝓘(ℝ, E) y) (e (c t))
        (cp (E := E) c e V t))
      (symm_smoothAt he hT) (by simp)
    have h0 : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent ∞ (fun r =>
        TotalSpace.mk' E (E := fun y : E => TangentSpace 𝓘(ℝ, E) y) (e (c r))
          (cp (E := E) c e V r)) I t := by
      apply contMDiffWithinAt_totalSpace_iff.2
      refine ⟨contMDiffWithinAt_iff_contDiffWithinAt.2 (coord_smooth he hc ht hx), ?_⟩
      convert! contMDiffWithinAt_iff_contDiffWithinAt.2 h with y
      simp
    refine (h1.comp_contMDiffWithinAt t h0).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [near_source he hc ht hx] with r hr using (tangentMap_symm he hr (V r)).symm
    · exact (tangentMap_symm he hx (V t)).symm

/-- The components of `c'` are `dc^i/dt`. -/
theorem dn_vel {t : ℝ} (hI : UniqueDiffOn ℝ I) (ht : t ∈ I) (hx : c t ∈ e.source) :
    dn e (c t) (vel c I t) = derivWithin (fun r => e (c r)) I t := by
  have h1 := (chart_smoothAt he hx).mdifferentiableAt (by simp)
  have h2 := (hc t ht).mdifferentiableWithinAt (by simp)
  have h : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => e (c r)) I t =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (c t)).comp (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c I t) :=
    mfderiv_comp_mfderivWithin t h1 h2 (hI t ht).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) h).symm

end curve

/-! ### Step 1: the derivative along a curve -/

variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- `∇_v Y` at the point `x`, computed in the chart `e`. -/
def nab (e : OpenPartialHomeomorph M E) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (Y : Field E M) :
    TangentSpace 𝓘(ℝ, E) x :=
  up e x (fderiv ℝ (comp e Y) (e x) (dn e x v) + christ e (e x) (dn e x v) (comp e Y (e x)))

/-- `∇_v Y` for a tangent vector `v` at `x` and a field `Y` that is smooth near `x`. -/
def nabla (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (Y : Field E M) : TangentSpace 𝓘(ℝ, E) x :=
  nab (chartAt E x) x v Y

theorem conn_eq_nab {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : M} (hx : x ∈ e.source) (X Y : Field E M) :
    conn e X Y x = nab e x (X x) Y := by
  rw [nab, ← comp_chart he hx X]
  rfl

theorem nab_eq_nabla {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : M} (hx : x ∈ e.source)
    (v : TangentSpace 𝓘(ℝ, E) x) {Y : Field E M} (hY : SmoothAt Y x) :
    nab e x v Y = nabla x v Y := by
  obtain ⟨X, hX, rfl⟩ := exists_smoothAt v
  have he' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
  rw [nabla, ← conn_eq_nab he hx, ← conn_eq_nab he' (mem_chart_source E x)]
  exact conn_eq_conn he he' hx (mem_chart_source E x) hX hY

/-- `∇_v Y` is the Levi-Civita connection of `M`: it is the value `(∇_X Y)(x)` if `X(x) = v`. -/
theorem nabla_eq [T2Space M] {D : VF E M → VF E M → VF E M} (hD : IsLeviCivita D) (X Y : VF E M)
    (x : M) : nabla x (X.1 x) Y.1 = (D X Y).1 x := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
  rw [hD.eq_conn he (mem_chart_source E x), conn_eq_nab he (mem_chart_source E x)]
  rfl

section derivative

variable (c : ℝ → M) (I : Set ℝ)

/-- The smooth fields along `c`. The curve and the fields are written as functions on the line, but
only their values on `I` matter. -/
def FA := {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t) // ∀ t ∈ I, Sm c I V t}

/-- The formula `dV^k/dt + Γ_ij^k(c) (dc^i/dt) V^j` in a chart. -/
def cd (e : OpenPartialHomeomorph M E) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)) (t : ℝ) : E :=
  derivWithin (cp c e V) I t +
    christ e (e (c t)) (derivWithin (fun r => e (c r)) I t) (cp c e V t)

variable {c I}

theorem Sm.add {V W : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)} {t : ℝ} (hV : Sm c I V t)
    (hW : Sm c I W t) (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (ht : t ∈ I) :
    Sm c I (V + W) t := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c t)
  have hx := mem_chart_source E (c t)
  rw [sm_iff he hc ht hx] at *
  exact (hV.add hW).congr (fun r _ => map_add _ _ _) (map_add _ _ _)

theorem Sm.smul {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffWithinAt ℝ ∞ f I t) (hV : Sm c I V t)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (ht : t ∈ I) :
    Sm c I (fun r => f r • V r) t := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c t)
  have hx := mem_chart_source E (c t)
  rw [sm_iff he hc ht hx] at *
  exact (hf.smul hV).congr (fun r _ => map_smul _ _ _) (map_smul _ _ _)

/-- The rules of part (a) at the time `t`, for a map from fields along `c` to vectors at
`c(t)`. -/
structure RulesAt (c : ℝ → M) (I : Set ℝ) (t : ℝ) (A : FA (E := E) c I → TangentSpace 𝓘(ℝ, E) (c t)) :
    Prop where
  add : ∀ V W Z : FA (E := E) c I, (∀ r, Z.1 r = V.1 r + W.1 r) → A Z = A V + A W
  leibniz : ∀ (f : ℝ → ℝ), ContDiffOn ℝ ∞ f I → ∀ V Z : FA (E := E) c I, (∀ r, Z.1 r = f r • V.1 r) →
    A Z = derivWithin f I t • V.1 t + f t • A V
  restrict : ∀ (V : FA (E := E) c I) (Y : Field E M), (∀ᶠ r in 𝓝[I] t, V.1 r = Y (c r)) →
    (∀ᶠ x in 𝓝 (c t), SmoothAt Y x) → A V = nabla (c t) (vel c I t) Y

theorem cd_congr {e : OpenPartialHomeomorph M E} {V W : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)}
    {t : ℝ} (ht : t ∈ I) (h : ∀ᶠ r in 𝓝[I] t, V r = W r) : cd c I e V t = cd c I e W t := by
  have h1 : cp c e V =ᶠ[𝓝[I] t] cp c e W := h.mono fun r hr => congrArg (dn e (c r)) hr
  rw [cd, cd, h1.derivWithin_eq (h1.self_of_nhdsWithin ht), h1.self_of_nhdsWithin ht]

variable {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
  (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I)
  (hx : c t ∈ e.source)
include he hc hI ht hx

/-- The formula defines a map with the required properties: for `V = Y ∘ c` the chain rule gives
`dV^k/dt = (dc^i/dt) ∂_i Y^k`. -/
theorem rules_cd : RulesAt c I t (fun V => up e (c t) (cd c I e V.1 t)) := by
  have hd : ∀ V : FA (E := E) c I, DifferentiableWithinAt ℝ (cp c e V.1) I t := fun V =>
    ((sm_iff he hc ht hx).1 (V.2 t ht)).differentiableWithinAt (by simp)
  refine ⟨fun V W Z hZ => ?_, fun f hf V Z hZ => ?_, fun V Y hV hY => ?_⟩
  · have h : cp c e Z.1 = cp c e V.1 + cp c e W.1 := funext fun r => by
      rw [cp, hZ, map_add]; rfl
    have key : cd c I e Z.1 t = cd c I e V.1 t + cd c I e W.1 t := by
      rw [cd, cd, cd, h, derivWithin_add (hd V) (hd W), Pi.add_apply, map_add]
      abel
    exact (congrArg (up e (c t)) key).trans (map_add _ _ _)
  · have h : cp c e Z.1 = fun r => f r • cp c e V.1 r := funext fun r => by
      rw [cp, hZ, map_smul]; rfl
    have key : cd c I e Z.1 t = derivWithin f I t • cp c e V.1 t + f t • cd c I e V.1 t := by
      rw [cd, cd, h, derivWithin_fun_smul ((hf t ht).differentiableWithinAt (by simp)) (hd V),
        map_smul]
      module
    refine (congrArg (up e (c t)) key).trans ?_
    rw [map_add, map_smul, map_smul, cp, up_dn he hx]
  · have h : cp c e V.1 =ᶠ[𝓝[I] t] fun r => comp e Y (e (c r)) := by
      filter_upwards [hV, near_source he hc ht hx] with r h1 h2
      rw [comp_chart he h2, cp, h1]
    have hYc : DifferentiableAt ℝ (comp e Y) (e (c t)) :=
      (comp_smooth he (e.map_source hx)
        (by rw [e.left_inv hx]; exact hY.self_of_nhds)).differentiableAt (by simp)
    have hcd := (coord_smooth he hc ht hx).differentiableWithinAt (by simp)
    have hchain : derivWithin (fun r => comp e Y (e (c r))) I t =
        fderiv ℝ (comp e Y) (e (c t)) (derivWithin (fun r => e (c r)) I t) :=
      (hYc.hasFDerivAt.comp_hasDerivWithinAt t hcd.hasDerivWithinAt).derivWithin (hI t ht)
    rw [← nab_eq_nabla he hx _ hY.self_of_nhds, nab, dn_vel he hc hI ht hx, cd,
      h.derivWithin_eq (h.self_of_nhdsWithin ht), hchain, h.self_of_nhdsWithin ht]

omit he hI hx in
/-- Multiplying `V` by a smooth function that is `1` near `t` and `0` outside a small interval shows
that the value at `t` depends only on `V` near `t`. -/
theorem RulesAt.congr {A : FA c I → TangentSpace 𝓘(ℝ, E) (c t)} (hA : RulesAt c I t A)
    {V W : FA c I} (h : ∀ᶠ r in 𝓝[I] t, V.1 r = W.1 r) : A V = A W := by
  classical
  obtain ⟨O, hO, htO, hOV⟩ := mem_nhdsWithin.1 h
  obtain ⟨ψ, hψ1, hψO⟩ := exists_bump (E := ℝ) (M := ℝ) (hO.mem_nhds htO)
  -- the values outside `I` do not matter
  let f : ℝ → ℝ := I.indicator ψ.1
  have hfI : ∀ r ∈ I, f r = ψ.1 r := fun r hr => indicator_of_mem hr _
  have hf : ContDiffOn ℝ ∞ f I := (contMDiff_iff_contDiff.1 ψ.2).contDiffOn.congr hfI
  have hf1 : f =ᶠ[𝓝[I] t] fun _ => 1 := by
    filter_upwards [nhdsWithin_le_nhds hψ1, self_mem_nhdsWithin] with r h1 h2
    exact (hfI r h2).trans h1
  have hfd : derivWithin f I t = 0 := by
    rw [hf1.derivWithin_eq (hf1.self_of_nhdsWithin ht), derivWithin_fun_const]
  let Z : FA c I := ⟨fun r => f r • V.1 r, fun r hr => (V.2 r hr).smul (hf r hr) hc hr⟩
  have hZW : ∀ r, Z.1 r = f r • W.1 r := by
    intro r
    change f r • V.1 r = f r • W.1 r
    by_cases hr : r ∈ I
    · by_cases hr' : r ∈ tsupport ψ.1
      · rw [show V.1 r = W.1 r from hOV ⟨hψO hr', hr⟩]
      · rw [hfI r hr, image_eq_zero_of_notMem_tsupport hr', zero_smul, zero_smul]
    · rw [show f r = 0 from indicator_of_notMem hr _, zero_smul, zero_smul]
  have h1 := hA.leibniz f hf V Z fun r => rfl
  have h2 := hA.leibniz f hf W Z hZW
  rw [hfd, hf1.self_of_nhdsWithin ht, zero_smul, zero_add, one_smul] at h1 h2
  exact h1.symm.trans h2

omit he hI hx in
/-- The rules for a finite sum `Σ f_j W_j`. -/
theorem RulesAt.sum {A : FA c I → TangentSpace 𝓘(ℝ, E) (c t)} (hA : RulesAt c I t A)
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) I)
    (W : ι → FA c I) : ∃ Z : FA c I, (∀ r, Z.1 r = ∑ i ∈ s, f i r • (W i).1 r) ∧
      A Z = ∑ i ∈ s, (derivWithin (f i) I t • (W i).1 t + f i t • A (W i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he := fun x : M => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
    let Z : FA c I := ⟨fun r => 0, fun r hr =>
      (sm_iff (he (c r)) hc hr (mem_chart_source E (c r))).2
        ((contDiffWithinAt_const (c := (0 : E))).congr (fun _ _ => map_zero _) (map_zero _))⟩
    refine ⟨Z, fun r => rfl, ?_⟩
    have := hA.leibniz (fun _ => 0) contDiffOn_const Z Z fun r => (zero_smul ℝ _).symm
    rw [this, derivWithin_fun_const]
    simp
  | insert i s hi ih =>
    obtain ⟨Z, hZ, hAZ⟩ := ih
    let Y : FA c I := ⟨fun r => f i r • (W i).1 r, fun r hr => ((W i).2 r hr).smul (hf i r hr) hc hr⟩
    let Z' : FA c I := ⟨Y.1 + Z.1, fun r hr => (Y.2 r hr).add (Z.2 r hr) hc hr⟩
    refine ⟨Z', fun r => ?_, ?_⟩
    · rw [Finset.sum_insert hi, ← hZ]
      rfl
    · rw [Finset.sum_insert hi, ← hAZ, hA.add Y Z Z' fun _ => rfl,
        hA.leibniz (f i) (hf i) (W i) Y fun _ => rfl]

/-- There is at most one such map: near `t` we have `V = V^j ∂_j`, and the rules give
`V' = (dV^k/dt + Γ_ij^k (dc^i/dt) V^j) ∂_k`. -/
theorem RulesAt.eq_cd {A : FA c I → TangentSpace 𝓘(ℝ, E) (c t)} (hA : RulesAt c I t A)
    (V : FA c I) : A V = up e (c t) (cd c I e V.1 t) := by
  classical
  let b := Module.finBasis ℝ E
  obtain ⟨O, hO, htO, hOs⟩ := mem_nhdsWithin.1 (near_source he hc ht hx)
  obtain ⟨ψ, hψ1, hψO⟩ := exists_bump (E := ℝ) (M := ℝ) (hO.mem_nhds htO)
  have hψs : ContDiff ℝ ∞ ψ.1 := contMDiff_iff_contDiff.1 ψ.2
  have hsrc : ∀ r ∈ I, r ∈ tsupport ψ.1 → c r ∈ e.source := fun r hr h => hOs ⟨hψO h, hr⟩
  have hoff : ∀ r, r ∉ tsupport ψ.1 → ∀ᶠ r' in 𝓝[I] r, ψ.1 r' = 0 := fun r hr => by
    filter_upwards [nhdsWithin_le_nhds ((isClosed_tsupport ψ.1).isOpen_compl.mem_nhds hr)] with r' h
    exact image_eq_zero_of_notMem_tsupport h
  -- the fields `ψ ∂_j`
  let W : Fin (Module.finrank ℝ E) → FA c I := fun j =>
    ⟨fun r => ψ.1 r • up e (c r) (b j), fun r hr => by
      by_cases h : r ∈ tsupport ψ.1
      · refine Sm.smul (hψs.contDiffAt.contDiffWithinAt) ?_ hc hr
        refine (sm_iff he hc hr (hsrc r hr h)).2 ((contDiffWithinAt_const (c := b j)).congr_of_eventuallyEq
          ?_ (dn_up he (hsrc r hr h) _))
        filter_upwards [near_source he hc hr (hsrc r hr h)] with r' h' using dn_up he h' _
      · have he' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c r)
        refine (sm_iff he' hc hr (mem_chart_source E (c r))).2
          ((contDiffWithinAt_const (c := (0 : E))).congr_of_eventuallyEq ?_ ?_)
        · filter_upwards [hoff r h] with r' h'
          rw [cp, h', zero_smul, map_zero]
        · rw [cp, image_eq_zero_of_notMem_tsupport h, zero_smul, map_zero]⟩
  -- the functions `ψ V^j`
  let f : Fin (Module.finrank ℝ E) → ℝ → ℝ := fun j r => ψ.1 r * b.repr (cp c e V.1 r) j
  have hcoef : ∀ r ∈ I, c r ∈ e.source → ∀ j,
      ContDiffWithinAt ℝ ∞ (fun r => b.repr (cp c e V.1 r) j) I r := fun r hr h j =>
    ((b.coord j).toContinuousLinearMap.contDiff.contDiffAt).comp_contDiffWithinAt r
      ((sm_iff he hc hr h).1 (V.2 r hr))
  have hf : ∀ j, ContDiffOn ℝ ∞ (f j) I := by
    intro j r hr
    by_cases h : r ∈ tsupport ψ.1
    · exact hψs.contDiffAt.contDiffWithinAt.mul (hcoef r hr (hsrc r hr h) j)
    · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hoff r h] with r' h'
        simp only [f, h', zero_mul]
      · simp only [f, image_eq_zero_of_notMem_tsupport h, zero_mul]
  obtain ⟨Z, hZ, hAZ⟩ := hA.sum hc ht Finset.univ f hf W
  have h1 : ∀ᶠ r in 𝓝[I] t, ψ.1 r = 1 := nhdsWithin_le_nhds hψ1
  have h1t : ψ.1 t = 1 := hψ1.self_of_nhds
  have hVZ : ∀ᶠ r in 𝓝[I] t, V.1 r = Z.1 r := by
    filter_upwards [h1, near_source he hc ht hx] with r h h'
    rw [hZ]
    simp only [f, W, h, one_mul, one_smul]
    simp only [← map_smul, ← map_sum]
    rw [b.sum_repr, cp, up_dn he h']
  rw [hA.congr hc ht hVZ, hAZ, cd, map_add]
  have hVd : HasDerivWithinAt (cp c e V.1) (derivWithin (cp c e V.1) I t) I t :=
    (((sm_iff he hc ht hx).1 (V.2 t ht)).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hfd : ∀ j, derivWithin (f j) I t = b.repr (derivWithin (cp c e V.1) I t) j := by
    intro j
    have h2 : f j =ᶠ[𝓝[I] t] fun r => b.repr (cp c e V.1 r) j := by
      filter_upwards [h1] with r h
      simp only [f, h, one_mul]
    rw [h2.derivWithin_eq (h2.self_of_nhdsWithin ht)]
    exact ((b.coord j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hVd).derivWithin
      (hI t ht)
  -- `(∂_j)' = ∇_{c'} ∂_j = Γ_ij^k (dc^i/dt) ∂_k`
  have hW : ∀ j, A (W j) =
      up e (c t) (christ e (e (c t)) (derivWithin (fun r => e (c r)) I t) (b j)) := by
    intro j
    have h3 : ∀ᶠ x in 𝓝 (c t), SmoothAt (field e fun _ => b j) x := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      have := field_smooth he (e.map_source hy) (V := fun _ => b j) contDiffAt_const
      rwa [e.left_inv hy] at this
    rw [hA.restrict (W j) (field e fun _ => b j) (by
      filter_upwards [h1] with r h
      change ψ.1 r • _ = _
      rw [h, one_smul]
      rfl) h3, ← nab_eq_nabla he hx _ h3.self_of_nhds, nab, dn_vel he hc hI ht hx]
    have h4 : comp e (field e fun _ => b j) =ᶠ[𝓝 (e (c t))] fun _ => b j := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with u hu using comp_field he hu _
    rw [h4.fderiv_eq, h4.self_of_nhds, fderiv_fun_const]
    simp
  have hWt : ∀ j, (W j).1 t = up e (c t) (b j) := fun j => by
    change ψ.1 t • _ = _
    rw [h1t, one_smul]
  simp only [hW, hWt, hfd, Finset.sum_add_distrib]
  simp only [f, h1t, one_mul, ← map_smul, ← map_sum, b.sum_repr]

/-- The derivative of a smooth field along `c` is smooth. -/
theorem cd_smooth {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)} (hV : Sm c I V t) :
    ContDiffWithinAt ℝ ∞ (cd c I e V) I t := by
  have hcs := coord_smooth he hc ht hx
  have hVs := (sm_iff he hc ht hx).1 hV
  have hd : ∀ {g : ℝ → E}, ContDiffWithinAt ℝ ∞ g I t → ContDiffWithinAt ℝ ∞ (derivWithin g I) I t :=
    fun hg => (hg.fderivWithin_right (m := ∞) hI (by simp) ht).clm_apply contDiffWithinAt_const
  exact (hd hVs).add ((((christ_smooth he (e.map_source hx)).comp_contDiffWithinAt t hcs).clm_apply
    (hd hcs)).clm_apply hVs)

end derivative

section derivative

variable {c : ℝ → M} {I : Set ℝ} {e : OpenPartialHomeomorph M E}

/-- The derivative along the curve: in each chart it is given by the formula. -/
def covD (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I) (V : FA (E := E) c I) :
    FA (E := E) c I :=
  ⟨fun t => up (chartAt E (c t)) (c t) (cd c I (chartAt E (c t)) V.1 t), fun t ht => by
    have he := fun x : M => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
    have hx := fun x : M => mem_chart_source E x
    refine (sm_iff (he (c t)) hc ht (hx _)).2
      ((cd_smooth (he (c t)) hc hI ht (hx _) (V.2 t ht)).congr_of_eventuallyEq ?_ ?_)
    · filter_upwards [near_source (he (c t)) hc ht (hx _), self_mem_nhdsWithin] with r hr hrI
      rw [cp, (rules_cd (he (c r)) hc hI hrI (hx _)).eq_cd (he (c t)) hc hI hrI hr V,
        dn_up (he (c t)) hr]
    · rw [cp, dn_up (he (c t)) (hx _)]⟩

/-- The three rules of (a) for a map from fields along `c` to fields along `c`. -/
def IsDerivAlong (c : ℝ → M) (I : Set ℝ) (D : FA (E := E) c I → FA (E := E) c I) : Prop :=
  ∀ t ∈ I, RulesAt c I t fun V => (D V).1 t

theorem covD_rules (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I) :
    IsDerivAlong c I (covD hc hI) := fun t ht =>
  rules_cd (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c t)) hc hI ht
    (mem_chart_source E (c t))

/-! ### Step 2: the product rule -/

theorem inner_dn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {x : M} (hx : x ∈ e.source)
    (v w : TangentSpace 𝓘(ℝ, E) x) : (inner ℝ v w : ℝ) = gram e (e x) (dn e x v) (dn e x w) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ e.target, e.symm u = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  rw [e.right_inv hu, gram_apply, ← up_symm he hu, up_dn he hx, up_dn he hx]

set_option synthInstance.maxHeartbeats 200000 in
theorem inner_deriv (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) {t : ℝ} (ht : t ∈ I)
    (hx : c t ∈ e.source) {V W : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)} (hV : Sm c I V t)
    (hW : Sm c I W t) : HasDerivWithinAt (fun r => (inner ℝ (V r) (W r) : ℝ))
      (inner ℝ (up e (c t) (cd c I e V t)) (W t) + inner ℝ (V t) (up e (c t) (cd c I e W t))) I t := by
  have hu := e.map_source hx
  have dV := (((sm_iff he hc ht hx).1 hV).differentiableWithinAt (by simp)).hasDerivWithinAt
  have dW := (((sm_iff he hc ht hx).1 hW).differentiableWithinAt (by simp)).hasDerivWithinAt
  have dc := ((coord_smooth he hc ht hx).differentiableWithinAt (by simp)).hasDerivWithinAt
  -- `d/dt g_ij(c) = (dc^k/dt) ∂_k g_ij`
  have dg := ((gram_smooth he hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t dc
  have d := (dg.clm_apply dV).clm_apply dW
  have hE : ∀ r, c r ∈ e.source → (inner ℝ (V r) (W r) : ℝ) =
      gram e (e (c r)) (cp c e V r) (cp c e W r) := fun r hr => inner_dn he hr _ _
  refine (d.congr_of_eventuallyEq ((near_source he hc ht hx).mono hE) (hE t hx)).congr_deriv ?_
  have hm := christ_metric he hu (derivWithin (fun r => e (c r)) I t) (cp c e V t) (cp c e W t)
  rw [inner_dn he hx, inner_dn he hx, dn_up he hx, dn_up he hx]
  change _ = gram e (e (c t)) (cd c I e V t) (cp c e W t) +
    gram e (e (c t)) (cp c e V t) (cd c I e W t)
  simp only [cd, map_add, add_apply, Function.comp_apply]
  linarith

/-! ### Step 3: parallel fields -/

/-- `V` is smooth near `t` and `V'(t) = 0`. -/
def Par (c : ℝ → M) (I : Set ℝ) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)) (t : ℝ) : Prop :=
  (∀ᶠ r in 𝓝[I] t, Sm c I V r) ∧
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, c t ∈ e.source ∧ cd c I e V t = 0

/-- A field that is smooth near `t` agrees near `t` with a field that is smooth on `I`. -/
theorem exists_FA (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) {t : ℝ}
    {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)} (hV : ∀ᶠ r in 𝓝[I] t, Sm c I V r) :
    ∃ W : FA c I, ∀ᶠ r in 𝓝[I] t, V r = W.1 r := by
  obtain ⟨O, hO, htO, hOV⟩ := mem_nhdsWithin.1 hV
  obtain ⟨ψ, hψ1, hψO⟩ := exists_bump (E := ℝ) (M := ℝ) (hO.mem_nhds htO)
  refine ⟨⟨fun r => ψ.1 r • V r, fun r hr => ?_⟩, ?_⟩
  · by_cases h : r ∈ tsupport ψ.1
    · exact Sm.smul (contMDiff_iff_contDiff.1 ψ.2).contDiffAt.contDiffWithinAt (hOV ⟨hψO h, hr⟩) hc hr
    · have he' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c r)
      refine (sm_iff he' hc hr (mem_chart_source E (c r))).2
        ((contDiffWithinAt_const (c := (0 : E))).congr_of_eventuallyEq ?_ ?_)
      · filter_upwards [nhdsWithin_le_nhds
          ((isClosed_tsupport ψ.1).isOpen_compl.mem_nhds h)] with r' h'
        rw [cp, image_eq_zero_of_notMem_tsupport h', zero_smul, map_zero]
      · rw [cp, image_eq_zero_of_notMem_tsupport h, zero_smul, map_zero]
  · filter_upwards [nhdsWithin_le_nhds hψ1] with r hr
    rw [hr, Pi.one_apply, one_smul]

/-- `V' = 0` may be checked in every chart. -/
theorem Par.cd_eq_zero (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I)
    {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)} {t : ℝ} (ht : t ∈ I) (h : Par c I V t)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hx : c t ∈ e.source) : cd c I e V t = 0 := by
  obtain ⟨hV, e', he', hx', h0⟩ := h
  obtain ⟨W, hW⟩ := exists_FA hc hV
  rw [cd_congr ht hW] at h0 ⊢
  have := (rules_cd he' hc hI ht hx').eq_cd he hc hI ht hx W
  rw [h0, map_zero] at this
  rw [← dn_up he hx (cd c I e W.1 t), ← this, map_zero]

theorem par_iff (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I)
    (V : FA (E := E) c I) {t : ℝ} (ht : t ∈ I) : Par c I V.1 t ↔ (covD hc hI V).1 t = 0 := by
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c t)
  have hx := mem_chart_source E (c t)
  constructor
  · intro h
    exact (congrArg (up (chartAt E (c t)) (c t)) (h.cd_eq_zero hc hI ht he hx)).trans (map_zero _)
  · intro h
    refine ⟨eventually_mem_nhdsWithin.mono V.2, _, he, hx, ?_⟩
    rw [← dn_up he hx (cd c I _ V.1 t)]
    exact (congrArg (dn (chartAt E (c t)) (c t)) h).trans (map_zero _)

/-- The matrix `-A_j^k(t) = -Γ_ij^k(c) dc^i/dt` of the linear system. -/
def mat (c : ℝ → M) (I : Set ℝ) (e : OpenPartialHomeomorph M E) (t : ℝ) : E →L[ℝ] E :=
  -christ e (e (c t)) (derivWithin (fun r => e (c r)) I t)

theorem mat_smooth (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I)
    (hx : c t ∈ e.source) : ContDiffWithinAt ℝ ∞ (mat c I e) I t := by
  have hcs := coord_smooth he hc ht hx
  exact (((christ_smooth he (e.map_source hx)).comp_contDiffWithinAt t hcs).clm_apply
    ((hcs.fderivWithin_right (m := ∞) hI (by simp) ht).clm_apply contDiffWithinAt_const)).neg

/-- In a chart `V' = 0` is a linear system. -/
theorem sol_iff (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I)
    (hx : c t ∈ e.source) {V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)} (hV : Sm c I V t) :
    cd c I e V t = 0 ↔ Sol (mat c I e) I (cp c e V) t := by
  have d := (((sm_iff he hc ht hx).1 hV).differentiableWithinAt (by simp)).hasDerivWithinAt
  constructor
  · intro h
    exact d.congr_deriv (eq_neg_of_add_eq_zero_left h)
  · intro h
    rw [cd, h.derivWithin (hI t ht)]
    exact neg_add_cancel _

/-- An interval around `x` in `I` lies between two points of `I` near `x`. -/
theorem small_interval (hO : I.OrdConnected) {x : ℝ} (hx : x ∈ I) {S : Set ℝ} (hS : S ∈ 𝓝[I] x) :
    ∃ a b : ℝ, Icc a b ⊆ S ∩ I ∧ ∃ N : Set ℝ, IsOpen N ∧ N.OrdConnected ∧ x ∈ N ∧
      N ∩ I ⊆ Icc a b := by
  obtain ⟨O, hOo, hxO, hOS⟩ := mem_nhdsWithin.1 hS
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hOo x hxO
  have right : ∃ b β : ℝ, x ≤ b ∧ b < x + ε ∧ b ∈ I ∧ x < β ∧ ∀ t ∈ I, t < β → t ≤ b := by
    by_cases h : ∃ y ∈ I, x < y
    · obtain ⟨y, hy, hxy⟩ := h
      have h1 : x < min y (x + ε / 2) := lt_min hxy (by linarith)
      exact ⟨min y (x + ε / 2), min y (x + ε / 2), h1.le,
        (min_le_right _ _).trans_lt (by linarith), hO.out hx hy ⟨h1.le, min_le_left _ _⟩, h1,
        fun t _ ht => ht.le⟩
    · push Not at h
      exact ⟨x, x + 1, le_rfl, by linarith, hx, by linarith, fun t ht _ => h t ht⟩
  have left : ∃ a α : ℝ, a ≤ x ∧ x - ε < a ∧ a ∈ I ∧ α < x ∧ ∀ t ∈ I, α < t → a ≤ t := by
    by_cases h : ∃ y ∈ I, y < x
    · obtain ⟨y, hy, hxy⟩ := h
      have h1 : max y (x - ε / 2) < x := max_lt hxy (by linarith)
      exact ⟨max y (x - ε / 2), max y (x - ε / 2), h1.le,
        lt_of_lt_of_le (by linarith) (le_max_right _ _), hO.out hy hx ⟨le_max_left _ _, h1.le⟩, h1,
        fun t _ ht => ht.le⟩
    · push Not at h
      exact ⟨x, x - 1, le_rfl, by linarith, hx, by linarith, fun t ht _ => h t ht⟩
  obtain ⟨b, β, hb, hbε, hbI, hβ, hbt⟩ := right
  obtain ⟨a, α, ha, haε, haI, hα, hat⟩ := left
  refine ⟨a, b, fun t ht => ?_, Ioo α β, isOpen_Ioo, ordConnected_Ioo, ⟨hα, hβ⟩, fun t ht =>
    ⟨hat t ht.2 ht.1.1, hbt t ht.2 ht.1.2⟩⟩
  have htI := hO.out haI hbI ht
  refine ⟨hOS ⟨hεO ?_, htI⟩, htI⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

section interval

variable (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I) (hI : UniqueDiffOn ℝ I) (hO : I.OrdConnected)
include hc hI hO

/-- On an interval on which the curve lies in one chart, a parallel field is determined by one of
its values. -/
theorem par_unique_local : ∀ x ∈ I, ∃ N : Set ℝ, IsOpen N ∧ x ∈ N ∧
    ∀ (V W : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)) s t, s ∈ N ∩ I → t ∈ N ∩ I →
      (∀ r ∈ uIcc s t, Par c I V r) → (∀ r ∈ uIcc s t, Par c I W r) → V s = W s → V t = W t := by
  intro x hx
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c x)
  have hs := near_source he hc hx (mem_chart_source E (c x))
  generalize chartAt E (c x) = e at he hs
  obtain ⟨a, b, hab, N, hN, hNo, hxN, hNab⟩ := small_interval hO hx hs
  refine ⟨N, hN, hxN, fun V W s t hs ht hV hW h => ?_⟩
  have sub : uIcc s t ⊆ I := hO.uIcc_subset hs.2 ht.2
  have src : ∀ r ∈ uIcc s t, c r ∈ e.source := fun r hr =>
    (hab (hNab ⟨hNo.uIcc_subset hs.1 ht.1 hr, sub hr⟩)).1
  have hsol : ∀ V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t), (∀ r ∈ uIcc s t, Par c I V r) →
      ∀ r ∈ uIcc s t, Sol (mat c I e) (uIcc s t) (cp c e V) r := fun V hV r hr =>
    ((sol_iff he hc hI (sub hr) (src r hr) ((hV r hr).1.self_of_nhdsWithin (sub hr))).1
      ((hV r hr).cd_eq_zero hc hI (sub hr) he (src r hr))).mono sub
  have hA : ContinuousOn (mat c I e) (uIcc s t) := fun r hr =>
    (mat_smooth he hc hI (sub hr) (src r hr)).continuousWithinAt.mono sub
  have key : cp c e V t = cp c e W t :=
    sol_unique hA Subset.rfl (hsol V hV) (hsol W hW) (congrArg (dn e (c s)) h)
  have ht' := src t right_mem_uIcc
  rw [← up_dn he ht' (V t), ← up_dn he ht' (W t)]
  exact congrArg (up e (c t)) key

/-- On a small interval the equation `V' = 0` can be solved from every point. -/
theorem par_exists_local : ∀ x ∈ I, ∃ N : Set ℝ, IsOpen N ∧ N.OrdConnected ∧ x ∈ N ∧
    ∀ s ∈ N ∩ I, ∀ u : TangentSpace 𝓘(ℝ, E) (c s), True →
      ∃ W : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t), W s = u ∧ ∀ t ∈ N ∩ I, Par c I W t := by
  intro x hx
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (c x)
  have hs := near_source he hc hx (mem_chart_source E (c x))
  generalize chartAt E (c x) = e at he hs
  obtain ⟨a, b, hab, N, hN, hNo, hxN, hNab⟩ := small_interval hO hx hs
  refine ⟨N, hN, hNo, hxN, fun s hs u _ => ?_⟩
  have hA : ContinuousOn (mat c I e) (Icc a b) := fun r hr =>
    (mat_smooth he hc hI (hab hr).2 (hab hr).1).continuousWithinAt.mono fun r hr => (hab hr).2
  obtain ⟨y, hy, hsol⟩ := linear_solution hA (hNab hs) (dn e (c s) u)
  have src : ∀ r ∈ N ∩ I, c r ∈ e.source := fun r hr => (hab (hNab hr)).1
  have nh : ∀ t ∈ N ∩ I, ∀ᶠ r in 𝓝[I] t, r ∈ N ∩ I := fun t ht => by
    filter_upwards [nhdsWithin_le_nhds (hN.mem_nhds ht.1), self_mem_nhdsWithin] with r h1 h2
      using ⟨h1, h2⟩
  have hsol' : ∀ t ∈ N ∩ I, Sol (mat c I e) I y t := fun t ht =>
    (hsol t (hNab ht)).mono_of_mem_nhdsWithin ((nh t ht).mono fun r hr => hNab hr)
  -- the solution is smooth
  have hys : ContDiffOn ℝ ∞ y (N ∩ I) := by
    refine sol_smooth (A := mat c I e) ?_ (fun t (ht : t ∈ N ∩ I) =>
      (mat_smooth he hc hI ht.2 (src t ht)).mono inter_subset_right)
      (fun t ht => (hsol' t ht).mono inter_subset_right)
    rw [inter_comm]
    exact hI.inter hN
  have hcp : ∀ r ∈ N ∩ I, cp c e (fun r => up e (c r) (y r)) r = y r := fun r hr =>
    dn_up he (src r hr) _
  have hSm : ∀ t ∈ N ∩ I, Sm c I (fun r => up e (c r) (y r)) t := fun t ht =>
    (sm_iff he hc ht.2 (src t ht)).2 (((hys t ht).mono_of_mem_nhdsWithin (nh t ht)).congr_of_eventuallyEq
      ((nh t ht).mono hcp) (hcp t ht))
  refine ⟨fun r => up e (c r) (y r), ?_, fun t ht =>
    ⟨(nh t ht).mono hSm, e, he, src t ht, ?_⟩⟩
  · change up e (c s) (y s) = u
    rw [hy, up_dn he (src s hs)]
  · refine (sol_iff he hc hI ht.2 (src t ht) (hSm t ht)).2 ?_
    have h := (hsol' t ht).congr_of_eventuallyEq ((nh t ht).mono hcp) (hcp t ht)
    unfold Sol
    rw [hcp t ht]
    exact h

/-- For `t₀ ∈ I` and `v` there is exactly one parallel field along `c` with `V(t₀) = v`. -/
theorem parallel_field {t₀ : ℝ} (h₀ : t₀ ∈ I) (v : TangentSpace 𝓘(ℝ, E) (c t₀)) :
    ∃ V : FA c I, (∀ t ∈ I, (covD hc hI V).1 t = 0) ∧ V.1 t₀ = v := by
  obtain ⟨V, hV, h⟩ := chain_exists (Good := Par c I) (Adm := fun _ _ => True) hO
    (fun V W t ht h ⟨h1, e, he, hx, h2⟩ => ⟨by
      filter_upwards [eventually_eventually_nhdsWithin.2 h, h1, self_mem_nhdsWithin] with r hr h1 hrI
      exact h1.congr_of_eventuallyEq
        (hr.mono fun q hq => congrArg (TotalSpace.mk' E (c q)) hq.symm)
        (congrArg (TotalSpace.mk' E (c r)) (hr.self_of_nhdsWithin hrI).symm),
      e, he, hx, (cd_congr ht h).symm.trans h2⟩)
    (par_unique_local hc hI hO) (par_exists_local hc hI hO) h₀ (v := v) trivial
    (fun _ _ _ _ _ => trivial)
  let W : FA c I := ⟨V, fun t ht => (h t ht).1.self_of_nhdsWithin ht⟩
  exact ⟨W, fun t ht => (par_iff hc hI W ht).1 (h t ht), hV⟩

theorem parallel_unique {V W : FA (E := E) c I} (hV : ∀ t ∈ I, (covD hc hI V).1 t = 0)
    (hW : ∀ t ∈ I, (covD hc hI W).1 t = 0) {t₀ : ℝ} (h₀ : t₀ ∈ I) (h : V.1 t₀ = W.1 t₀) {t : ℝ}
    (ht : t ∈ I) : V.1 t = W.1 t :=
  have sub := hO.uIcc_subset h₀ ht
  chain_unique (par_unique_local hc hI hO) sub (fun r hr => (par_iff hc hI V (sub hr)).2 (hV r (sub hr)))
    (fun r hr => (par_iff hc hI W (sub hr)).2 (hW r (sub hr))) h

/-! ### Step 4: parallel transport -/

/-- `V(a) ↦ V(b)` is linear, bijective and preserves inner products. -/
theorem transport {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∃ P : TangentSpace 𝓘(ℝ, E) (c a) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (c b),
      (∀ V : FA c I, (∀ t ∈ I, (covD hc hI V).1 t = 0) → P (V.1 a) = V.1 b) ∧
      ∀ v w, (inner ℝ (P v) (P w) : ℝ) = inner ℝ v w := by
  have he := fun x : M => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
  -- sums and multiples of parallel fields are parallel
  have comb : ∀ (r : ℝ) (V W : FA c I), (∀ t ∈ I, (covD hc hI V).1 t = 0) →
      (∀ t ∈ I, (covD hc hI W).1 t = 0) → ∃ Z : FA c I, (∀ t, Z.1 t = r • V.1 t + W.1 t) ∧
        ∀ t ∈ I, (covD hc hI Z).1 t = 0 := by
    intro r V W hV hW
    let Y : FA c I := ⟨fun t => r • V.1 t, fun t ht =>
      Sm.smul (f := fun _ => r) contDiffWithinAt_const (V.2 t ht) hc ht⟩
    let Z : FA c I := ⟨Y.1 + W.1, fun t ht => (Y.2 t ht).add (W.2 t ht) hc ht⟩
    refine ⟨Z, fun t => rfl, fun t ht => ?_⟩
    have hR := covD_rules hc hI t ht
    have h1 := hR.add Y W Z fun _ => rfl
    have h2 := hR.leibniz (fun _ => r) contDiffOn_const V Y fun _ => rfl
    simp only [hV t ht, smul_zero, derivWithin_fun_const, zero_smul, add_zero] at h2
    simp only [h2, hW t ht, add_zero] at h1
    exact h1
  -- the linear map from one point to another
  have lin : ∀ a ∈ I, ∀ b, b ∈ I → ∃ P : TangentSpace 𝓘(ℝ, E) (c a) →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (c b),
      ∀ V : FA c I, (∀ t ∈ I, (covD hc hI V).1 t = 0) → P (V.1 a) = V.1 b := by
    intro a ha b hb
    choose F hF hFa using fun v => parallel_field hc hI hO ha v
    refine ⟨{ toFun := fun v => (F v).1 b, map_add' := fun v w => ?_, map_smul' := fun r v => ?_ },
      fun V hV => parallel_unique hc hI hO (hF _) hV ha (hFa _) hb⟩
    · obtain ⟨Z, hZ, hZp⟩ := comb 1 (F v) (F w) (hF v) (hF w)
      have := parallel_unique hc hI hO (hF (v + w)) hZp ha (by rw [hZ, hFa, hFa, hFa, one_smul]) hb
      rw [this, hZ, one_smul]
    · obtain ⟨Z₀, hZ₀, hZp₀⟩ := comb (-1) (F v) (F v) (hF v) (hF v)
      obtain ⟨Z, hZ, hZp⟩ := comb r (F v) Z₀ (hF v) hZp₀
      have := parallel_unique hc hI hO (hF (r • v)) hZp ha (by
        rw [hZ, hZ₀, hFa, hFa]; module) hb
      rw [this, hZ, hZ₀, RingHom.id_apply]
      module
  obtain ⟨P, hP⟩ := lin a ha b hb
  -- the same construction from `b` to `a` gives the inverse
  obtain ⟨Q, hQ⟩ := lin b hb a ha
  refine ⟨LinearEquiv.ofLinearMap P Q (LinearMap.ext fun w => ?_) (LinearMap.ext fun v => ?_), hP, ?_⟩
  · obtain ⟨V, hV, rfl⟩ := parallel_field hc hI hO hb w
    change P (Q _) = _
    rw [hQ V hV, hP V hV]
    rfl
  · obtain ⟨V, hV, rfl⟩ := parallel_field hc hI hO ha v
    change Q (P _) = _
    rw [hP V hV, hQ V hV]
    rfl
  · intro v w
    obtain ⟨V, hV, rfl⟩ := parallel_field hc hI hO ha v
    obtain ⟨W, hW, rfl⟩ := parallel_field hc hI hO ha w
    change (inner ℝ (P _) (P _) : ℝ) = _
    rw [hP V hV, hP W hW]
    -- `⟨V, W⟩' = 0`
    have hd : ∀ t ∈ I, HasDerivWithinAt (fun r => (inner ℝ (V.1 r) (W.1 r) : ℝ)) 0 I t := by
      intro t ht
      have h := inner_deriv (he (c t)) hc ht (mem_chart_source E (c t)) (V.2 t ht) (W.2 t ht)
      have h1 := hV t ht
      have h2 := hW t ht
      change up (chartAt E (c t)) (c t) (cd c I (chartAt E (c t)) V.1 t) = 0 at h1
      change up (chartAt E (c t)) (c t) (cd c I (chartAt E (c t)) W.1 t) = 0 at h2
      rwa [h1, h2, inner_zero_left, inner_zero_right, add_zero] at h
    exact hO.convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun t ht => (hd t ht).differentiableWithinAt)
      (fun t ht => by
        rw [(hd t ht).hasFDerivWithinAt.fderivWithin (hI t ht)]
        ext; simp) hb ha

end interval

end derivative

/-! ### Step 5: mixed derivatives -/

section surface

variable (f : ℝ → ℝ → M) (U : Set (ℝ × ℝ))

/-- `∂_t f` at `(s, t)`. -/
def dt (s t : ℝ) : TangentSpace 𝓘(ℝ, E) (f s t) := vel (f s) {t | (s, t) ∈ U} t

/-- `∂_s f` at `(s, t)`. -/
def ds (s t : ℝ) : TangentSpace 𝓘(ℝ, E) (f s t) := vel (fun s => f s t) {s | (s, t) ∈ U} s

variable {f U} (hU : IsOpen U)
  (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun p : ℝ × ℝ => f p.1 p.2) U)
include hU hf

theorem coord_surface {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : ℝ × ℝ} (hp : p ∈ U)
    (hx : f p.1 p.2 ∈ e.source) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => e (f p.1 p.2)) p :=
  contMDiffAt_iff_contDiffAt.1 ((chart_smoothAt he hx).comp p (hf.contMDiffAt (hU.mem_nhds hp)))

theorem open_s (t : ℝ) : IsOpen {s | (s, t) ∈ U} := hU.preimage (by fun_prop)
theorem open_t (s : ℝ) : IsOpen {t | (s, t) ∈ U} := hU.preimage (by fun_prop)

theorem smooth_s (t : ℝ) : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => f s t) {s | (s, t) ∈ U} :=
  hf.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (s, t)).contDiffOn)
    fun _ h => h

theorem smooth_t (s : ℝ) : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (f s) {t | (s, t) ∈ U} :=
  hf.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (s, t)).contDiffOn)
    fun _ h => h

variable {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
include he

theorem dn_dt {s t : ℝ} (hp : (s, t) ∈ U) (hx : f s t ∈ e.source) :
    dn e (f s t) (dt f U s t) = fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (0, 1) := by
  have ho := open_t hU hf s
  have h := dn_vel he (smooth_t hU hf s) ho.uniqueDiffOn (t := t) hp hx
  refine h.trans ?_
  have d := ((coord_surface hU hf he hp hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  exact d.hasDerivWithinAt.derivWithin (ho.uniqueDiffOn t hp)

theorem dn_ds {s t : ℝ} (hp : (s, t) ∈ U) (hx : f s t ∈ e.source) :
    dn e (f s t) (ds f U s t) = fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (1, 0) := by
  have ho := open_s hU hf t
  have h := dn_vel he (smooth_s hU hf t) ho.uniqueDiffOn (t := s) hp hx
  refine h.trans ?_
  have d := ((coord_surface hU hf he hp hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  exact d.hasDerivWithinAt.derivWithin (ho.uniqueDiffOn s hp)

/-- `∂_t f` is a smooth field along `s ↦ f(s, t)`. -/
theorem cp_dt {s t : ℝ} (hp : (s, t) ∈ U) (hx : f s t ∈ e.source) :
    cp (fun s => f s t) e (fun s => dt f U s t) =ᶠ[𝓝[{s | (s, t) ∈ U}] s]
      fun s => fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (0, 1) := by
  filter_upwards [near_source he (smooth_s hU hf t) hp hx, self_mem_nhdsWithin] with r h1 h2
    using dn_dt hU hf he h2 h1

theorem cp_ds {s t : ℝ} (hp : (s, t) ∈ U) (hx : f s t ∈ e.source) :
    cp (f s) e (fun t => ds f U s t) =ᶠ[𝓝[{t | (s, t) ∈ U}] t]
      fun t => fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (1, 0) := by
  filter_upwards [near_source he (smooth_t hU hf s) hp hx, self_mem_nhdsWithin] with r h1 h2
    using dn_ds hU hf he h2 h1

omit he in
theorem dt_smooth (t : ℝ) : ∀ s ∈ {s | (s, t) ∈ U},
    Sm (fun s => f s t) {s | (s, t) ∈ U} (fun s => dt (E := E) f U s t) s := by
  intro s hs
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (f s t)
  have hx := mem_chart_source E (f s t)
  have hF := (coord_surface hU hf he (p := (s, t)) hs hx).fderiv_right (m := ∞) (by simp)
  have h1 := (hF.comp s (by fun_prop : ContDiffAt ℝ ∞ (fun s : ℝ => (s, t)) s)).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))
  have h2 := cp_dt hU hf he hs hx
  exact (sm_iff he (smooth_s hU hf t) hs hx).2
    (h1.contDiffWithinAt.congr_of_eventuallyEq h2 (h2.self_of_nhdsWithin hs))

omit he in
theorem ds_smooth (s : ℝ) : ∀ t ∈ {t | (s, t) ∈ U},
    Sm (f s) {t | (s, t) ∈ U} (fun t => ds (E := E) f U s t) t := by
  intro t ht
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (f s t)
  have hx := mem_chart_source E (f s t)
  have hF := (coord_surface hU hf he (p := (s, t)) ht hx).fderiv_right (m := ∞) (by simp)
  have h1 := (hF.comp t (by fun_prop : ContDiffAt ℝ ∞ (fun t : ℝ => (s, t)) t)).clm_apply
    (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ))))
  have h2 := cp_ds hU hf he ht hx
  exact (sm_iff he (smooth_t hU hf s) ht hx).2
    (h1.contDiffWithinAt.congr_of_eventuallyEq h2 (h2.self_of_nhdsWithin ht))

/-- In a chart the components of `D_s ∂_t f` are `∂_s ∂_t f^k + Γ_ij^k(f) ∂_s f^i ∂_t f^j`. -/
theorem cd_dt {s t : ℝ} (hp : (s, t) ∈ U) (hx : f s t ∈ e.source) :
    cd (fun s => f s t) {s | (s, t) ∈ U} e (fun s => dt f U s t) s =
      fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (1, 0) (0, 1) +
      christ e (e (f s t)) (fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (1, 0))
        (fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (0, 1)) := by
  have ho := open_s hU hf t
  have hF := (coord_surface hU hf he hp hx).fderiv_right (m := ∞) (by simp)
  have hE := cp_dt hU hf he hp hx
  have d : HasDerivAt (fun s => fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (0, 1))
      (fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (1, 0) (0, 1)) s := by
    have hg : HasDerivAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    have hk := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hg
    exact (ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt s hk
  have h1 : derivWithin (cp (fun s => f s t) e (fun s => dt f U s t)) {s | (s, t) ∈ U} s = _ :=
    (d.hasDerivWithinAt.congr_of_eventuallyEq hE (hE.self_of_nhdsWithin hp)).derivWithin
      (ho.uniqueDiffOn s hp)
  have h2 : derivWithin (fun s => e (f s t)) {s | (s, t) ∈ U} s = _ :=
    (dn_vel he (smooth_s hU hf t) ho.uniqueDiffOn hp hx).symm.trans (dn_ds hU hf he hp hx)
  have h4 := dn_dt hU hf he hp hx
  have h5 : cd (fun s => f s t) {s | (s, t) ∈ U} e (fun s => dt f U s t) s =
      derivWithin (cp (fun s => f s t) e (fun s => dt f U s t)) {s | (s, t) ∈ U} s +
      christ e (e (f s t)) (derivWithin (fun s => e (f s t)) {s | (s, t) ∈ U} s)
        (dn e (f s t) (dt f U s t)) := rfl
  rw [h5, h1, h2, h4]

theorem cd_ds {s t : ℝ} (hp : (s, t) ∈ U) (hx : f s t ∈ e.source) :
    cd (f s) {t | (s, t) ∈ U} e (fun t => ds f U s t) t =
      fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (0, 1) (1, 0) +
      christ e (e (f s t)) (fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (0, 1))
        (fderiv ℝ (fun p : ℝ × ℝ => e (f p.1 p.2)) (s, t) (1, 0)) := by
  have ho := open_t hU hf s
  have hF := (coord_surface hU hf he hp hx).fderiv_right (m := ∞) (by simp)
  have hE := cp_ds hU hf he hp hx
  have d := ((hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).clm_apply
      (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
  have h1 := (d.hasDerivWithinAt.congr_of_eventuallyEq hE (hE.self_of_nhdsWithin hp)).derivWithin
    (ho.uniqueDiffOn t hp)
  have h2 := dn_vel he (smooth_t hU hf s) ho.uniqueDiffOn hp hx
  have h3 := dn_ds hU hf he hp hx
  have h4 := dn_dt hU hf he hp hx
  rw [cd, h1, ← h2]
  change _ + christ e (e (f s t)) (dn e (f s t) (dt f U s t)) (dn e (f s t) (ds f U s t)) = _
  rw [h3, h4]
  simp

/-- As `Γ_ij^k = Γ_ji^k`, this does not change if `s` and `t` are exchanged. -/
theorem cd_dt_eq_cd_ds {s t : ℝ} (hp : (s, t) ∈ U) (hx : f s t ∈ e.source) :
    cd (fun s => f s t) {s | (s, t) ∈ U} e (fun s => dt f U s t) s =
      cd (f s) {t | (s, t) ∈ U} e (fun t => ds f U s t) t := by
  have hF := coord_surface hU hf he (p := (s, t)) hp hx
  rw [cd_dt hU hf he hp hx, cd_ds hU hf he hp hx, christ_symm he (e.map_source hx),
    (hF.isSymmSndFDerivAt (by simp)).eq]

end surface

/-- The components `Γ_ij^k x^i y^j`. -/
theorem christ_coord {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) {u : E} (hu : u ∈ e.target) (x y : E) (k : ι) :
    b.repr (christ e u x y) k = ∑ i, ∑ j, Γ e b i j k u * b.repr x i * b.repr y j := by
  have h1 : ∀ z : E, christ e u x z = ∑ i, b.repr x i • christ e u (b i) z := fun z => by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_apply]
  have h2 : ∀ i, christ e u (b i) y = ∑ j, b.repr y j • christ e u (b i) (b j) := fun i => by
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
  have h3 : ∀ i j, b.coord k (christ e u (b i) (b j)) = Γ e b i j k u := fun i j => by
    rw [christ_index he b hu, map_sum]
    simp [Finsupp.single_apply]
  change b.coord k _ = _
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, h2, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, h3, smul_eq_mul]
  ring

/-- **geo.riemannian.parallel.proof**. `c` is a smooth curve on an interval `I` that is not a point,
with one-sided derivatives at end points. (a) There is exactly one map `D` from the smooth fields
along `c` to the smooth fields along `c` with the three rules (`RulesAt`: additive, product rule,
`V' = ∇_{c'} Y` where `V = Y ∘ c`, with the Levi-Civita connection by `nabla_eq`), and in every chart
it has the components `dV^k/dt + Γ_ij^k(c) (dc^i/dt) V^j`. (b) is the product rule for `⟨V, W⟩`.
(c) is the existence and uniqueness of parallel fields and the properties of parallel transport.
(d) is the equation `D_s ∂_t f = D_t ∂_s f` for a smooth surface. -/
theorem parallel :
    (∀ (c : ℝ → M) (I : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c I → I.OrdConnected → I.Nontrivial →
      ∃ D : FA c I → FA c I, IsDerivAlong c I D ∧
        (∀ D', IsDerivAlong c I D' → ∀ V, ∀ t ∈ I, (D' V).1 t = (D V).1 t) ∧
        (∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
          (b : Module.Basis ι ℝ E) (V : FA c I), ∀ t ∈ I, c t ∈ e.source → ∀ k,
          b.repr (dn e (c t) ((D V).1 t)) k =
            derivWithin (fun r => b.repr (dn e (c r) (V.1 r)) k) I t +
            ∑ i, ∑ j, Γ e b i j k (e (c t)) * derivWithin (fun r => b.repr (e (c r)) i) I t *
              b.repr (dn e (c t) (V.1 t)) j) ∧
        (∀ V W : FA c I, ∀ t ∈ I, HasDerivWithinAt (fun r => (inner ℝ (V.1 r) (W.1 r) : ℝ))
          (inner ℝ ((D V).1 t) (W.1 t) + inner ℝ (V.1 t) ((D W).1 t)) I t) ∧
        (∀ t₀ ∈ I, ∀ v : TangentSpace 𝓘(ℝ, E) (c t₀),
          ∃ V : FA c I, (∀ t ∈ I, (D V).1 t = 0) ∧ V.1 t₀ = v ∧
            ∀ W : FA c I, (∀ t ∈ I, (D W).1 t = 0) → W.1 t₀ = v → ∀ t ∈ I, W.1 t = V.1 t) ∧
        ∀ a ∈ I, ∀ b ∈ I, ∃ P : TangentSpace 𝓘(ℝ, E) (c a) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (c b),
          (∀ V : FA c I, (∀ t ∈ I, (D V).1 t = 0) → P (V.1 a) = V.1 b) ∧
          ∀ v w, (inner ℝ (P v) (P w) : ℝ) = inner ℝ v w) ∧
    ∀ (f : ℝ → ℝ → M) (U : Set (ℝ × ℝ)), IsOpen U →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun p : ℝ × ℝ => f p.1 p.2) U → ∀ s t, (s, t) ∈ U →
      ∃ (V : FA (fun s => f s t) {s | (s, t) ∈ U}) (W : FA (f s) {t | (s, t) ∈ U}),
        (∀ s, V.1 s = dt f U s t) ∧ (∀ t, W.1 t = ds f U s t) ∧
        ∀ D D', IsDerivAlong (fun s => f s t) {s | (s, t) ∈ U} D →
          IsDerivAlong (f s) {t | (s, t) ∈ U} D' →
          (show TangentSpace 𝓘(ℝ, E) (f s t) from (D V).1 s) = (D' W).1 t := by
  refine ⟨fun c I hc hO hne => ?_, fun f U hU hf s t hp => ?_⟩
  · have hI : UniqueDiffOn ℝ I := uniqueDiffOn_convex hO.convex (by
      obtain ⟨a, ha, b, hb, hab⟩ := hne.exists_lt
      exact ⟨(a + b) / 2, interior_mono (hO.out ha hb) (by
        rw [interior_Icc]; exact ⟨by linarith, by linarith⟩)⟩)
    have he := fun x : M => IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
    have hx := fun x : M => mem_chart_source E x
    refine ⟨covD hc hI, covD_rules hc hI, fun D' hD' V t ht => ?_, ?_, fun V W t ht => ?_,
      fun t₀ h₀ v => ?_, fun a ha b hb => transport hc hI hO ha hb⟩
    · exact (hD' t ht).eq_cd (he _) hc hI ht (hx _) V
    · intro e he ι _ _ b V t ht hx k
      have h1 : dn e (c t) ((covD hc hI V).1 t) = cd c I e V.1 t := by
        rw [(covD_rules hc hI t ht).eq_cd he hc hI ht hx V, dn_up he hx]
      have hcp : ∀ r, dn e (c r) (V.1 r) = cp c e V.1 r := fun _ => rfl
      have dV := (((sm_iff he hc ht hx).1 (V.2 t ht)).differentiableWithinAt
        (by simp)).hasDerivWithinAt
      have dc := ((coord_smooth he hc ht hx).differentiableWithinAt (by simp)).hasDerivWithinAt
      have h2 : ∀ (g : ℝ → E) (g' : E), HasDerivWithinAt g g' I t → ∀ k,
          derivWithin (fun r => b.repr (g r) k) I t = b.repr g' k := fun g g' hg k =>
        ((b.coord k).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hg).derivWithin
          (hI t ht)
      rw [h1]
      simp only [hcp]
      rw [h2 _ _ dV, cd, map_add, add_apply]
      congr 1
      simp only [h2 _ _ dc]
      exact christ_coord he b (e.map_source hx) _ _ k
    · exact inner_deriv (he _) hc ht (hx _) (V.2 t ht) (W.2 t ht)
    · obtain ⟨V, hV, h⟩ := parallel_field hc hI hO h₀ v
      exact ⟨V, hV, h, fun W hW hWv t ht =>
        parallel_unique hc hI hO hW hV h₀ (hWv.trans h.symm) ht⟩
  · refine ⟨⟨_, dt_smooth hU hf t⟩, ⟨_, ds_smooth hU hf s⟩, fun _ => rfl, fun _ => rfl, ?_⟩
    intro D D' hD hD'
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (f s t)
    have hx := mem_chart_source E (f s t)
    have h1 := (hD s hp).eq_cd he (smooth_s hU hf t) (open_s hU hf t).uniqueDiffOn hp hx
      ⟨_, dt_smooth hU hf t⟩
    have h2 := (hD' t hp).eq_cd he (smooth_t hU hf s) (open_t hU hf s).uniqueDiffOn hp hx
      ⟨_, ds_smooth hU hf s⟩
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (up (chartAt E (f s t)) (f s t)) (cd_dt_eq_cd_ds hU hf he hp hx)

end Arche.Lessons.Riemannian.Parallel
