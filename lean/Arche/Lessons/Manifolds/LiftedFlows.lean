import Arche.Lessons.Manifolds.Frobenius
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Steps 2 to 4 of `geo.manifolds.ehresmann.proof` for a proper submersion `g` of a manifold onto
a cube: lifted coordinate fields, the times for which their flows exist, and the two maps that are
composed of the flows. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Submanifolds
open Arche.Lessons.Manifolds.Commuting
namespace Arche.Lessons.Manifolds.LiftedFlows

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] {k n : ℕ}

/-- The cube `(-1, 1)^n`, which is the unit ball of the maximum norm. -/
abbrev Q (n : ℕ) : Set (Fin n → ℝ) := Metric.ball 0 1

/-- A smooth local inverse makes a partial homeomorphism a local diffeomorphism. -/
def toPartial {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (Θ : OpenPartialHomeomorph F F') (h : ContDiffOn ℝ ∞ Θ Θ.source)
    (h' : ContDiffOn ℝ ∞ Θ.symm Θ.target) : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F') F F' ∞ where
  toPartialEquiv := Θ.toPartialEquiv
  open_source := Θ.open_source
  open_target := Θ.open_target
  contMDiffOn_toFun := h.contMDiffOn
  contMDiffOn_invFun := h'.contMDiffOn

/-- Near a regular point `g` is a projection in a suitable chart
(`geo.manifolds.local-form`, (a)). -/
lemma submersion_chart {g : M → Fin n → ℝ} {O : Set M} (hO : IsOpen O)
    (hg : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ g O) {x : M} (hx : x ∈ O)
    (hs : Surjective (mfderiv I 𝓘(ℝ, Fin n → ℝ) g x)) (hm : Module.finrank ℝ E = k + n) :
    ∃ φ : Chart I M (Coord k n), x ∈ φ.source ∧ φ.source ⊆ O ∧ ∀ z ∈ φ.source, (φ z).2 = g z := by
  let φ₀ := chart I x
  have hx₀ : x ∈ φ₀.source := mem_chart x
  let u₀ := φ₀ x
  have hu₀ : u₀ ∈ φ₀.target := mem_target φ₀ hx₀
  have hl : φ₀.symm u₀ = x := left_inv φ₀ hx₀
  let S : Set E := φ₀.target ∩ φ₀.symm ⁻¹' O
  have hS : IsOpen S := φ₀.symm.toOpenPartialHomeomorph.isOpen_inter_preimage hO
  have huS : u₀ ∈ S := ⟨hu₀, by change φ₀.symm u₀ ∈ O; rwa [hl]⟩
  let G : E → Fin n → ℝ := g ∘ φ₀.symm
  have hG : ContDiffOn ℝ ∞ G S := fun u hu => by
    have h1 := ContMDiffAt.comp u (g := g) (hg.contMDiffAt (hO.mem_nhds hu.2))
      (φ₀.symm.contMDiffOn.contMDiffAt (φ₀.open_target.mem_nhds hu.1))
    exact h1.contDiffAt.contDiffWithinAt
  have hGd : ∀ v, fderiv ℝ G u₀ v = mfderiv I 𝓘(ℝ, Fin n → ℝ) g x (e φ₀ u₀ v) := by
    intro v
    have h1 := mfderiv_comp_apply u₀ (g := g) (by
      rw [hl]; exact (hg.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
      (φ₀.symm.mdifferentiableAt (by simp) hu₀) v
    rw [mfderiv_eq_fderiv, hl] at h1
    exact h1
  let D : E →L[ℝ] (Fin n → ℝ) := fderiv ℝ G u₀
  have hD : Surjective D := fun a => by
    obtain ⟨v, hv⟩ := hs a
    refine ⟨d φ₀ x v, ?_⟩
    change fderiv ℝ G u₀ _ = a
    rw [hGd]
    exact (congrArg _ (e_d φ₀ hx₀ v)).trans hv
  have hker : Module.finrank ℝ (LinearMap.ker (D : E →ₗ[ℝ] (Fin n → ℝ))) = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] (Fin n → ℝ))
    rw [LinearMap.range_eq_top.2 hD, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨A, hA⟩ := Frobenius.exists_linear _ hker hm
  let Φ : E → Coord k n := fun u => ((A u).1, G u)
  have hΦ : ContDiffOn ℝ ∞ Φ S := (contDiff_fst.comp A.contDiff).contDiffOn.prodMk hG
  let B : E →L[ℝ] Coord k n :=
    ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin n → ℝ)).comp (A : E →L[ℝ] Coord k n)).prod D
  have hB : HasFDerivAt Φ B u₀ := HasFDerivAt.prodMk
    ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin n → ℝ)).comp (A : E →L[ℝ] Coord k n)).hasFDerivAt
    ((hG.contDiffAt (hS.mem_nhds huS)).differentiableAt (by simp)).hasFDerivAt
  have hBi : Injective (B : E →ₗ[ℝ] Coord k n) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : (A v).1 = 0 := congrArg Prod.fst hv
    have h2 : D v = 0 := congrArg Prod.snd hv
    exact A.injective ((Prod.ext h1 ((hA v).1 h2)).trans (map_zero A).symm)
  let B' : E ≃L[ℝ] Coord k n := (LinearEquiv.ofInjectiveOfFinrankEq (B : E →ₗ[ℝ] Coord k n) hBi
    (by simp [Module.finrank_prod, hm])).toContinuousLinearEquiv
  obtain ⟨Θ, hΘ, huΘ, hΘS, hΘs⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ hS huS
    (by simp : (1 : WithTop ℕ∞) ≤ ∞) (e := B') (by rw [hB.fderiv]; ext v <;> rfl)
  let T := toPartial Θ (by rw [hΘ]; exact hΦ.mono hΘS) hΘs
  refine ⟨φ₀.trans T, ⟨hx₀, huΘ⟩, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : φ₀.symm (φ₀ z) ∈ O := (hΘS hz.2).2
    rwa [left_inv φ₀ hz.1] at h1
  · change (Θ (φ₀ z)).2 = g z
    rw [hΘ]
    change g (φ₀.symm (φ₀ z)) = g z
    rw [left_inv φ₀ hz.1]

variable {g : M → Fin n → ℝ}

/-- Step 2. A direction of the target is lifted to a smooth field on the source, by a partition of
unity: the lifts at a point form a convex set. -/
lemma exists_lift [T2Space M] [SigmaCompactSpace M] (hg : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ g)
    (hs : ∀ x, Surjective (mfderiv I 𝓘(ℝ, Fin n → ℝ) g x)) (hm : Module.finrank ℝ E = k + n)
    (w : Fin n → ℝ) : ∃ X : (x : M) → TangentSpace I x, Smooth I X ∧
      ∀ x, @Eq (Fin n → ℝ) (mfderiv I 𝓘(ℝ, Fin n → ℝ) g x (X x)) w := by
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤)
    (F_fiber := E) (fun x : M => TangentSpace I x)
    (fun x => {v | @Eq (Fin n → ℝ) (mfderiv I 𝓘(ℝ, Fin n → ℝ) g x v) w})
    (fun x => (convex_singleton w).linear_preimage
      (mfderiv I 𝓘(ℝ, Fin n → ℝ) g x : E →L[ℝ] (Fin n → ℝ)).toLinearMap) (fun x => by
      obtain ⟨φ, hx, -, hφ⟩ := submersion_chart isOpen_univ hg.contMDiffOn (mem_univ x) (hs x) hm
      refine ⟨φ.source, φ.open_source.mem_nhds hx, push φ fun _ => (0, w), fun z hz =>
        (push_smooth φ hz contDiffAt_const).contMDiffWithinAt, fun z hz => ?_⟩
      have h1 : g =ᶠ[𝓝 z] Prod.snd ∘ φ := by
        filter_upwards [φ.open_source.mem_nhds hz] with y hy using (hφ y hy).symm
      have h2 := mfderiv_comp_apply z (g := (Prod.snd : Coord k n → Fin n → ℝ))
        (contDiff_snd.contMDiff.mdifferentiableAt (n := ∞) (by simp))
        (φ.mdifferentiableAt (by simp) hz) (push φ (fun _ => (0, w)) z)
      change @Eq (Fin n → ℝ) (mfderiv I 𝓘(ℝ, Fin n → ℝ) g z (push φ (fun _ => (0, w)) z)) w
      rw [h1.mfderiv_eq]
      refine h2.trans ?_
      rw [mfderiv_eq_fderiv, fderiv_snd]
      have h3 := d_e φ (mem_target φ hz) (0, w)
      rw [left_inv φ hz] at h3
      exact congrArg Prod.snd h3)
  exact ⟨fun x => X x, X.contMDiff, hX⟩

variable [T2Space M] {X : (x : M) → TangentSpace I x} {w : Fin n → ℝ}

/-- Step 3, the formula: `g(φ_t(x)) = g(x) + t w` where the flow is defined. -/
lemma flow_formula (hg : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ g) (hX : Smooth I X)
    (hl : ∀ x, @Eq (Fin n → ℝ) (mfderiv I 𝓘(ℝ, Fin n → ℝ) g x (X x)) w) {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain X) : g (flowOf X t x) = g x + t • w := by
  let J : Set ℝ := {τ | (τ, x) ∈ flowDomain X}
  have hJ : IsOpen J := (isOpen_flowDomain hX.one).preimage (by fun_prop)
  have hJc : IsPreconnected J := (ordConnected_setOf_mem_flowDomain X x).isPreconnected
  have hd : ∀ τ ∈ J, HasDerivAt (fun τ => g (flowOf X τ x) - τ • w) 0 τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun τ => g (flowOf X τ x)) w τ :=
      (hasDerivAt_comp_flowOf hX.one hτ ((hg _).mdifferentiableAt (by simp))).congr_deriv (hl _)
    exact (h1.sub ((hasDerivAt_id' τ).smul_const w)).congr_deriv (by simp)
  have h := hJ.is_const_of_deriv_eq_zero hJc
    (fun τ h => (hd τ h).differentiableAt.differentiableWithinAt) (fun τ h => (hd τ h).deriv) ht
    (mem_flowDomain_zero (hX.one x) : (0 : ℝ) ∈ J)
  simp only [flowOf_zero, zero_smul, sub_zero] at h
  rw [← h]; abel

/-- Step 3, the times: the flow is defined as long as `g(x) + t w` stays in the cube, because the
flow line stays in the compact preimage of a segment. -/
lemma flow_defined (hg : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ g) (hX : Smooth I X)
    (hl : ∀ x, @Eq (Fin n → ℝ) (mfderiv I 𝓘(ℝ, Fin n → ℝ) g x (X x)) w)
    (hQ : ∀ x, g x ∈ Q n) (hp : ∀ K ⊆ Q n, IsCompact K → IsCompact (g ⁻¹' K)) {t : ℝ} {x : M}
    (ht : g x + t • w ∈ Q n) : (t, x) ∈ flowDomain X := by
  let K : Set (Fin n → ℝ) := segment ℝ (g x) (g x + t • w)
  have hK : IsCompact (g ⁻¹' K) := hp K ((convex_ball _ _).segment_subset (hQ x) ht) (by
    rw [show K = _ from segment_eq_image_lineMap ℝ _ _]
    exact isCompact_Icc.image (by fun_prop))
  have hmem : ∀ s, (s, x) ∈ flowDomain X → s ∈ uIcc 0 t → flowOf X s x ∈ g ⁻¹' K := by
    intro s hs hst
    change g (flowOf X s x) ∈ K
    rw [flow_formula hg hX hl hs]
    rcases eq_or_ne t 0 with rfl | h0
    · have : s = 0 := by simpa using hst
      rw [this, zero_smul, add_zero]; exact left_mem_segment ℝ _ _
    · rw [show K = _ from segment_eq_image' ℝ (g x) (g x + t • w)]
      refine ⟨s / t, ?_, ?_⟩
      · rcases le_total 0 t with h | h
        · rw [uIcc_of_le h] at hst
          exact ⟨div_nonneg hst.1 h, div_le_one_of_le₀ hst.2 h⟩
        · rw [uIcc_of_ge h] at hst
          exact ⟨div_nonneg_of_nonpos hst.2 h, (div_le_one_of_neg (lt_of_le_of_ne h h0)).2 hst.1⟩
      · simp only [add_sub_cancel_left, smul_smul, div_mul_cancel₀ s h0]
  rcases le_total 0 t with h | h
  · refine mem_flowDomain_of_isCompact_of_mapsTo hX.one hK h fun s hs => hmem s hs.1 ?_
    rw [uIcc_of_le h]; exact ⟨hs.2.1, hs.2.2.le⟩
  · refine mem_flowDomain.2 (mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc hX.one hK h
      fun s hs => ?_)
    have := hmem s (mem_flowDomain.2 hs.1) (by rw [uIcc_of_ge h]; exact ⟨hs.2.1.le, hs.2.2⟩)
    rwa [flowOf_apply] at this

/-! ### The compositions of the flows -/

variable {X : Fin n → (x : M) → TangentSpace I x}

/-- `φ¹_{v₁} ∘ ⋯ ∘ φⁿ_{vₙ}` for the indices in a list. -/
def fwd (X : Fin n → (x : M) → TangentSpace I x) : List (Fin n) → (Fin n → ℝ) → M → M
  | [], _, x => x
  | i :: l, v, x => flowOf (X i) (v i) (fwd X l v x)

/-- `φⁿ_{-vₙ} ∘ ⋯ ∘ φ¹_{-v₁}` for the indices in a list. -/
def back (X : Fin n → (x : M) → TangentSpace I x) : List (Fin n) → (Fin n → ℝ) → M → M
  | [], _, u => u
  | i :: l, v, u => back X l v (flowOf (X i) (-v i) u)

/-- The fields `X₁, …, Xₙ` are smooth and lift the coordinate directions. -/
structure Lifts (g : M → Fin n → ℝ) (X : Fin n → (x : M) → TangentSpace I x) : Prop where
  smooth : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ g
  field : ∀ i, Smooth I (X i)
  lift : ∀ i x, @Eq (Fin n → ℝ) (mfderiv I 𝓘(ℝ, Fin n → ℝ) g x (X i x)) (Pi.single i 1)
  cube : ∀ x, g x ∈ Q n
  proper : ∀ K ⊆ Q n, IsCompact K → IsCompact (g ⁻¹' K)

lemma mem_Q {a : Fin n → ℝ} : a ∈ Q n ↔ ∀ i, |a i| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]; rfl

lemma add_single (a : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    a + t • (Pi.single i 1 : Fin n → ℝ) = update a i (a i + t) := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

lemma update_mem_Q {a : Fin n → ℝ} (ha : a ∈ Q n) (i : Fin n) {b : ℝ} (hb : |b| < 1) :
    update a i b ∈ Q n := by
  rw [mem_Q] at *
  intro j
  rcases eq_or_ne j i with rfl | h
  · simpa using hb
  · simpa [h] using ha j

/-- One flow: it changes one coordinate of `g`, and it is smooth and defined where it is used. -/
lemma one_flow (L : Lifts g X) (i : Fin n) {t : ℝ} {x : M} (ht : |g x i + t| < 1) :
    (t, x) ∈ flowDomain (X i) ∧ g (flowOf (X i) t x) = update (g x) i (g x i + t) := by
  have h : g x + t • (Pi.single i 1 : Fin n → ℝ) ∈ Q n := by
    rw [add_single]; exact update_mem_Q (L.cube x) i ht
  have h1 := flow_defined L.smooth (L.field i) (L.lift i) L.cube L.proper h
  exact ⟨h1, by rw [flow_formula L.smooth (L.field i) (L.lift i) h1, add_single]⟩

lemma fwd_zero (l : List (Fin n)) (x : M) : fwd X l 0 x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => change flowOf (X i) 0 (fwd X l 0 x) = x; rw [ih, flowOf_zero]

lemma fwd_spec (L : Lifts g X) (l : List (Fin n)) (hl : l.Nodup) {v : Fin n → ℝ} (hv : v ∈ Q n)
    {x : M} (hx : ∀ i ∈ l, g x i = 0) :
    (∀ j, g (fwd X l v x) j = if j ∈ l then v j else g x j) ∧
      ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod I) I ∞ (fun p : (Fin n → ℝ) × M => fwd X l p.1 p.2)
        (v, x) := by
  induction l with
  | nil => exact ⟨fun j => by simp [fwd], contMDiffAt_snd⟩
  | cons i l ih =>
    obtain ⟨hil, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨h1, h2⟩ := ih hl' fun j hj => hx j (List.mem_cons_of_mem _ hj)
    have h3 : g (fwd X l v x) i = 0 := by
      rw [h1, ite_eq_right hil]; exact hx i List.mem_cons_self
    obtain ⟨h4, h5⟩ := one_flow L i (t := v i) (x := fwd X l v x)
      (by rw [h3, zero_add]; exact mem_Q.1 hv i)
    refine ⟨fun j => ?_, ?_⟩
    · change g (flowOf (X i) (v i) (fwd X l v x)) j = _
      rw [h5, h3, zero_add]
      rcases eq_or_ne j i with rfl | h
      · simp
      · rw [update_of_ne h, h1]; simp [h]
    · have e1 : ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : (Fin n → ℝ) × M => p.1 i) (v, x) :=
        ContMDiffAt.comp (v, x) (g := fun a : Fin n → ℝ => a i)
          (show ContDiff ℝ ∞ (fun a : Fin n → ℝ => a i) by fun_prop).contDiffAt.contMDiffAt contMDiffAt_fst
      exact ContMDiffAt.comp (v, x) (g := fun q : ℝ × M => flowOf (X i) q.1 q.2)
        (f := fun p : (Fin n → ℝ) × M => (p.1 i, fwd X l p.1 p.2))
        (flow_smooth (L.field i) h4) (e1.prodMk h2)

lemma back_spec (L : Lifts g X) (l : List (Fin n)) (hl : l.Nodup) {v : Fin n → ℝ}
    {u : M} (hu : ∀ i ∈ l, g u i = v i) :
    (∀ j, g (back X l v u) j = if j ∈ l then 0 else g u j) ∧
      ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod I) I ∞ (fun p : (Fin n → ℝ) × M => back X l p.1 p.2)
        (v, u) ∧ fwd X l v (back X l v u) = u := by
  induction l generalizing u with
  | nil => exact ⟨fun j => by simp [back], contMDiffAt_snd, rfl⟩
  | cons i l ih =>
    obtain ⟨hil, hl'⟩ := List.nodup_cons.1 hl
    have h0 : g u i + -v i = 0 := by rw [hu i List.mem_cons_self, add_neg_cancel]
    obtain ⟨h4, h5⟩ := one_flow L i (t := -v i) (x := u) (by rw [h0]; simp)
    rw [h0] at h5
    obtain ⟨h1, h2, h3⟩ := ih hl' (u := flowOf (X i) (-v i) u) fun j hj => by
      have hji : j ≠ i := by rintro rfl; exact hil hj
      rw [h5, update_of_ne hji]; exact hu j (List.mem_cons_of_mem _ hj)
    refine ⟨fun j => ?_, ?_, ?_⟩
    · change g (back X l v _) j = _
      rw [h1, h5]
      rcases eq_or_ne j i with rfl | h
      · simp [hil]
      · rw [update_of_ne h]; simp [h]
    · have e1 : ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : (Fin n → ℝ) × M => -p.1 i) (v, u) :=
        ContMDiffAt.comp (v, u) (g := fun a : Fin n → ℝ => -a i)
          (show ContDiff ℝ ∞ (fun a : Fin n → ℝ => -a i) by fun_prop).contDiffAt.contMDiffAt contMDiffAt_fst
      have e2 := ContMDiffAt.comp (v, u) (g := fun q : ℝ × M => flowOf (X i) q.1 q.2)
        (f := fun p : (Fin n → ℝ) × M => (-p.1 i, p.2))
        (flow_smooth (L.field i) h4) (e1.prodMk contMDiffAt_snd)
      exact ContMDiffAt.comp (v, u) (g := fun p : (Fin n → ℝ) × M => back X l p.1 p.2)
        (f := fun p : (Fin n → ℝ) × M => (p.1, flowOf (X i) (-p.1 i) p.2)) h2
        (contMDiffAt_fst.prodMk e2)
    · change flowOf (X i) (v i) (fwd X l v (back X l v (flowOf (X i) (-v i) u))) = u
      rw [h3]
      have := flowOf_neg_flowOf (L.field i).one h4
      rwa [neg_neg] at this

lemma back_fwd (L : Lifts g X) (l : List (Fin n)) (hl : l.Nodup) {v : Fin n → ℝ} (hv : v ∈ Q n)
    {x : M} (hx : ∀ i ∈ l, g x i = 0) : back X l v (fwd X l v x) = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hil, hl'⟩ := List.nodup_cons.1 hl
    have hx' : ∀ j ∈ l, g x j = 0 := fun j hj => hx j (List.mem_cons_of_mem _ hj)
    have h3 : g (fwd X l v x) i = 0 := by
      rw [(fwd_spec L l hl' hv hx').1, ite_eq_right hil]; exact hx i List.mem_cons_self
    have h4 := (one_flow L i (t := v i) (x := fwd X l v x)
      (by rw [h3, zero_add]; exact mem_Q.1 hv i)).1
    change back X l v (flowOf (X i) (-v i) (flowOf (X i) (v i) (fwd X l v x))) = x
    rw [flowOf_neg_flowOf (L.field i).one h4]
    exact ih hl' hx'

/-- Step 4 for `g`: the maps `Ψ` and `Ξ`. -/
theorem product [SigmaCompactSpace M] (hg : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ g)
    (hs : ∀ x, Surjective (mfderiv I 𝓘(ℝ, Fin n → ℝ) g x)) (hm : Module.finrank ℝ E = k + n)
    (hQ : ∀ x, g x ∈ Q n) (hp : ∀ K ⊆ Q n, IsCompact K → IsCompact (g ⁻¹' K)) :
    ∃ (Ψ : (Fin n → ℝ) → M → M) (Ξ : M → M),
      (∀ v ∈ Q n, ∀ x, g x = 0 → ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod I) I ∞ (uncurry Ψ) (v, x) ∧
        g (Ψ v x) = v ∧ Ξ (Ψ v x) = x) ∧
      (∀ x, Ψ 0 x = x) ∧ ContMDiff I I ∞ Ξ ∧ ∀ u, g (Ξ u) = 0 ∧ Ψ (g u) (Ξ u) = u := by
  choose X hX hl using fun i : Fin n => exists_lift hg hs hm (Pi.single i 1)
  have L : Lifts g X := ⟨hg, hX, hl, hQ, hp⟩
  have nd := List.nodup_finRange n
  refine ⟨fwd X (List.finRange n), fun u => back X (List.finRange n) (g u) u,
    fun v hv x hx => ?_, fwd_zero _, fun u => ?_, fun u => ?_⟩
  · have h := fwd_spec L _ nd hv (x := x) fun i _ => congrFun hx i
    have h1 : g (fwd X (List.finRange n) v x) = v := by ext j; simp [h.1]
    refine ⟨h.2, h1, ?_⟩
    dsimp only
    rw [h1]
    exact back_fwd L _ nd hv fun i _ => congrFun hx i
  · exact ContMDiffAt.comp u (g := fun p : (Fin n → ℝ) × M => back X (List.finRange n) p.1 p.2)
      (f := fun u => (g u, u)) (back_spec L _ nd fun i _ => rfl).2.1
      ((hg u).prodMk contMDiffAt_id)
  · have h := back_spec L _ nd (v := g u) (u := u) fun i _ => rfl
    exact ⟨by ext j; simp [h.1], h.2.2⟩

end Arche.Lessons.Manifolds.LiftedFlows
