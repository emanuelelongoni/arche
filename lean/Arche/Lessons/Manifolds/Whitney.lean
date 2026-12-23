import Arche.Lessons.Manifolds.LocalForm
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.Sard.Basic

/-! A compact manifold of dimension `m` embeds in a space of dimension `2m + 1` and immerses in
one of dimension `2m`. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields
namespace Arche.Lessons.Manifolds.Whitney

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `F` is smooth and its derivatives are injective. -/
structure Immersion (I : ModelWithCorners ℝ E H) (F : M → V) : Prop where
  smooth : ContMDiff I 𝓘(ℝ, V) ∞ F
  injective : ∀ p, Injective (mfderiv I 𝓘(ℝ, V) F p)

/-- The derivative of `F` at `p`, as a map between the model spaces. -/
def D (I : ModelWithCorners ℝ E H) (F : M → V) (p : M) : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) F p

lemma D_comp {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {F : M → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) (P : V →L[ℝ] V') (p : M) (v : E) :
    D I (P ∘ F) p v = P (D I F p v) := by
  have h := mfderiv_comp_apply p (g := P)
    (P.contDiff.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    ((hF p).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv, P.fderiv] at h
  exact h

/-- Step 1. The charts and a partition of unity give an injective immersion in a space of high
dimension. -/
theorem high_dimension (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]
    [CompactSpace M] [T2Space M] :
    ∃ (s : ℕ) (F : M → Fin s → E × ℝ), Immersion I F ∧ Injective F := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  -- finitely many domains of charts cover `M`
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p : M => (chart I p).source)
    (fun p => (chart I p).open_source) fun p _ => mem_iUnion.2 ⟨p, mem_chart p⟩
  let c : Fin t.card → M := fun i => t.equivFin.symm i
  have hc : univ ⊆ ⋃ i, (chart I (c i)).source := fun p _ => by
    obtain ⟨q, hq, hp⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    exact mem_iUnion.2 ⟨t.equivFin ⟨q, hq⟩, by simpa [c] using hp⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i => (chart I (c i)).source) (fun i => (chart I (c i)).open_source) hc
  let φ := fun i => chart I (c i)
  have hsum : ∀ p, ∃ i, ρ i p ≠ 0 := fun p => by
    by_contra! h
    have := ρ.sum_eq_one (mem_univ p)
    simp [h] at this
  have hsrc : ∀ i p, ρ i p ≠ 0 → p ∈ (φ i).source := fun i p h =>
    hρ i (subset_tsupport _ h)
  have hsm : ∀ i, ContMDiff I 𝓘(ℝ, E) ∞ fun p => ρ i p • φ i p := by
    intro i p
    by_cases hp : p ∈ tsupport (ρ i)
    · exact ((ρ i).contMDiff p).smul ((φ i).contMDiffOn.contMDiffAt
        ((φ i).open_source.mem_nhds (hρ i hp)))
    · refine contMDiffAt_const (c := (0 : E)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hp] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]
  let F : M → Fin t.card → E × ℝ := fun p i => (ρ i p • φ i p, ρ i p)
  have hF : ContMDiff I 𝓘(ℝ, Fin t.card → E × ℝ) ∞ F := contMDiff_pi_module_iff.2 fun i =>
    (hsm i).prodMk_space (ρ i).contMDiff
  refine ⟨t.card, F, ⟨hF, fun p => ?_⟩, fun p q hpq => ?_⟩
  · -- the derivative is injective
    change Injective (D I F p)
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨i, hi⟩ := hsum p
    have hp := hsrc i p hi
    let π₁ : (Fin t.card → E × ℝ) →L[ℝ] E :=
      (ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.proj i)
    let π₂ : (Fin t.card → E × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.proj i)
    have h2 : D I (ρ i : M → ℝ) p v = 0 := by
      have := D_comp hF π₂ p v
      rw [hv, map_zero] at this; exact this
    have h1 : D I (fun p => ρ i p • φ i p) p v = 0 := by
      have := D_comp hF π₁ p v
      rw [hv, map_zero] at this; exact this
    have h4 : D I (fun p => ρ i p • φ i p) p v
        = ρ i p • d (φ i) p v + D I (ρ i : M → ℝ) p v • φ i p :=
      DFunLike.congr_fun (mvfderiv_smul (((ρ i).contMDiff p).mdifferentiableAt (by simp))
        ((φ i).mdifferentiableAt (by simp) hp)) v
    rw [h1, h2, zero_smul, add_zero] at h4
    have h5 := (smul_eq_zero.1 h4.symm).resolve_left hi
    exact d_inj (φ i) hp (h5.trans (map_zero _).symm)
  · obtain ⟨i, hi⟩ := hsum p
    have h1 : ρ i p • φ i p = ρ i q • φ i q := congrArg (fun a => (a i).1) hpq
    have h2 : ρ i p = ρ i q := congrArg (fun a => (a i).2) hpq
    rw [← h2] at h1
    exact (φ i).injOn (hsrc i p hi) (hsrc i q (h2 ▸ hi)) (smul_right_injective E hi h1)

/-- Step 2, the tangents. The vectors in the spaces `DF(p)(T_pM)` are the values of finitely many
smooth maps from manifolds of dimension `2m`, so they form a null set. -/
theorem tangents_null [MeasurableSpace V] [BorelSpace V] [CompactSpace M] {F : M → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) (hd : 2 * Module.finrank ℝ E < Module.finrank ℝ V) :
    TauCeti.IsNullSet 𝓘(ℝ, V) {a : V | ∃ p v, D I F p v = a} := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p : M => (chart I p).source)
    (fun p => (chart I p).open_source) fun p _ => mem_iUnion.2 ⟨p, mem_chart p⟩
  -- the map `(x, v) ↦ D(F ∘ φ⁻¹)(x) v` in one chart
  let G : M → E × E → V := fun q z => fderiv ℝ (F ∘ (chart I q).symm) z.1 z.2
  have hsub : {a : V | ∃ p v, D I F p v = a} ⊆
      ⋃ q ∈ (t : Set M), G q '' ((chart I q).target ×ˢ univ) := by
    rintro _ ⟨p, v, rfl⟩
    obtain ⟨q, hq, hp⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    let φ := chart I q
    refine mem_iUnion₂.2 ⟨q, hq, (φ p, d φ p v), ⟨mem_target φ hp, trivial⟩, ?_⟩
    have h := mfderiv_comp_apply (φ p) (g := F) ((hF _).mdifferentiableAt (by simp))
      (φ.symm.mdifferentiableAt (by simp) (mem_target φ hp)) (d φ p v)
    rw [mfderiv_eq_fderiv, left_inv φ hp] at h
    exact h.trans (congrArg (D I F p) (e_d φ hp v))
  refine (TauCeti.IsNullSet.biUnion t.countable_toSet fun q _ => ?_).mono hsub
  refine TauCeti.isNullSet_image_of_finrank_lt_finrank (I := 𝓘(ℝ, E × E)) (J := 𝓘(ℝ, V))
    (by rw [Module.finrank_prod]; omega) fun z hz => ?_
  have h1 : ContDiffOn ℝ ∞ (F ∘ (chart I q).symm) (chart I q).target :=
    (hF.comp_contMDiffOn (chart I q).symm.contMDiffOn).contDiffOn
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (F ∘ (chart I q).symm)) z.1 :=
    (h1.contDiffAt ((chart I q).open_target.mem_nhds hz.1)).fderiv_right (by simp)
  have h3 : ContDiffAt ℝ ∞ (G q) z :=
    (h2.comp z contDiffAt_fst).clm_apply contDiffAt_snd
  exact (h3.differentiableAt (by simp)).mdifferentiableAt

/-- Step 2, the chords. The multiples of the vectors `F(p) - F(q)` are the values of a smooth map
from a manifold of dimension `2m + 1`. -/
theorem chords_null [MeasurableSpace V] [BorelSpace V] [CompactSpace M] {F : M → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) (hd : 2 * Module.finrank ℝ E + 1 < Module.finrank ℝ V) :
    TauCeti.IsNullSet 𝓘(ℝ, V) {a : V | ∃ p q, ∃ t : ℝ, t • (F p - F q) = a} := by
  let G : (M × M) × ℝ → V := fun z => z.2 • (F z.1.1 - F z.1.2)
  have hG : ContMDiff ((I.prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ G :=
    contMDiff_snd.smul ((hF.comp (contMDiff_fst.comp contMDiff_fst)).sub
      (hF.comp (contMDiff_snd.comp contMDiff_fst)))
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h := (hG.mdifferentiable (by simp)).isNullSet_range_of_finrank_lt_finrank (by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; omega)
  refine h.mono ?_
  rintro _ ⟨p, q, t, rfl⟩
  exact ⟨((p, q), t), rfl⟩

/-- Step 2. There is a direction that is no tangent and, if the space is large enough, no chord. -/
theorem direction [CompactSpace M] [Nonempty M] {F : M → V} (hF : Immersion I F)
    (hd : 2 * Module.finrank ℝ E < Module.finrank ℝ V) :
    ∃ a : V, a ≠ 0 ∧ (∀ p v, D I F p v ≠ a) ∧
      (2 * Module.finrank ℝ E + 1 < Module.finrank ℝ V → ∀ p q, ∀ t : ℝ, t • (F p - F q) ≠ a) := by
  borelize V
  obtain ⟨p₀⟩ := ‹Nonempty M›
  have h1 := tangents_null hF.smooth hd
  by_cases h : 2 * Module.finrank ℝ E + 1 < Module.finrank ℝ V
  · obtain ⟨a, ha⟩ := (h1.union (chords_null hF.smooth h)).dense_compl.nonempty
    have h2 : ∀ p v, D I F p v ≠ a := fun p v h => ha (Or.inl ⟨p, v, h⟩)
    exact ⟨a, fun h0 => h2 p₀ 0 (by rw [map_zero, h0]), h2,
      fun _ p q t h => ha (Or.inr ⟨p, q, t, h⟩)⟩
  · obtain ⟨a, ha⟩ := h1.dense_compl.nonempty
    have h2 : ∀ p v, D I F p v ≠ a := fun p v h => ha ⟨p, v, h⟩
    exact ⟨a, fun h0 => h2 p₀ 0 (by rw [map_zero, h0]), h2, fun h' => absurd h' h⟩

/-- A surjective linear map to a space with one dimension less, with the kernel `ℝa`. -/
lemma projection {N : ℕ} (hN : Module.finrank ℝ V = N + 1) {a : V} (ha : a ≠ 0) :
    ∃ P : V →L[ℝ] (Fin N → ℝ), Surjective P ∧ ∀ x, P x = 0 ↔ ∃ c : ℝ, x = c • a := by
  let S : Submodule ℝ V := Submodule.span ℝ {a}
  have h1 : Module.finrank ℝ (V ⧸ S) = Module.finrank ℝ (Fin N → ℝ) := by
    have h2 := S.finrank_quotient_add_finrank
    rw [finrank_span_singleton ha, hN] at h2
    rw [Module.finrank_fin_fun]; omega
  let e := LinearEquiv.ofFinrankEq _ _ h1
  refine ⟨((e : (V ⧸ S) →ₗ[ℝ] (Fin N → ℝ)).comp S.mkQ).toContinuousLinearMap,
    e.surjective.comp S.mkQ_surjective, fun x => ?_⟩
  change e (S.mkQ x) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

/-- Step 3, one projection. -/
theorem project [CompactSpace M] [Nonempty M] {N : ℕ} (hN : Module.finrank ℝ V = N + 1)
    {F : M → V} (hF : Immersion I F) (hd : 2 * Module.finrank ℝ E < N + 1) :
    ∃ G : M → Fin N → ℝ, Immersion I G ∧
      (2 * Module.finrank ℝ E + 1 < N + 1 → Injective F → Injective G) := by
  obtain ⟨a, ha, h1, h2⟩ := direction hF (by rwa [hN])
  obtain ⟨P, -, hP⟩ := projection hN ha
  refine ⟨P ∘ F, ⟨P.contDiff.contMDiff.comp hF.smooth, fun p => ?_⟩, fun h hi p q hpq => ?_⟩
  · change Injective (D I (P ∘ F) p)
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [D_comp hF.smooth] at hv
    obtain ⟨c, hc⟩ := (hP _).1 hv
    have hc0 : c = 0 := by
      by_contra h0
      exact h1 p (c⁻¹ • v) (by rw [map_smul, hc, smul_smul, inv_mul_cancel₀ h0, one_smul])
    rw [hc0, zero_smul] at hc
    exact (injective_iff_map_eq_zero (D I F p)).1 (hF.injective p) v hc
  · obtain ⟨c, hc⟩ := (hP (F p - F q)).1 (by rw [map_sub]; exact sub_eq_zero.2 hpq)
    have hc0 : c = 0 := by
      by_contra h0
      exact h2 (by rwa [hN]) p q c⁻¹ (by rw [hc, smul_smul, inv_mul_cancel₀ h0, one_smul])
    rw [hc0, zero_smul] at hc
    exact hi (sub_eq_zero.1 hc)

/-- An injective linear map after an injective immersion. -/
lemma Immersion.linear {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {F : M → V}
    (hF : Immersion I F) (L : V →L[ℝ] V') (hL : Injective L) :
    ContMDiff I 𝓘(ℝ, V') ∞ (L ∘ F) ∧ ∀ p, Injective (mfderiv I 𝓘(ℝ, V') (L ∘ F) p) := by
  refine ⟨L.contDiff.contMDiff.comp hF.smooth, fun p => ?_⟩
  change Injective (D I (L ∘ F) p)
  rw [show ⇑(D I (L ∘ F) p) = L ∘ D I F p from funext (D_comp hF.smooth L p)]
  exact hL.comp (hF.injective p)

/-- Step 3, the repeated projection: an injective immersion in dimension `2m + 1`. -/
theorem lowered (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
    [T2Space M] [Nonempty M] :
    ∃ F : M → Fin (2 * Module.finrank ℝ E + 1) → ℝ, Immersion I F ∧ Injective F := by
  -- start with the map of step 1, with zero coordinates added
  have start : ∃ (k : ℕ) (F : M → Fin (2 * Module.finrank ℝ E + 1 + k) → ℝ),
      Immersion I F ∧ Injective F := by
    obtain ⟨s, F, hF, hi⟩ := high_dimension (M := M) I
    let k := Module.finrank ℝ (Fin s → E × ℝ)
    let e : ((Fin s → E × ℝ) × (Fin (2 * Module.finrank ℝ E + 1) → ℝ)) ≃L[ℝ]
        (Fin (2 * Module.finrank ℝ E + 1 + k) → ℝ) := .ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]; omega)
    let L := (e : _ →L[ℝ] (Fin (2 * Module.finrank ℝ E + 1 + k) → ℝ)).comp
      (ContinuousLinearMap.inl ℝ (Fin s → E × ℝ) (Fin (2 * Module.finrank ℝ E + 1) → ℝ))
    have hL : Injective L := e.injective.comp LinearMap.inl_injective
    obtain ⟨h1, h2⟩ := hF.linear L hL
    exact ⟨k, L ∘ F, ⟨h1, h2⟩, hL.comp hi⟩
  obtain ⟨k, F, hF, hi⟩ := start
  induction k with
  | zero => exact ⟨F, hF, hi⟩
  | succ k ih =>
    obtain ⟨G, hG, hGi⟩ := project (N := 2 * Module.finrank ℝ E + 1 + k)
      (Module.finrank_fin_fun ℝ) hF (by omega)
    exact ih G hG (hGi (by omega) hi)

/-- `geo.manifolds.whitney.proof`. A compact manifold of dimension `m` has an embedding in
`ℝ^{2m+1}` and an immersion in `ℝ^{2m}`. -/
theorem whitney (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
    [T2Space M] :
    (∃ F : M → EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) ∞ F ∧
      (∀ p, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E + 1))) F p)) ∧
      Topology.IsEmbedding F) ∧
    ∃ F : M → EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E))) ∞ F ∧
      ∀ p, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Module.finrank ℝ E))) F p) := by
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨⟨isEmptyElim, fun p => isEmptyElim p, fun p => isEmptyElim p,
      .of_subsingleton _⟩, isEmptyElim, fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  obtain ⟨F, hF, hi⟩ := lowered (M := M) I
  obtain ⟨G, hG, -⟩ := project (N := 2 * Module.finrank ℝ E) (Module.finrank_fin_fun ℝ) hF
    (by omega)
  let e (n : ℕ) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  obtain ⟨h1, h2⟩ := hF.linear (e (2 * Module.finrank ℝ E + 1)).toContinuousLinearMap
    (e _).injective
  obtain ⟨h3, h4⟩ := hG.linear (e (2 * Module.finrank ℝ E)).toContinuousLinearMap (e _).injective
  -- an injective continuous map of a compact space is an embedding
  exact ⟨⟨_, h1, h2, (h1.continuous.isClosedEmbedding ((e _).injective.comp hi)).isEmbedding⟩,
    _, h3, h4⟩

end Arche.Lessons.Manifolds.Whitney
