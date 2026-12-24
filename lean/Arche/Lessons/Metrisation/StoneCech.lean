import Arche.Lessons.Metrisation.CompletelyRegular
import Mathlib.Topology.Compactness.Compact

/-! The Stone–Čech compactification as a closure in the cube of all functions to `[0,1]`.
Mathlib's `StoneCech` is not used. -/
namespace Arche.Lessons.Metrisation.StoneCech
open Set Topology CompletelyRegular
universe u v w

/-- The closure of the image of `X` in the cube of all its continuous functions to `[0,1]`. -/
def Beta (X : Type u) [TopologicalSpace X] : Type u := closure (range (e X))

variable {X : Type u} [TopologicalSpace X]

instance : TopologicalSpace (Beta X) := instTopologicalSpaceSubtype

/-- The map `e : X → βX`. -/
def unit (x : X) : Beta X := ⟨e X x, subset_closure ⟨x, rfl⟩⟩

/-- Step 1. A closed subset of the cube is a compact Hausdorff space. -/
instance : CompactSpace (Beta X) :=
  isCompact_iff_compactSpace.mp (isClosed_closure (s := range (e X))).isCompact

instance : T2Space (Beta X) := inferInstanceAs (T2Space (closure (range (e X))))

theorem unit_embedding (h : CR X) : IsEmbedding (unit (X := X)) :=
  (e_embedding h).codRestrict _ _

theorem unit_continuous : Continuous (unit (X := X)) :=
  (e_continuous X).subtype_mk _

theorem unit_dense : DenseRange (unit (X := X)) := by
  intro p
  refine closure_subtype.mpr ?_
  have h : range (e X) ⊆ Subtype.val '' range (unit (X := X)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨unit x, ⟨x, rfl⟩, rfl⟩
  exact closure_mono h p.2

/-- Property (a) of a map `e' : X → Z`, for the spaces `K` of one universe. -/
def Extends {Z : Type w} [TopologicalSpace Z] (e' : X → Z) : Prop :=
  ∀ (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : C(X, K)),
    ∃! g : C(Z, K), ∀ x, g (e' x) = f x

/-- The map of cubes in Step 2: a coordinate of `F t` is a coordinate of `t`. -/
def cubeMap {K : Type v} [TopologicalSpace K] (f : C(X, K))
    (t : C(X, unitInterval) → unitInterval) : C(K, unitInterval) → unitInterval :=
  fun g => t (g.comp f)

omit [TopologicalSpace X] in
/-- Two continuous maps to a Hausdorff space that agree on a dense set are equal. -/
lemma agree {Z : Type w} {K : Type v} [TopologicalSpace Z] [TopologicalSpace K] [T2Space K]
    {e' : X → Z} (d : DenseRange e') {g h : C(Z, K)} (eq : ∀ x, g (e' x) = h (e' x)) : g = h :=
  ContinuousMap.coe_injective (d.equalizer g.continuous h.continuous (funext eq))

/-- Step 2. Extension: `F` maps the closure to `e_K(K)`, and `e_K` is inverted there. -/
theorem extension : Extends.{u, v, u} (unit (X := X)) := by
  intro K _ _ _ f
  have cont : Continuous (cubeMap f) := continuous_pi fun g => continuous_apply (g.comp f)
  have square (x : X) : cubeMap f (e X x) = e K (f x) := rfl
  have closed : IsClosed (cubeMap f ⁻¹' range (e K)) :=
    (isCompact_range (e_continuous K)).isClosed.preimage cont
  have inside : closure (range (e X)) ⊆ cubeMap f ⁻¹' range (e K) :=
    closure_minimal (by rintro _ ⟨x, rfl⟩; exact ⟨f x, (square x).symm⟩) closed
  let back : K ≃ₜ range (e K) := (e_embedding (ofCompact K)).toHomeomorph
  let g : C(Beta X, K) := ⟨fun p => back.symm ⟨cubeMap f p.1, inside p.2⟩,
    back.symm.continuous.comp ((cont.comp continuous_subtypeVal).subtype_mk _)⟩
  have hg (x : X) : g (unit x) = f x := by
    change back.symm _ = _
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (square x)
  exact ⟨g, hg, fun h hh => agree unit_dense fun x => (hh x).trans (hg x).symm⟩

/-- Step 2, bounded real functions: take a closed interval for `K`. -/
theorem realExtension (f : C(X, ℝ)) (bounded : ∃ M, ∀ x, |f x| ≤ M) :
    ∃! g : C(Beta X, ℝ), ∀ x, g (unit x) = f x := by
  obtain ⟨M, hM⟩ := bounded
  obtain ⟨g, hg, _⟩ := extension (Icc (-M) M)
    ⟨fun x => ⟨f x, abs_le.mp (hM x)⟩, f.continuous.subtype_mk _⟩
  have hg' (x : X) : (g (unit x) : ℝ) = f x := congrArg Subtype.val (hg x)
  exact ⟨⟨fun p => g p, continuous_subtypeVal.comp g.continuous⟩, hg',
    fun h hh => agree unit_dense fun x => (hh x).trans (hg' x).symm⟩

/-- Step 3. Uniqueness: the two extensions `h` and `k` are inverse to each other. -/
theorem unique {Z : Type w} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (e' : C(X, Z))
    (toBeta : Extends.{u, u, w} e') (toZ : Extends.{u, w, w} e') :
    ∃! h : Beta X ≃ₜ Z, ∀ x, h (unit x) = e' x := by
  obtain ⟨h, hh, _⟩ := extension Z e'
  obtain ⟨k, hk, _⟩ := toBeta (Beta X) ⟨unit, unit_continuous⟩
  have kh : k.comp h = ContinuousMap.id _ :=
    (extension (Beta X) ⟨unit, unit_continuous⟩).unique
      (fun x => by simpa [hh x] using hk x) (fun _ => rfl)
  have hk' : h.comp k = ContinuousMap.id _ :=
    (toZ Z e').unique (fun x => (congrArg h (hk x)).trans (hh x)) (fun _ => rfl)
  refine ⟨⟨⟨h, k, fun p => DFunLike.congr_fun kh p, fun z => DFunLike.congr_fun hk' z⟩,
    h.continuous, k.continuous⟩, hh, fun h' hh' => ?_⟩
  have : (⟨h', h'.continuous⟩ : C(Beta X, Z)) = h :=
    agree unit_dense fun x => (hh' x).trans (hh x).symm
  exact Homeomorph.ext fun p => DFunLike.congr_fun this p

/-- `top.metrisation.stone-cech.proof-by-cubes`. For a completely regular `X` the space `βX` and
the embedding with a dense image, (a) for `K` in every universe, (b) for `Z` in every universe,
and bounded real functions. -/
theorem stoneCech (X : Type u) [TopologicalSpace X] (h : CR X) :
    ∃ (B : Type u) (_ : TopologicalSpace B) (j : X → B),
      CompactSpace B ∧ T2Space B ∧ IsEmbedding j ∧ DenseRange j ∧
      (∀ (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : C(X, K)),
        ∃! g : C(B, K), ∀ x, g (j x) = f x) ∧
      (∀ (Z : Type w) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (e' : C(X, Z)),
        Extends.{u, u, w} e' → Extends.{u, w, w} e' →
        ∃! h : B ≃ₜ Z, ∀ x, h (j x) = e' x) ∧
      ∀ f : C(X, ℝ), (∃ M, ∀ x, |f x| ≤ M) → ∃! g : C(B, ℝ), ∀ x, g (j x) = f x :=
  ⟨Beta X, inferInstance, unit, inferInstance, inferInstance, unit_embedding h, unit_dense,
    extension, fun _ _ _ _ => unique, realExtension⟩

end Arche.Lessons.Metrisation.StoneCech
