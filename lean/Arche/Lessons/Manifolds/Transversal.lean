import Arche.Lessons.Manifolds.Sard
import Arche.Lessons.Manifolds.LiftedFlows
import Arche.Lessons.Manifolds.SubmanifoldStructure

/-! Almost every member of a family is transversal (`geo.manifolds.transversal`): Sard's theorem is
applied to the projection of the solutions for all parameters to the parameters. -/

set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff Topology Manifold
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Submanifolds
open Arche.Lessons.Manifolds.SubmanifoldStructure Arche.Lessons.Manifolds.Sard
namespace Arche.Lessons.Manifolds.Transversal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' H'' S : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace S] [ChartedSpace H'' S]
  {k c : ℕ} {Z : Set N}

/-- `f` is transversal to `Z`: where `f p` lies in `Z`, each tangent vector of `N` is the sum of one
in the image of the derivative and one that is tangent to `Z`. -/
def Transversal (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') (f : M → N)
    (Z : Set N) : Prop :=
  ∀ p, f p ∈ Z → ∀ u : TangentSpace J (f p), ∃ v : TangentSpace I p,
    ∃ z ∈ TangentVectors J Z (f p), u = mfderiv I J f p v + z

/-- The derivative of the last `c` coordinates of `f` in a chart. -/
lemma snd_deriv (ψ : Chart J N (Coord k c)) {f : M → N} (hf : ContMDiff I J ∞ f) {p : M}
    (hp : f p ∈ ψ.source) (v : TangentSpace I p) :
    @Eq (Fin c → ℝ) (mfderiv I 𝓘(ℝ, Fin c → ℝ) (fun x => (ψ (f x)).2) p v)
      (d ψ (f p) (mfderiv I J f p v)).2 := by
  have h1 := mfderiv_comp_apply p (g := ψ) (f := f) (ψ.mdifferentiableAt (by simp) hp)
    ((hf p).mdifferentiableAt (by simp)) v
  have h2 := mfderiv_comp_apply p (g := (Prod.snd : Coord k c → Fin c → ℝ)) (f := ψ ∘ f)
    (contDiff_snd.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((ψ.mdifferentiableAt (by simp) hp).comp p ((hf p).mdifferentiableAt (by simp))) v
  refine h2.trans ?_
  rw [mfderiv_eq_fderiv, fderiv_snd]
  exact congrArg Prod.snd h1

/-- The sum of two tangent vectors of a submanifold is tangent to it. -/
lemma tangent_add (hZ : IsSubmanifold J k c Z) {q : N} (hq : q ∈ Z) {v w : TangentSpace J q}
    (hv : v ∈ TangentVectors J Z q) (hw : w ∈ TangentVectors J Z q) :
    v + w ∈ TangentVectors J Z q := by
  obtain ⟨ψ, hψ, hA⟩ := hZ q hq
  rw [mem_tangent_iff hA hψ hq] at *
  have : d ψ q (v + w) = d ψ q v + d ψ q w := map_add (d ψ q) v w
  rw [this, Prod.snd_add, hv, hw, add_zero]

lemma tangent_zero (hZ : IsSubmanifold J k c Z) {q : N} (hq : q ∈ Z) :
    (0 : TangentSpace J q) ∈ TangentVectors J Z q := by
  obtain ⟨ψ, hψ, hA⟩ := hZ q hq
  rw [mem_tangent_iff hA hψ hq]
  exact congrArg Prod.snd (map_zero (d ψ q))

variable [IsManifold I ∞ M] [I.Boundaryless] [IsManifold J ∞ N] [J.Boundaryless]
  [IsManifold K ∞ S] [K.Boundaryless]

/-- Step 1, at one point: transversal means that `0` is a regular value of the last `c`
coordinates of `f`, and they become the last coordinates of a chart. -/
lemma chart_at {f : M → N} (hf : ContMDiff I J ∞ f) (hZ : IsSubmanifold J k c Z)
    (ht : Transversal I J f Z) {p : M} (hp : f p ∈ Z) : c ≤ Module.finrank ℝ E ∧
      ∃ φ : Chart I M (Coord (Module.finrank ℝ E - c) c), p ∈ φ.source ∧ Adapted φ (f ⁻¹' Z) ∧
        ∀ v : TangentSpace I p, v ∈ TangentVectors I (f ⁻¹' Z) p ↔
          mfderiv I J f p v ∈ TangentVectors J Z (f p) := by
  obtain ⟨ψ, hψ, hA⟩ := hZ (f p) hp
  let g : M → Fin c → ℝ := fun x => (ψ (f x)).2
  let O : Set M := f ⁻¹' ψ.source
  have hO : IsOpen O := ψ.open_source.preimage hf.continuous
  have hg : ContMDiffOn I 𝓘(ℝ, Fin c → ℝ) ∞ g O := contDiff_snd.contMDiff.comp_contMDiffOn
    (ψ.contMDiffOn.comp hf.contMDiffOn fun _ h => h)
  -- `Dg(q) Df(p)` is surjective
  have hs : Surjective (mfderiv I 𝓘(ℝ, Fin c → ℝ) g p) := by
    intro w
    obtain ⟨v, z, hz, hu⟩ := ht p hp (e ψ (ψ (f p)) (0, w))
    refine ⟨v, (snd_deriv ψ hf hψ v).trans ?_⟩
    have h1 : d ψ (f p) (e ψ (ψ (f p)) (0, w)) = (0, w) := by
      have := d_e ψ (mem_target ψ hψ) (0, w)
      rwa [left_inv ψ hψ] at this
    have h2 : d ψ (f p) (e ψ (ψ (f p)) (0, w)) =
        d ψ (f p) (mfderiv I J f p v) + d ψ (f p) z :=
      (congrArg (d ψ (f p)) hu).trans (map_add (d ψ (f p)) _ _)
    have h3 := congrArg Prod.snd (h1.symm.trans h2)
    rw [Prod.snd_add, (mem_tangent_iff hA hψ hp z).1 hz, add_zero] at h3
    exact h3.symm
  have hc : c ≤ Module.finrank ℝ E := by
    have := LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv I 𝓘(ℝ, Fin c → ℝ) g p : E →L[ℝ] (Fin c → ℝ)).toLinearMap) hs
    exact (Module.finrank_fin_fun (R := ℝ) (n := c)).symm.le.trans this
  obtain ⟨φ, hφ, hφO, hφg⟩ := LiftedFlows.submersion_chart (k := Module.finrank ℝ E - c)
    hO hg hψ hs (by omega)
  have hAφ : Adapted φ (f ⁻¹' Z) := fun x hx => by
    rw [hφg x hx]; exact hA (f x) (hφO hx)
  refine ⟨hc, φ, hφ, hAφ, fun v => ?_⟩
  rw [mem_tangent_iff hAφ hφ hp, mem_tangent_iff hA hψ hp, ← snd_deriv ψ hf hψ v]
  have h1 : (fun x => (φ x).2) =ᶠ[𝓝 p] g := by
    filter_upwards [φ.open_source.mem_nhds hφ] with x hx using hφg x hx
  have h2 := snd_deriv φ (f := id) contMDiff_id (p := p) hφ v
  rw [mfderiv_id] at h2
  have h3 : (d φ p v).2 = mfderiv I 𝓘(ℝ, Fin c → ℝ) (fun x => (φ x).2) p v := h2.symm
  rw [h3, h1.mfderiv_eq]
  exact Iff.rfl

/-- Step 1, which is part (a). The preimage is a submanifold of the same codimension, and its
tangent vectors are those that the derivative makes tangent to `Z`. -/
theorem preimage {f : M → N} (hf : ContMDiff I J ∞ f) (hZ : IsSubmanifold J k c Z)
    (ht : Transversal I J f Z) :
    IsSubmanifold I (Module.finrank ℝ E - c) c (f ⁻¹' Z) ∧
      ((f ⁻¹' Z).Nonempty → c ≤ Module.finrank ℝ E) ∧
      ∀ p, f p ∈ Z → TangentVectors I (f ⁻¹' Z) p =
        {v | mfderiv I J f p v ∈ TangentVectors J Z (f p)} := by
  refine ⟨fun p hp => ?_, fun ⟨p, hp⟩ => (chart_at hf hZ ht hp).1, fun p hp => ?_⟩
  · obtain ⟨-, φ, h1, h2, -⟩ := chart_at hf hZ ht hp
    exact ⟨φ, h1, h2⟩
  · obtain ⟨-, φ, -, -, h⟩ := chart_at hf hZ ht hp
    ext v; exact h v

/-- The derivative of the inclusion of a submanifold has tangent vectors as values. -/
lemma inclusion_tangent {L : Set M} (hL : IsSubmanifold I k c L) (q : L) :
    letI := charted hL
    ∀ x : TangentSpace 𝓘(ℝ, Fin k → ℝ) q,
      mfderiv 𝓘(ℝ, Fin k → ℝ) I (Subtype.val : L → M) q x ∈ TangentVectors I L (q : M) := by
  let _ := charted hL
  have := isManifold hL
  intro x
  obtain ⟨φ, hφ, hA⟩ := hL q q.2
  rw [mem_tangent_iff hA hφ q.2, ← snd_deriv φ (inclusion_smooth hL) hφ x]
  have h1 : (fun y : L => (φ (y : M)).2) =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [(φ.open_source.preimage continuous_subtypeVal).mem_nhds hφ] with y hy
    exact (hA y hy).1 y.2
  rw [h1.mfderiv_eq, mfderiv_const]; rfl

variable {F : M × S → N}

/-- Step 2. If `s` is a regular value of the projection `π (p, s) = s` of the solutions, then `f_s`
is transversal to `Z`. -/
theorem regular_parameter (hF : ContMDiff (I.prod K) J ∞ F) (hZ : IsSubmanifold J k c Z)
    (ht : Transversal (I.prod K) J F Z) {s : S} :
    letI := charted (preimage hF hZ ht).1
    RegularValue 𝓘(ℝ, Fin (Module.finrank ℝ (E × E'') - c) → ℝ) K
      (fun q : (F ⁻¹' Z : Set (M × S)) => (q : M × S).2) s →
    Transversal I J (fun p => F (p, s)) Z := by
  let hE := (preimage hF hZ ht).1
  let _ := charted hE
  have := isManifold hE
  intro hs p hp u
  obtain ⟨⟨v, w⟩, z, hz, hu⟩ := ht (p, s) hp u
  let q : (F ⁻¹' Z : Set (M × S)) := ⟨(p, s), hp⟩
  -- a tangent vector of the set of solutions with the second component `w`
  obtain ⟨x, hx⟩ := hs q rfl w
  let t : E × E'' := mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ (E × E'') - c) → ℝ) (I.prod K)
    (Subtype.val : (F ⁻¹' Z : Set (M × S)) → M × S) q x
  have ht2 : t.2 = w := by
    have h1 := mfderiv_comp_apply q (g := (Prod.snd : M × S → S)) (I' := I.prod K)
      mdifferentiableAt_snd ((inclusion_smooth hE q).mdifferentiableAt (by simp)) x
    rw [mfderiv_snd] at h1
    exact h1.symm.trans hx
  let D : E × E'' →L[ℝ] E' := mfderiv (I.prod K) J F (p, s)
  have hz' : D t ∈ TangentVectors J Z (F (p, s)) := by
    have h1 := inclusion_tangent hE q x
    rw [(preimage hF hZ ht).2.2 (p, s) hp] at h1
    exact h1
  -- the derivative of `f_s`
  have hfs : ∀ a : E, @Eq E' (mfderiv I J (fun p => F (p, s)) p a) (D (a, 0)) := by
    intro a
    have h1 := mfderiv_comp_apply p (g := F) (f := fun p : M => (p, s)) (I' := I.prod K)
      ((hF _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const) a
    rw [mfderiv_prod_left] at h1
    exact h1
  refine ⟨v - t.1, (show TangentSpace J (F (p, s)) from D t) + z, tangent_add hZ hp hz' hz, ?_⟩
  have h2 : ((v : E), (w : E'')) = (v - t.1, 0) + t := by
    ext <;> simp [ht2]
  let z₀ : E' := z
  have h3 : D (v, w) + z₀ = D (v - t.1, 0) + (D t + z₀) := by rw [h2, map_add, add_assoc]
  exact hu.trans (h3.trans (congrArg (fun a : E' => a + (D t + z₀)) (hfs (v - t.1)).symm))

variable [SecondCountableTopology M] [SecondCountableTopology S]

/-- Step 3, which is part (b). The parameters `s` for which `f_s` is not transversal to `Z` form a
set of measure zero. -/
theorem parameters (hF : ContMDiff (I.prod K) J ∞ F) (hZ : IsSubmanifold J k c Z)
    (ht : Transversal (I.prod K) J F Z) :
    MeasureZero K {s | ¬ Transversal I J (fun p => F (p, s)) Z} := by
  let hE := (preimage hF hZ ht).1
  let _ := charted hE
  have := isManifold hE
  let π : (F ⁻¹' Z : Set (M × S)) → S := fun q => (q : M × S).2
  have hπ : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (E × E'') - c) → ℝ) K ∞ π :=
    contMDiff_snd.comp (inclusion_smooth hE)
  intro χ
  refine measure_mono_null (image_mono (inter_subset_inter_left _ fun s hs => ?_))
    ((sard hπ).1 χ)
  by_contra hcon
  exact hs (regular_parameter hF hZ ht fun x hx => by_contra fun h => hcon ⟨x, h, hx⟩)

/-! ### Translations -/

variable {n : ℕ} {f : M → Fin n → ℝ} {Y : Set (Fin n → ℝ)}

/-- In `ℝ^n` as a manifold measure zero has the usual meaning. -/
lemma volume_eq_zero {A : Set (Fin n → ℝ)} (h : MeasureZero 𝓘(ℝ, Fin n → ℝ) A) :
    volume A = 0 := by
  let L := lin (Fin n → ℝ)
  have h1 : volume (L '' A) = 0 := by
    have := h L.toDiffeomorph.toPartialDiffeomorph
    rwa [show A ∩ L.toDiffeomorph.toPartialDiffeomorph.source = A from inter_univ A] at this
  let μ : Measure (Fin n → ℝ) := Measure.map L.symm volume
  have hμ : μ.IsAddHaarMeasure := L.symm.isAddHaarMeasure_map volume
  refine Measure.absolutelyContinuous_isAddHaarMeasure volume μ ?_
  change Measure.map L.symm.toHomeomorph.toMeasurableEquiv volume A = 0
  rw [MeasurableEquiv.map_apply]
  refine Eq.trans (congrArg _ ?_) h1
  exact (L.toEquiv.image_eq_preimage_symm A).symm

/-- The map `F (p, a) = f p + a` is transversal to each submanifold. -/
lemma translation_transversal (hf : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ f)
    (hY : IsSubmanifold 𝓘(ℝ, Fin n → ℝ) k c Y) :
    ContMDiff (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun q : M × (Fin n → ℝ) => f q.1 + q.2) ∧
    Transversal (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ)
      (fun q : M × (Fin n → ℝ) => f q.1 + q.2) Y := by
  have hF : ContMDiff (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun q : M × (Fin n → ℝ) => f q.1 + q.2) := (hf.comp contMDiff_fst).add contMDiff_snd
  refine ⟨hF, ?_⟩
  rintro ⟨p, a⟩ hp u
  refine ⟨((0 : E), (u : Fin n → ℝ)), 0, tangent_zero hY hp, ?_⟩
  -- the derivative in the direction of `a` is the identity
  have h1 := mfderiv_comp_apply a (g := fun q : M × (Fin n → ℝ) => f q.1 + q.2)
    (f := fun a => (p, a)) (I' := I.prod 𝓘(ℝ, Fin n → ℝ)) ((hF _).mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) u
  rw [mfderiv_prod_right] at h1
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (fun a => f p + a) a
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) :=
    ((hasFDerivAt_id a).const_add (f p)).hasMFDerivAt
  have h3 := (DFunLike.congr_fun h2.mfderiv u).symm.trans h1
  exact h3.trans (add_zero _).symm

/-- Step 4. Almost every translation of `f` is transversal to `Y`. -/
theorem translations (hf : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ f)
    (hY : IsSubmanifold 𝓘(ℝ, Fin n → ℝ) k c Y) :
    volume {a | ¬ Transversal I 𝓘(ℝ, Fin n → ℝ) (fun p => f p + a) Y} = 0 := by
  obtain ⟨hF, ht⟩ := translation_transversal hf hY
  have h := parameters hF hY ht
  exact volume_eq_zero h

/-- If `f` is transversal to `Y` and meets it, then `n ≤ dim M + dim Y`. -/
lemma dimensions (hY : IsSubmanifold 𝓘(ℝ, Fin n → ℝ) k c Y)
    (ht : Transversal I 𝓘(ℝ, Fin n → ℝ) f Y) {p : M} (hp : f p ∈ Y) :
    n ≤ Module.finrank ℝ E + k := by
  obtain ⟨ψ, hψ, hA⟩ := hY (f p) hp
  -- the two spaces span `ℝ^n`
  let D : E →L[ℝ] (Fin n → ℝ) := mfderiv I 𝓘(ℝ, Fin n → ℝ) f p
  let T : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (e ψ (ψ (f p))).comp (ContinuousLinearMap.inl ℝ (Fin k → ℝ) (Fin c → ℝ))
  have hs : Surjective (D.coprod T) := by
    intro u
    obtain ⟨v, z, hz, hu⟩ := ht p hp u
    refine ⟨(v, (d ψ (f p) z).1), ?_⟩
    have h1 : ((d ψ (f p) z).1, (0 : Fin c → ℝ)) = d ψ (f p) z := by
      rw [← (mem_tangent_iff hA hψ hp z).1 hz]
    have h2 : T (d ψ (f p) z).1 = z := by
      change e ψ (ψ (f p)) ((d ψ (f p) z).1, 0) = z
      rw [h1]; exact e_d ψ hψ z
    rw [ContinuousLinearMap.coprod_apply, h2]; exact hu.symm
  have := LinearMap.finrank_le_finrank_of_surjective (f := (D.coprod T).toLinearMap) hs
  rwa [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at this

/-- `geo.manifolds.transversal.proof`, parts (a), (b) and (c). -/
theorem transversal :
    (∀ {f : M → N} {k c : ℕ} {Z : Set N}, ContMDiff I J ∞ f → IsSubmanifold J k c Z →
      Transversal I J f Z → IsSubmanifold I (Module.finrank ℝ E - c) c (f ⁻¹' Z) ∧
        ((f ⁻¹' Z).Nonempty → c ≤ Module.finrank ℝ E) ∧
        ∀ p, f p ∈ Z → TangentVectors I (f ⁻¹' Z) p =
          {v | mfderiv I J f p v ∈ TangentVectors J Z (f p)}) ∧
    (∀ {F : M × S → N} {k c : ℕ} {Z : Set N}, ContMDiff (I.prod K) J ∞ F →
      IsSubmanifold J k c Z → Transversal (I.prod K) J F Z →
        MeasureZero K {s | ¬ Transversal I J (fun p => F (p, s)) Z}) ∧
    (∀ {n k c : ℕ} {f : M → Fin n → ℝ} {Y : Set (Fin n → ℝ)},
      ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ f → IsSubmanifold 𝓘(ℝ, Fin n → ℝ) k c Y →
        volume {a | ¬ Transversal I 𝓘(ℝ, Fin n → ℝ) (fun p => f p + a) Y} = 0 ∧
        (Module.finrank ℝ E + k < n → ∀ a, Transversal I 𝓘(ℝ, Fin n → ℝ) (fun p => f p + a) Y →
          ∀ p, f p + a ∉ Y)) := by
  refine ⟨preimage, parameters, fun {n k c f Y} hf hY => ⟨?_, fun hd a ht p hp => ?_⟩⟩
  · exact translations hf hY
  · exact absurd (dimensions (f := fun p => f p + a) hY ht hp) (not_le.2 hd)

end Arche.Lessons.Manifolds.Transversal
