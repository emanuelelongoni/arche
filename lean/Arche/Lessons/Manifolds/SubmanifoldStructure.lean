import Arche.Lessons.Manifolds.Submanifolds

/-! A submanifold is a manifold with the first `k` coordinates of its adapted charts, the inclusion
is smooth, and a smooth map with values in the submanifold is smooth as a map to it
(`geo.manifolds.manifold`). -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Submanifolds
namespace Arche.Lessons.Manifolds.SubmanifoldStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {k l : ℕ} {L : Set M}

lemma mem_of_slice {φ : Chart I M (Coord k l)} (hA : Adapted φ L) {a : Fin k → ℝ}
    (ha : (a, 0) ∈ φ.target) : φ.symm (a, 0) ∈ L :=
  (hA _ (mem_source φ ha)).2 (by rw [right_inv φ ha])

open Classical in
/-- The first `k` coordinates of an adapted chart, as a chart of `L`. -/
def subChart (φ : Chart I M (Coord k l)) (hA : Adapted φ L) (q : L) :
    OpenPartialHomeomorph L (Fin k → ℝ) where
  toFun x := (φ x).1
  invFun a := if h : (a, 0) ∈ φ.target then ⟨φ.symm (a, 0), mem_of_slice hA h⟩ else q
  source := {x | (x : M) ∈ φ.source}
  target := {a | (a, 0) ∈ φ.target}
  map_source' x hx := by
    have h1 := mem_target φ hx
    have h2 := (hA _ hx).1 x.2
    change ((φ x).1, (0 : Fin l → ℝ)) ∈ φ.target
    rw [← h2]; exact h1
  map_target' a ha := by
    replace ha : (a, 0) ∈ φ.target := ha
    change ((dite _ _ _ : L) : M) ∈ φ.source
    rw [dite_eq_left ha]; exact mem_source φ ha
  left_inv' x hx := by
    have h2 := (hA _ hx).1 x.2
    have h3 : ((φ x).1, (0 : Fin l → ℝ)) = φ x := by rw [← h2]
    have h1 : ((φ x).1, (0 : Fin l → ℝ)) ∈ φ.target := by rw [h3]; exact mem_target φ hx
    rw [dite_eq_left h1]
    apply Subtype.ext
    change φ.symm ((φ x).1, 0) = x
    rw [h3]; exact left_inv φ hx
  right_inv' a ha := by
    replace ha : (a, 0) ∈ φ.target := ha
    rw [dite_eq_left ha]
    change (φ (φ.symm (a, 0))).1 = a
    rw [right_inv φ ha]
  open_source := φ.open_source.preimage continuous_subtypeVal
  open_target := φ.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (φ.contMDiffOn.continuousOn.comp continuous_subtypeVal.continuousOn fun _ h => h)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    have h : ContinuousOn (fun a : Fin k → ℝ => φ.symm (a, (0 : Fin l → ℝ)))
        {a | (a, 0) ∈ φ.target} :=
      φ.symm.contMDiffOn.continuousOn.comp (by fun_prop) fun _ h => h
    refine (continuousOn_iff_continuous_domRestrict.1 h).congr fun a => ?_
    simp only [domRestrict_apply, comp_apply]
    rw [dite_eq_left (show ((a : Fin k → ℝ), (0 : Fin l → ℝ)) ∈ φ.target from a.2)]

open Classical in
lemma subChart_symm {φ : Chart I M (Coord k l)} (hA : Adapted φ L) (q : L) {a : Fin k → ℝ}
    (ha : (a, 0) ∈ φ.target) : (((subChart φ hA q).symm a : L) : M) = φ.symm (a, 0) := by
  change ((dite _ _ _ : L) : M) = _
  rw [dite_eq_left ha]

variable (hL : IsSubmanifold I k l L)

/-- The adapted chart at a point of `L`. -/
def adapted (q : L) : Chart I M (Coord k l) := (hL q q.2).choose

lemma adapted_mem (q : L) : (q : M) ∈ (adapted hL q).source := (hL q q.2).choose_spec.1

lemma adapted_spec (q : L) : Adapted (adapted hL q) L := (hL q q.2).choose_spec.2

/-- The charts of a submanifold. -/
abbrev charted : ChartedSpace (Fin k → ℝ) L where
  atlas := range fun q => subChart (adapted hL q) (adapted_spec hL q) q
  chartAt q := subChart (adapted hL q) (adapted_spec hL q) q
  mem_chart_source q := adapted_mem hL q
  chart_mem_atlas q := ⟨q, rfl⟩

/-- A submanifold is a smooth manifold. -/
lemma isManifold : letI := charted hL; IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ L := by
  let _ := charted hL
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨q, rfl⟩ ⟨q', rfl⟩
  let φ := adapted hL q
  let ψ := adapted hL q'
  intro a ha
  have ha1 : (a, 0) ∈ φ.target := ha.1.1
  have h3 := subChart_symm (adapted_spec hL q) q ha1
  have ha2 : φ.symm (a, 0) ∈ ψ.source := by
    have h2 : (((subChart φ (adapted_spec hL q) q).symm a : L) : M) ∈ ψ.source := ha.1.2
    rwa [h3] at h2
  have h1 : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Coord k l) ∞
      (fun a : Fin k → ℝ => ψ (φ.symm (a, (0 : Fin l → ℝ)))) a := by
    have e1 : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Coord k l) ∞
        (fun a : Fin k → ℝ => (a, (0 : Fin l → ℝ))) a :=
      (contDiff_id.prodMk contDiff_const).contDiffAt.contMDiffAt
    have e2 := ContMDiffAt.comp a (g := φ.symm)
      (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds ha1)) e1
    exact ContMDiffAt.comp a (g := ψ) (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds ha2)) e2
  refine ((contDiffAt_fst.comp a h1.contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
  have ho : IsOpen {a : Fin k → ℝ | (a, (0 : Fin l → ℝ)) ∈ φ.target} :=
    φ.open_target.preimage (by fun_prop)
  filter_upwards [ho.mem_nhds ha1] with b hb
  change (ψ (((subChart φ (adapted_spec hL q) q).symm b : L) : M)).1 = _
  rw [show (((subChart φ (adapted_spec hL q) q).symm b : L) : M) = φ.symm (b, 0) from
    subChart_symm (adapted_spec hL q) q hb]
  rfl

/-- The inclusion of a submanifold is smooth. -/
lemma inclusion_smooth : letI := charted hL
    ContMDiff 𝓘(ℝ, Fin k → ℝ) I ∞ (Subtype.val : L → M) := by
  let _ := charted hL
  have := isManifold hL
  intro q
  let φ := adapted hL q
  let c := subChart φ (adapted_spec hL q) q
  have hc : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ c q :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source _ q)
  have hq : q ∈ c.source := adapted_mem hL q
  have e1 : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Coord k l) ∞
      (fun a : Fin k → ℝ => (a, (0 : Fin l → ℝ))) (c q) :=
    (contDiff_id.prodMk contDiff_const).contDiffAt.contMDiffAt
  have e2 := ContMDiffAt.comp (c q) (g := φ.symm)
    (φ.symm.contMDiffOn.contMDiffAt (φ.open_target.mem_nhds (c.map_source hq))) e1
  refine (e2.comp q hc).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hq] with x hx
  have h1 := subChart_symm (adapted_spec hL q) q (c.map_source hx)
  exact (congrArg Subtype.val (c.left_inv hx)).symm.trans h1

/-- A smooth map with values in a submanifold is smooth as a map to it. -/
lemma lift_smooth {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]
    {f : P → L} (hf : ContMDiff J I ∞ fun p => (f p : M)) :
    letI := charted hL; ContMDiff J 𝓘(ℝ, Fin k → ℝ) ∞ f := by
  let _ := charted hL
  have := isManifold hL
  intro p
  let q := f p
  let φ := adapted hL q
  let c := subChart φ (adapted_spec hL q) q
  have hcont : Continuous f := continuous_induced_rng.2 hf.continuous
  have hq : f p ∈ c.source := adapted_mem hL q
  have h1 : ContMDiffAt J 𝓘(ℝ, Fin k → ℝ) ∞ (c ∘ f) p := by
    have e1 := ContMDiffAt.comp p (g := φ) (φ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hq))
      (hf p)
    exact ContMDiffAt.comp p (g := Prod.fst) (f := fun p => φ (f p))
      (contDiff_fst.contDiffAt (x := φ (f p))).contMDiffAt e1
  have h2 : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ c.symm (c (f p)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) (c.map_source hq)
  refine (h2.comp p h1).congr_of_eventuallyEq ?_
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hq)] with x hx
  exact (c.left_inv hx).symm

end Arche.Lessons.Manifolds.SubmanifoldStructure
