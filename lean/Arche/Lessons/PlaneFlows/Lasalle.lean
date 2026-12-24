import Arche.Lessons.PlaneFlows.LimitSets
import Arche.Lessons.PlaneFlows.SharedB
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Arche.Lessons.PlaneFlows.Lasalle
open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {f : E → E} {V : E → ℝ} {U K : Set E} {x : ℝ → E}

/-- The union of all invariant sets that are contained in `Z`. -/
def largest (f : E → E) (U Z : Set E) : Set E := ⋃₀ {N | Invariant f U N ∧ N ⊆ Z}

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- A union of invariant sets is invariant. -/
lemma largest_invariant (Z : Set E) : Invariant f U (largest f U Z) := by
  refine ⟨sUnion_subset fun N hN => hN.1.1, fun y ⟨N, hN, hy⟩ => ?_⟩
  obtain ⟨x, hx, x0, h⟩ := hN.1.2 y hy
  exact ⟨x, hx, x0, fun t => ⟨N, hN, h t⟩⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- A solution that starts in a positively invariant set stays in it. -/
lemma stays (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hK : PosInvariant f U K)
    (hx : IsSol f U x (Ici 0)) (h0 : x 0 ∈ K) (t : ℝ) (ht : 0 ≤ t) : x t ∈ K := by
  obtain ⟨z, hz, z0, h⟩ := hK.2 _ h0
  rw [hx.eqOn hU hf hz isPreconnected_Ici self_mem_Ici z0.symm ht]
  exact h t ht

omit [FiniteDimensional ℝ E] in
/-- Step 1. `V` is constant on the limit set. -/
lemma step1 (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (cK : IsCompact K) (hKU : K ⊆ U)
    (hle : ∀ y ∈ K, lie f V y ≤ 0) (hx : IsSol f U x (Ici 0)) (hxK : ∀ t, 0 ≤ t → x t ∈ K) :
    ∃ l, ∀ y ∈ omega x, V y = l := by
  obtain ⟨C, hC⟩ := cK.exists_bound_of_continuousOn (hV.continuousOn.mono hKU)
  obtain ⟨l, -, -, lim⟩ := tendsto_of_antitone
    (hx.antitone' hU hV (convex_Ici 0) fun t ht => hle _ (hxK t ht)) (b := -C)
    fun t ht => neg_le_of_abs_le (hC _ (hxK t ht))
  refine ⟨l, fun y hy => ?_⟩
  have yU := hKU (LimitSets.subset cK.isClosed hxK hy)
  obtain ⟨τ, hτ, hy⟩ := hy
  exact tendsto_nhds_unique ((hV.continuousOn.continuousAt (hU.mem_nhds yU)).tendsto.comp hy)
    (lim.comp hτ)

/-- Step 2. The limit set is contained in the largest invariant subset of `Z`. -/
lemma step2 (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hV : ContDiffOn ℝ 1 V U)
    (cK : IsCompact K) (hKU : K ⊆ U) (hle : ∀ y ∈ K, lie f V y ≤ 0) (hx : IsSol f U x (Ici 0))
    (hxK : ∀ t, 0 ≤ t → x t ∈ K) :
    omega x ⊆ largest f U {y | y ∈ K ∧ lie f V y = 0} ∧
      Tendsto (fun t => infDist (x t) (largest f U {y | y ∈ K ∧ lie f V y = 0})) atTop (𝓝 0) := by
  obtain ⟨l, hl⟩ := step1 hU hV cK hKU hle hx hxK
  obtain ⟨⟨ne, -, -, sub, att⟩, inv⟩ := LimitSets.limitSets hU hf cK hKU hx hxK
  have inM : omega x ⊆ largest f U {y | y ∈ K ∧ lie f V y = 0} := by
    refine fun y hy => ⟨omega x, ⟨inv, fun y hy => ⟨sub hy, ?_⟩⟩, hy⟩
    obtain ⟨z, hz, z0, h⟩ := inv.2 y hy
    have d := (hz.chain hU hV (mem_univ 0)).hasDerivAt univ_mem
    have e : (fun t => V (z t)) = fun _ => l := funext fun t => hl _ (h t)
    rw [e, z0] at d
    exact d.unique (hasDerivAt_const _ _)
  exact ⟨inM, squeeze_zero (fun t => infDist_nonneg)
    (fun t => infDist_le_infDist_of_subset inM ne) att⟩

/-- ana.plane-flows.lasalle.proof. The principle in `ℝⁿ`; `M` is the union of all invariant sets
contained in `Z = {x ∈ K : V̇(x) = 0}`. The last claim is the remark on `M = {p}`. -/
theorem lasalle {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiffOn ℝ 1 f U)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiffOn ℝ 1 V U)
    {K : Set (EuclideanSpace ℝ (Fin n))} (cK : IsCompact K) (hK : PosInvariant f U K)
    (hle : ∀ x ∈ K, inner ℝ (gradient V x) (f x) ≤ 0)
    {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : M = ⋃₀ {N | Invariant f U N ∧ N ⊆ {x | x ∈ K ∧ inner ℝ (gradient V x) (f x) = 0}}) :
    Invariant f U M ∧
    (∀ x, IsSol f U x (Ici 0) → x 0 ∈ K →
      omega x ⊆ M ∧ Tendsto (fun t => infDist (x t) M) atTop (𝓝 0) ∧
        ∃ l, ∀ y ∈ omega x, V y = l) ∧
    ∀ p, M = {p} → ∀ x, IsSol f U x (Ici 0) → x 0 ∈ K → Tendsto x atTop (𝓝 p) := by
  have main (x) (hx : IsSol f U x (Ici 0)) (h0 : x 0 ∈ K) :
      omega x ⊆ M ∧ Tendsto (fun t => infDist (x t) M) atTop (𝓝 0) := by
    rw [hM]; exact step2 hU hf hV cK hK.1 hle hx (stays hU hf hK hx h0)
  refine ⟨hM ▸ largest_invariant _, fun x hx h0 => ⟨(main x hx h0).1, (main x hx h0).2,
    step1 hU hV cK hK.1 hle hx (stays hU hf hK hx h0)⟩, fun p hp x hx h0 => ?_⟩
  have := (main x hx h0).2
  rw [hp] at this
  simp only [infDist_singleton] at this
  exact tendsto_iff_dist_tendsto_zero.2 this
end Arche.Lessons.PlaneFlows.Lasalle
