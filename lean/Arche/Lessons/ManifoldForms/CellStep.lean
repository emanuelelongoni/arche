import Arche.Lessons.ManifoldForms.Index
import Arche.Lessons.ManifoldForms.Join

/-! Passing a critical level: the conclusion of Steps 2 to 4 of `top.morse.handle.proof`, and the
finiteness of the set of the critical points in Step 5. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace Arche.Lessons.ManifoldForms.CellStep
open Arche.Lessons.Manifolds.ChartFields Descend Lower Join Index

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (V m) M] [IsManifold (𝓡 m) ∞ M]
  [IsManifold (𝓡 m) 1 M] [T2Space M] [SecondCountableTopology M]

/-- A smaller domain for the coordinates. -/
lemma shrink {f : M → ℝ} {c : ℝ} {p : M} {k l : ℕ} (F : Form (𝓡 m) f c p k l) {U : Set M} (hU : IsOpen U)
    (hp : p ∈ U) : ∃ F' : Form (𝓡 m) f c p k l, F'.φ.source ⊆ U := by
  let S : Set (P k l) := F.φ.target ∩ F.φ.symm ⁻¹' U
  have oS : IsOpen S := F.φ.symm.toOpenPartialHomeomorph.isOpen_inter_preimage hU
  refine ⟨⟨restr F.φ oS, (restr_source _ oS).2 ⟨F.mem, mem_target _ F.mem, ?_⟩, F.zero, fun q hq =>
    F.eq q ((restr_source _ oS).1 hq).1⟩, fun q hq => ?_⟩
  · change F.φ.symm (F.φ p) ∈ U; rwa [left_inv _ F.mem]
  · have h := (restr_source _ oS).1 hq
    have h2 : F.φ.symm (F.φ q) ∈ U := h.2.2
    rwa [left_inv _ h.1] at h2

/-- Part (b). -/
theorem pass {f : M → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f) {c ε₀ : ℝ} (h0 : 0 < ε₀)
    (hK : IsCompact (f ⁻¹' Icc (c - ε₀) (c + ε₀))) {J : Type} [Fintype J] {p : J → M} (hp : Injective p)
    {k : J → ℕ} (hc : ∀ j, f (p j) = c) (hn : ∀ j, Nondeg (m := m) f (p j) (k j))
    (hcrit : ∀ q ∈ f ⁻¹' Icc (c - ε₀) (c + ε₀), Crit (𝓡 m) f q → ∃ j, q = p j) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (e : J → Set M) (Φ : ∀ j, C(Cells.Complex.D (k j), M)),
      (∀ j, IsCell {q | f q ≤ c - ε} (e j) (Φ j)) ∧
      (∀ j, e j ⊆ {q | f q ≤ c + ε} \ {q | f q ≤ c - ε}) ∧ (∀ i j, i ≠ j → Disjoint (e i) (e j)) ∧
      (∀ A ⊆ {q | f q ≤ c - ε} ∪ ⋃ j, e j, IsClosed A ↔
        IsClosed (A ∩ {q | f q ≤ c - ε}) ∧ ∀ j, IsClosed (Φ j ⁻¹' A)) ∧
      Retract ({q | f q ≤ c - ε} ∪ ⋃ j, e j) {q | f q ≤ c + ε} := by
  choose l _ F using fun j => exists_form hf (hn j)
  obtain ⟨U, U1, U2⟩ := (Set.finite_range p).t2_separation
  choose F' hF' using fun j => shrink (F j).some (U1 (p j)).2 (U1 (p j)).1
  have disj : ∀ i j q, q ∈ (F' i).φ.source → q ∈ (F' j).φ.source → i = j := by
    intro i j q h1 h2
    by_contra h
    exact Set.disjoint_left.1 (U2 (mem_range_self i) (mem_range_self j) (hp.ne h)) (hF' i h1) (hF' j h2)
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ∀ z : P (k j) (l j), ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ 3 * ε → z ∈ (F' j).φ.target := by
    refine eventually_all.2 fun j => ?_
    have h1 : (0 : P (k j) (l j)) ∈ (F' j).φ.target := by
      have := mem_target _ (F' j).mem; rwa [(F' j).zero] at this
    obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 ((F' j).φ.open_target.mem_nhds h1)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r ^ 2 / 3 by positivity)] with ε hε z hz
    refine hr ?_
    rw [mem_ball_zero_iff, Prod.norm_def]
    refine max_lt ?_ ?_ <;> refine lt_of_pow_lt_pow_left₀ 2 r0.le ?_ <;>
      nlinarith [hε.2, sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  filter_upwards [small, Ioo_mem_nhdsGT h0] with ε h1 h2
  obtain ⟨μ, m1, m2, m3, m4⟩ := exists_mu h2.1
  have sub : f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' Icc (c - ε₀) (c + ε₀) := fun q hq =>
    ⟨by linarith [hq.1, h2.2], by linarith [hq.2, h2.2]⟩
  let S : Setup (𝓡 m) M J :=
    { f := f, smooth := hf, c := c, ε := ε, pos := h2.1, p := p, k := k, l := l
      F := fun j => ⟨(F' j).φ, (F' j).mem, (F' j).zero, fun q hq => by rw [← hc j]; exact (F' j).eq q hq⟩
      disj := disj, ball := h1
      comp := hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) sub
      crit := fun q hq => hcrit q (sub hq)
      μ := μ, μ_smooth := m1, μ0 := m2, μz := m3, dμ := m4 }
  have cl : IsClosed {q | f q ≤ c - ε} := isClosed_le hf.continuous continuous_const
  refine ⟨cell S, char S, isCell S, fun j q hq => ⟨(join S).1 (Or.inr (mem_iUnion.2 ⟨j, hq⟩)),
    fun h => Set.disjoint_left.1 (cell_off S j) hq h⟩, fun i j => cell_disj S, fun A hA => ?_, join S⟩
  refine ⟨fun h => ⟨h.inter cl, fun j => h.preimage (char S j).continuous⟩, fun ⟨h3, h4⟩ => ?_⟩
  have e : A = (A ∩ {q | f q ≤ c - ε}) ∪ ⋃ j, char S j '' (char S j ⁻¹' A) := by
    ext q
    constructor
    · intro hq
      rcases hA hq with h | h
      · exact Or.inl ⟨hq, h⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        rw [← (isCell S j).image] at hj
        obtain ⟨z, -, rfl⟩ := hj
        exact Or.inr (mem_iUnion.2 ⟨j, z, hq, rfl⟩)
    · rintro (h | h)
      · exact h.1
      · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 h; exact hz
  rw [e]
  have : ∀ j, CompactSpace (Cells.Complex.D (S.k j)) := fun j => isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact h3.union (isClosed_iUnion_of_finite fun j => ((h4 j).isCompact.image (char S j).continuous).isClosed)

/-- In the coordinates of Morse's lemma there is no other critical point. -/
lemma isolated {f : M → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f) {c : ℝ} {p : M} {k l : ℕ}
    (F : Form (𝓡 m) f c p k l) {q : M} (hq : q ∈ F.φ.source) (hc : Crit (𝓡 m) f q) : q = p := by
  have ht := mem_target _ hq
  have h1 : F.φ q = 0 := by
    set z := F.φ q
    have h2 := df_e hf F.φ ht (-z.1, z.2)
    rw [left_inv _ hq, show df (𝓡 m) f q = 0 from hc] at h2
    have h3 : f ∘ F.φ.symm =ᶠ[𝓝 z] fun z => c - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
      filter_upwards [F.φ.open_target.mem_nhds ht] with w hw
      change f (F.φ.symm w) = _
      rw [F.eq _ (mem_source _ hw), right_inv _ hw]
    have h4 : HasFDerivAt (fun z : P k l => c - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) _ z :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).norm_sq.const_sub c).add (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).norm_sq
    rw [h3.fderiv_eq, h4.fderiv] at h2
    simp at h2
    have h5 : ‖z.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    have h6 : ‖z.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    exact Prod.ext (by simpa using h5) (by simpa using h6)
  rw [← left_inv _ hq, h1, ← F.zero, left_inv _ F.mem]

/-- Step 5: there are finitely many critical points. -/
theorem finite_crit [CompactSpace M] {f : M → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f)
    (hn : ∀ p, Crit (𝓡 m) f p → ∃ k, Nondeg (m := m) f p k) : {p | Crit (𝓡 m) f p}.Finite := by
  have near : ∀ p : M, ∃ U ∈ 𝓝 p, ∀ q ∈ U, Crit (𝓡 m) f q → q = p := by
    intro p
    by_cases hp : Crit (𝓡 m) f p
    · obtain ⟨k, hk⟩ := hn p hp
      obtain ⟨l, -, ⟨F⟩⟩ := exists_form hf hk
      exact ⟨F.φ.source, F.φ.open_source.mem_nhds F.mem, fun q hq h => isolated hf F hq h⟩
    · obtain ⟨U, hU, Y, -, h2⟩ := local_field hf hp
      refine ⟨U, hU, fun q hq h => ?_⟩
      have := h2 q hq
      rw [show df (𝓡 m) f q = 0 from h] at this
      exact absurd (show (0 : ℝ) = -1 from this) (by norm_num)
  choose U hU h using near
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun p _ => hU p
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hp, hq'⟩ := mem_iUnion₂.1 (ht (mem_univ q))
  rw [h p q hq' hq]; exact hp

end Arche.Lessons.ManifoldForms.CellStep
