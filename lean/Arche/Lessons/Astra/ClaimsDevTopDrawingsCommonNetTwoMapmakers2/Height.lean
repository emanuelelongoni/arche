import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Smooth
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Extrema

namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Height
noncomputable section

open Set Filter IsManifold
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields
open Arche.Lessons.ManifoldForms.Descend Arche.Lessons.ManifoldForms.Index
open Arche.Lessons.ManifoldForms.Lower
open Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
open Arche.Lessons.SurfaceWords Words Words.Gluing NormalForm SurfaceList

variable {M : Type} [TopologicalSpace M] [ChartedSpace (V 2) M] [IsManifold (𝓡 2) ∞ M]
  [T2Space M] [SecondCountableTopology M] {f : M → ℝ} {p : M}

section
variable [IsManifold (𝓡 2) 1 M]

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 2) 1 M] in
/-- Every neighbourhood of the critical point contains the points obtained by
small displacements in its Morse coordinates. -/
private lemma move {k l : ℕ} (F : Form (𝓡 2) f (f p) p k l)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : V k, ∀ y : V l, ‖x‖ < r → ‖y‖ < r →
      ∃ q ∈ U, f q = f p - ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have ht := F.φ.open_target.mem_nhds (mem_target F.φ F.mem)
  have hc := F.φ.symm.contMDiffOn.continuousOn.continuousAt ht
  have hu : F.φ.target ∩ F.φ.symm ⁻¹' U ∈ 𝓝 (0 : P k l) := by
    rw [← F.zero]
    exact inter_mem ht (hc.preimage_mem_nhds (by rwa [left_inv F.φ F.mem]))
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨r, hr, fun x y hx hy => ?_⟩
  have hxy := h (show (x, y) ∈ Metric.ball (0 : P k l) r from by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt hx hy)
  refine ⟨F.φ.symm (x, y), hxy.2, ?_⟩
  rw [F.eq _ (mem_source _ hxy.1), right_inv _ hxy.1]

/-- In dimension two the two extremum tests distinguish all three indices.
In particular the number of points of each index is intrinsic. -/
private theorem tests (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {i : ℕ}
    (hi : Nondeg (m := 2) f p i) :
    i ≤ 2 ∧ (i = 0 ↔ IsLocalMin f p) ∧ (i = 2 ↔ IsLocalMax f p) := by
  obtain ⟨l, hil, ⟨F⟩⟩ := exists_form hf hi
  refine ⟨by omega, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro rfl
    filter_upwards [F.φ.open_source.mem_nhds F.mem] with q hq
    change f p ≤ f q
    rw [F.eq q hq, Subsingleton.elim (F.φ q).1 (0 : V 0), norm_zero]
    nlinarith [sq_nonneg ‖(F.φ q).2‖]
  · intro hm
    by_contra hn
    obtain ⟨r, hr, h⟩ := move F (U := {q | f p ≤ f q}) hm
    let x : V i := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ (r/2)
    have hx : ‖x‖ = r/2 := by simp [x, EuclideanSpace.single, PiLp.norm_single, hr.le]
    obtain ⟨q, hq, e⟩ := h x 0 (hx.trans_lt (half_lt_self hr)) (by simpa)
    change f p ≤ f q at hq
    rw [hx, norm_zero] at e
    nlinarith [sq_pos_of_pos hr]
  · intro hi
    have hl : l = 0 := by omega
    subst l
    filter_upwards [F.φ.open_source.mem_nhds F.mem] with q hq
    change f q ≤ f p
    rw [F.eq q hq, Subsingleton.elim (F.φ q).2 (0 : V 0), norm_zero]
    nlinarith [sq_nonneg ‖(F.φ q).1‖]
  · intro hm
    by_contra hn
    obtain ⟨r, hr, h⟩ := move F (U := {q | f q ≤ f p}) hm
    let y : V l := EuclideanSpace.single ⟨0, by omega⟩ (r/2)
    have hy : ‖y‖ = r/2 := by simp [y, EuclideanSpace.single, PiLp.norm_single, hr.le]
    obtain ⟨q, hq, e⟩ := h 0 y (by simpa) (hy.trans_lt (half_lt_self hr))
    change f q ≤ f p at hq
    rw [hy, norm_zero] at e
    nlinarith [sq_pos_of_pos hr]

private lemma unique (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {i j : ℕ}
    (hi : Nondeg (m := 2) f p i) (hj : Nondeg (m := 2) f p j) : i = j := by
  obtain ⟨bi, ai, ci⟩ := tests hf hi
  obtain ⟨bj, aj, cj⟩ := tests hf hj
  have h0 := ai.trans aj.symm
  have h2 := ci.trans cj.symm
  omega

end

variable [CompactSpace M]

/-- Count actual points, with the index specified by the Hessian.
Each point belongs to exactly one of the three sets. -/
theorem counts (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    (hn : ∀ p, Crit (𝓡 2) f p → ∃ i, Nondeg (m := 2) f p i) :
    let n := fun i => Nat.card {p // Nondeg (m := 2) f p i}
    {p | Crit (𝓡 2) f p}.Finite ∧
    Nat.card {p // Crit (𝓡 2) f p} = n 0 + n 1 + n 2 ∧
    (n 0 : ℤ) - n 1 + n 2 = Smooth.chi ℚ M := by
  classical
  intro n
  let _ : IsManifold (𝓡 2) 1 M := IsManifold.of_le (n := ∞) (by simp)
  choose! k hk using hn
  obtain ⟨fin, _, hh⟩ := (Arche.Lessons.ManifoldForms.Handle.certificate hf).2.2 k hk
  let Z (i : ℕ) := {p | Crit (𝓡 2) f p ∧ k p = i}
  have eq (i : ℕ) : Z i = {p | Nondeg (m := 2) f p i} := by
    ext p
    constructor
    · rintro ⟨hc, rfl⟩
      exact hk p hc
    · intro h
      exact ⟨h.1, unique hf (hk p h.1) h⟩
  have card (i) : (Z i).ncard = n i := congrArg Set.ncard (eq i)
  have fz (i : ℕ) : (Z i).Finite := fin.subset fun _ h => h.1
  have dj (i j : ℕ) (h : i ≠ j) : Disjoint (Z i) (Z j) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h (h₁.2.symm.trans h₂.2)
  have cover : {p | Crit (𝓡 2) f p} = Z 0 ∪ Z 1 ∪ Z 2 := by
    ext p
    constructor
    · intro hp
      have hb := Extrema.bound hf hk p hp
      rcases (show k p = 0 ∨ k p = 1 ∨ k p = 2 by omega) with e | e | e
      · exact .inl (.inl ⟨hp, e⟩)
      · exact .inl (.inr ⟨hp, e⟩)
      · exact .inr ⟨hp, e⟩
    · rintro ((h | h) | h) <;> exact h.1
  refine ⟨fin, ?_, ?_⟩
  · change {p | Crit (𝓡 2) f p}.ncard = _
    rw [cover, ncard_union_eq (disjoint_union_left.mpr ⟨dj 0 2 (by decide), dj 1 2 (by decide)⟩)
          ((fz 0).union (fz 1)) (fz 2),
        ncard_union_eq (dj 0 1 (by decide)) (fz 0) (fz 1), card, card, card]
  · have h : ∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i * (Z i).ncard = Smooth.chi ℚ M :=
      (hh ℚ).2.2
    simp only [card, Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h
    omega

/-- A sphere with two handles and the given pit and peak counts. -/
theorem passes (e : M ≃ₜ Surface (S 2)) (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    (hn : ∀ p, Crit (𝓡 2) f p → ∃ i, Nondeg (m := 2) f p i)
    (pits : Nat.card {p // Nondeg (m := 2) f p 0} = 3)
    (peaks : Nat.card {p // Nondeg (m := 2) f p 2} = 2) :
    Nat.card {p // Nondeg (m := 2) f p 1} = 7 := by
  have balance := (counts hf hn).2.2
  simp only [Smooth.orientable ℚ 2 e, pits, peaks] at balance
  omega

private lemma parity (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    (hn : ∀ p, Crit (𝓡 2) f p → ∃ i, Nondeg (m := 2) f p i) :
    Odd (Nat.card {p // Crit (𝓡 2) f p}) ↔ Odd (Smooth.chi ℚ M) := by
  obtain ⟨_, total, balance⟩ := counts hf hn
  dsimp only at total balance
  rw [← Int.odd_natCast]
  let passes := Nat.card {p // Nondeg (m := 2) f p 1}
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - passes, by unfold passes; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + passes, by unfold passes; omega⟩

/-- Count all critical points, exclude the three even cases and exhibit the
possibility on every closed smooth surface homeomorphic to the projective plane. -/
theorem odd :
    (∀ f : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f →
      (∀ p, Crit (𝓡 2) f p → ∃ i, Nondeg (m := 2) f p i) →
      let n := Nat.card {p // Crit (𝓡 2) f p}
      (Odd n ↔ Odd (Smooth.chi ℚ M)) ∧
      (Odd n → IsEmpty (M ≃ₜ Surface (S 0)) ∧ IsEmpty (M ≃ₜ Surface (S 1)) ∧
        IsEmpty (M ≃ₜ Surface (crosscaps 2))) ∧
      ((M ≃ₜ Surface (crosscaps 1)) → Odd n)) ∧
    ((M ≃ₜ Surface (crosscaps 1)) → ∃ g : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g ∧
      (∀ p, Crit (𝓡 2) g p → ∃ i, Nondeg (m := 2) g p i) ∧
      {p | Crit (𝓡 2) g p}.Finite ∧ Odd (Nat.card {p // Crit (𝓡 2) g p})) := by
  have one (e : M ≃ₜ Surface (crosscaps 1)) : Odd (Smooth.chi ℚ M) := by
    rw [Smooth.nonorientable ℚ le_rfl e]
    norm_num
  constructor
  · intro f hf hn n
    refine ⟨parity hf hn, ?_, fun e => (parity hf hn).mpr (one e)⟩
    intro ho
    obtain ⟨k, hk⟩ := (parity hf hn).mp ho
    refine ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
    · rw [Smooth.orientable ℚ 0 e] at hk
      omega
    · rw [Smooth.orientable ℚ 1 e] at hk
      omega
    · rw [Smooth.nonorientable ℚ (by decide : 1 ≤ 2) e] at hk
      omega
  · intro e
    obtain ⟨g, hg, fin, good⟩ := Morse.compact (𝓡 2) M
    obtain ⟨k, hk⟩ := Extrema.indices hg good
    have hn : ∀ p, Crit (𝓡 2) g p → ∃ i, Nondeg (m := 2) g p i :=
      fun p hp => ⟨k p, hk p hp⟩
    exact ⟨g, hg, hn, fin, (parity hg hn).mpr (one e)⟩

end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Height

