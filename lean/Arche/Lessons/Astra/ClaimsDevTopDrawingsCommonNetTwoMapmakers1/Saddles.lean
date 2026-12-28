import Arche.Lessons.ManifoldForms.Handle
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Four passes on a closed surface of Euler characteristic −2. -/

open Set Filter IsManifold
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Saddles
open Arche.Lessons.Manifolds.ChartFields
open Arche.Lessons.ManifoldForms
open Descend Lower Index

variable {M : Type} [TopologicalSpace M] [ChartedSpace (V 2) M] [IsManifold (𝓡 2) ∞ M]
  [T2Space M] [SecondCountableTopology M] {f : M → ℝ}

section
variable [IsManifold (𝓡 2) 1 M]

private lemma critical (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {p : M}
    (hp : (∀ q, f p ≤ f q) ∨ (∀ q, f q ≤ f p)) : Crit (𝓡 2) f p := by
  let φ := chart (𝓡 2) p
  have pφ : p ∈ φ.source := mem_chart p
  have h : IsLocalExtr (f ∘ φ.symm) (φ p) := by
    rcases hp with h | h
    · left
      exact Eventually.of_forall fun x => by
        change (f ∘ φ.symm) (φ p) ≤ (f ∘ φ.symm) x
        simp only [Function.comp_apply, left_inv φ pφ]; exact h _
    · right
      exact Eventually.of_forall fun x => by
        change (f ∘ φ.symm) x ≤ (f ∘ φ.symm) (φ p)
        simp only [Function.comp_apply, left_inv φ pφ]; exact h _
  refine ContinuousLinearMap.ext fun w => ?_
  have hw := df_e hf φ (mem_target φ pφ) (d φ p w)
  rw [left_inv φ pφ, e_d φ pφ, h.fderiv_eq_zero] at hw
  exact hw

/-- Each nonempty block of Morse coordinates gives a displacement in the corresponding direction. -/
private lemma directions (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {p : M} {k : ℕ}
    (hp : Nondeg (m := 2) f p k) :
    (0 < k → ∃ q, f q < f p) ∧ (k < 2 → ∃ q, f p < f q) := by
  obtain ⟨l, hkl, ⟨S⟩⟩ := exists_form hf hp
  have ht := mem_target S.φ S.mem
  rw [S.zero] at ht
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp S.φ.open_target 0 ht
  have move (u : V k) (v : V l) (hu : ‖u‖ < r) (hv : ‖v‖ < r) :
      ∃ q, f q = f p - ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hz : (u, v) ∈ S.φ.target := hb (by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      exact max_lt hu hv)
    refine ⟨S.φ.symm (u, v), ?_⟩
    rw [S.eq _ (mem_source S.φ hz), right_inv S.φ hz]
  have small {n : ℕ} (hn : 0 < n) : ∃ u : V n, ‖u‖ = r / 2 := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ (r / 2), ?_⟩
    rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
  constructor
  · intro hk
    obtain ⟨u, hu⟩ := small hk
    obtain ⟨q, hq⟩ := move u 0 (by rw [hu]; linarith) (by rwa [norm_zero])
    refine ⟨q, ?_⟩
    rw [hq, hu, norm_zero]
    nlinarith
  · intro hk
    obtain ⟨v, hv⟩ := small (show 0 < l by omega)
    obtain ⟨q, hq⟩ := move 0 v (by rwa [norm_zero]) (by rw [hv]; linarith)
    refine ⟨q, ?_⟩
    rw [hq, hv, norm_zero]
    nlinarith

end

/-- The Euler characteristic is the alternating sum of rational singular Betti numbers.
No orientation or distinctness of critical values is assumed. -/
theorem certificate [CompactSpace M] [ConnectedSpace M] (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    (hn : ∀ p, Crit (𝓡 2) f p → ∃ k, Nondeg (m := 2) f p k)
    (hχ : ∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i *
      Module.finrank ℚ (Arche.Lessons.Singular.Chains.HAbs ℚ M i) = -2) :
    4 ≤ Nat.card {p // Nondeg (m := 2) f p 1} := by
  classical
  have : IsManifold (𝓡 2) 1 M := IsManifold.of_le (n := ∞) (by simp)
  choose! k hk using hn
  obtain ⟨fin, -, h⟩ := (Handle.certificate hf).2.2 k hk
  let Z (i : ℕ) := {p : M | Crit (𝓡 2) f p ∧ k p = i}
  have pos (i : ℕ) (p : M) (hc : Crit (𝓡 2) f p) (hi : k p = i) : 0 < Nat.card (Z i) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨p, hc, hi⟩⟩, (fin.subset (show Z i ⊆ _ from fun _ hp => hp.1)).to_subtype⟩
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  have ca := critical hf (p := a) (.inl fun q => ha (mem_univ q))
  have cb := critical hf (p := b) (.inr fun q => hb (mem_univ q))
  have p0 := pos 0 a ca (by
    by_contra he
    obtain ⟨q, hq⟩ := (directions hf (hk a ca)).1 (Nat.pos_of_ne_zero he)
    exact hq.not_ge (ha (mem_univ q)))
  have p2 := pos 2 b cb (by
    obtain ⟨l, hl, -⟩ := exists_form hf (hk b cb)
    by_contra he
    obtain ⟨q, hq⟩ := (directions hf (hk b cb)).2 (by omega)
    exact hq.not_ge (hb (mem_univ q)))
  have e : ∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i * Nat.card (Z i) = -2 :=
    (h ℚ).2.2.trans hχ
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_mul, neg_one_mul] at e
  have : Finite {p // Nondeg (m := 2) f p 1} :=
    (fin.subset (show {p | Nondeg (m := 2) f p 1} ⊆ _ from fun _ hp => hp.1)).to_subtype
  refine le_trans (show 4 ≤ Nat.card (Z 1) by omega) (Nat.card_le_card_of_injective
    (fun p : Z 1 => ⟨p.val, by have hp := hk _ p.property.1; rw [p.property.2] at hp; exact hp⟩) ?_)
  exact fun _ _ he => Subtype.ext (congrArg (fun u : {p // Nondeg (m := 2) f p 1} => u.val) he)

end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Saddles
