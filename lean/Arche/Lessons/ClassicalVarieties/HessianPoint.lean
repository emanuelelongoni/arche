import Arche.Lessons.ClassicalVarieties.CubicForms
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A point of the surface at which the second derivatives are degenerate

Step 1 of geo.classical-varieties.cubic-line.proof. Two forms of positive degree in four
variables have a common zero, by Krull's height theorem and the Nullstellensatz.
-/

noncomputable section

namespace Arche.Lessons.ClassicalVarieties.HessianPoint

open MvPolynomial Shared CubicForms

variable {K : Type*} [Field K]

/-- Put 0 for the first `k` variables. -/
def kill (K : Type*) [Field K] (k : ℕ) :
    MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
  aeval fun i => if (i : ℕ) < k then 0 else X i

/-- The point 0 of a space of rank 4 has height at least 3. -/
theorem height_origin : 3 ≤ (vanishingIdeal K {(0 : Fin 4 → K)}).height := by
  let P : ℕ → Ideal (MvPolynomial (Fin 4) K) := fun k =>
    RingHom.ker (kill K k : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 4) K)
  have prime : ∀ k, (P k).IsPrime := fun k => RingHom.ker_isPrime _
  have lt : ∀ k (hk : k < 4), P k < P (k + 1) := by
    intro k hk
    have comp : (kill K (k + 1)).comp (kill K k) = kill K (k + 1) := by
      apply algHom_ext
      intro i
      simp only [kill, AlgHom.comp_apply, aeval_X]
      split_ifs with h1 h2 h2
      · simp
      · omega
      · rw [aeval_X, ite_eq_left h2]
      · rw [aeval_X, ite_eq_right h2]
    refine lt_of_le_of_ne (fun f hf => ?_) fun e => ?_
    · change kill K k f = 0 at hf
      change kill K (k + 1) f = 0
      rw [← comp, AlgHom.comp_apply, hf, map_zero]
    · have h1 : (X ⟨k, hk⟩ : MvPolynomial (Fin 4) K) ∈ P (k + 1) := by
        simp [P, RingHom.mem_ker, kill]
      rw [← e] at h1
      simp [P, RingHom.mem_ker, kill] at h1
  have le : P 3 ≤ vanishingIdeal K {(0 : Fin 4 → K)} := by
    intro f hf
    rw [mem_vanishingIdeal_singleton_iff]
    have comp : (aeval (0 : Fin 4 → K)).comp (kill K 3) = aeval (0 : Fin 4 → K) := by
      apply algHom_ext
      intro i
      simp only [kill, AlgHom.comp_apply, aeval_X]
      split_ifs <;> simp
    change kill K 3 f = 0 at hf
    rw [← comp, AlgHom.comp_apply, hf, map_zero]
  have := prime 0
  have := prime 1
  have := prime 2
  have := prime 3
  have h0 := Ideal.height_add_one_le_of_lt_of_isPrime (lt 0 (by norm_num))
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (lt 1 (by norm_num))
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (lt 2 (by norm_num))
  calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
    _ ≤ (P 0).height + 1 + 1 + 1 := by gcongr; exact zero_le
    _ ≤ (P 1).height + 1 + 1 := by gcongr
    _ ≤ (P 2).height + 1 := by gcongr
    _ ≤ (P 3).height := h2
    _ ≤ _ := Ideal.height_mono le

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem eval_origin {n : ℕ} {f : MvPolynomial (Fin 4) K} (hf : f.IsHomogeneous n) (n0 : n ≠ 0) :
    eval 0 f = 0 := by
  have := euler hf 0
  simpa [n0] using this

/-- Two forms of positive degree in four variables have a common zero that is not 0. -/
theorem common_zero {m n : ℕ} {f g : MvPolynomial (Fin 4) K} (hf : f.IsHomogeneous m)
    (hg : g.IsHomogeneous n) (m0 : m ≠ 0) (n0 : n ≠ 0) :
    ∃ x, x ≠ 0 ∧ eval x f = 0 ∧ eval x g = 0 := by
  classical
  by_contra hc
  push Not at hc
  have mem : vanishingIdeal K {(0 : Fin 4 → K)} ∈
      (Ideal.span (({f, g} : Finset (MvPolynomial (Fin 4) K)) : Set _)).minimalPrimes := by
    have hp : (vanishingIdeal K {(0 : Fin 4 → K)}).IsPrime :=
      (isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨0, rfl⟩).isPrime
    refine ⟨⟨hp, ?_⟩, ?_⟩
    · rw [Ideal.span_le]
      intro q hq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hq
      rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
      rcases hq with rfl | rfl
      exacts [eval_origin hf m0, eval_origin hg n0]
    · rintro Q ⟨hQ, le⟩ -
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) Q]
      apply vanishingIdeal_anti_mono
      intro x hx
      have hx' := mem_zeroLocus_iff.mp hx
      by_contra x0
      refine hc x x0 ?_ ?_
      · have := hx' f (le (Ideal.subset_span (by simp)))
        rwa [aeval_eq_eval] at this
      · have := hx' g (le (Ideal.subset_span (by simp)))
        rwa [aeval_eq_eval] at this
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset mem
  have h2 := height_origin (K := K)
  have h3 : ({f, g} : Finset (MvPolynomial (Fin 4) K)).card ≤ 2 := Finset.card_le_two
  have h4 : (3 : ℕ∞) ≤ (2 : ℕ) := h2.trans (h1.trans (by exact_mod_cast h3))
  exact absurd h4 (by decide)

/-- Step 1: a point of the surface at which the matrix of the second derivatives is singular. -/
theorem exists_point {F : MvPolynomial (Fin 4) K} (hF : F.IsHomogeneous 3) :
    ∃ p, p ≠ 0 ∧ polar F p p p = 0 ∧ ∃ w, w ≠ 0 ∧ ∀ v, polar F p w v = 0 := by
  let M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K) :=
    Matrix.of fun i j => pderiv i (pderiv j F)
  have hM : M.det.IsHomogeneous 4 := by
    rw [Matrix.det_apply']
    refine IsHomogeneous.sum _ _ _ fun s _ => ?_
    have h1 : (∏ i, M (s i) i).IsHomogeneous (∑ _i : Fin 4, 1) :=
      IsHomogeneous.prod _ _ _ fun i _ => (hF.pderiv).pderiv
    have h2 : ((Equiv.Perm.sign s : ℤ) : MvPolynomial (Fin 4) K).IsHomogeneous 0 := by
      rw [← map_intCast (C : K →+* MvPolynomial (Fin 4) K)]
      exact isHomogeneous_C _ _
    simpa using h2.mul h1
  obtain ⟨p, p0, h1, h2⟩ := common_zero hF hM (by norm_num) (by norm_num)
  refine ⟨p, p0, by rw [← eval_eq hF, h1], ?_⟩
  rw [RingHom.map_det] at h2
  obtain ⟨w, w0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h2
  refine ⟨w, w0, fun v => ?_⟩
  have h3 := second hF p w v
  have h4 : ∑ j, ∑ k, eval p (pderiv j (pderiv k F)) * (w j * v k) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun hw k
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    calc _ = (∑ j, w j * eval p (pderiv j (pderiv k F))) * v k := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by
          rw [show (∑ j, w j * eval p (pderiv j (pderiv k F))) = 0 from this, zero_mul]
  rw [h4] at h3
  simpa using h3.symm

end Arche.Lessons.ClassicalVarieties.HessianPoint
