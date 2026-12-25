import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Developments.ForcedToShare.Claim2

open Module Submodule

/-!
Certificate for the claim `m2` of `dev.lin.dimension.meeting.forced-to-share`, stated in the pause
on `k` subspaces. "Dimension `n - 1`" is written `finrank (H i) + 1 = n`, and "at least `n - k`" is
written `n ≤ finrank (⨅ i, H i) + k`, so that no subtraction is cut off at 0.
-/

/-- `k` subspaces of dimension `n - 1` have an intersection of dimension at least `n - k`. -/
theorem le_finrank_iInf {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (k : ℕ) (H : Fin k → Submodule K V)
    (hH : ∀ i, finrank K (H i) + 1 = finrank K V) :
    finrank K V ≤ finrank K (⨅ i, H i : Submodule K V) + k := by
  induction k with
  | zero => rw [iInf_of_empty, finrank_top]; omega
  | succ k ih =>
    have h := ih (fun i => H i.succ) fun i => hH i.succ
    have e : (⨅ i, H i) = H 0 ⊓ ⨅ i : Fin k, H i.succ := by
      refine le_antisymm (le_inf (iInf_le _ _) (le_iInf fun i => iInf_le _ _)) ?_
      refine le_iInf fun i => ?_
      refine Fin.cases inf_le_left (fun j => ?_) i
      exact inf_le_right.trans (iInf_le (fun j : Fin k => H j.succ) j)
    have hs := finrank_sup_add_finrank_inf_eq (H 0) (⨅ i : Fin k, H i.succ)
    have hl := finrank_le (H 0 ⊔ ⨅ i : Fin k, H i.succ)
    have h0 := hH 0
    rw [e]
    omega

/-- The claim `m2`. -/
theorem certificate (K : Type*) [Field K] :
    -- `k` subspaces of dimension `n - 1`
    (∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n k : ℕ)
      (H : Fin k → Submodule K V), finrank K V = n → (∀ i, finrank K (H i) + 1 = n) →
      n ≤ finrank K (⨅ i, H i : Submodule K V) + k) ∧
    -- one equation whose coefficients are not all 0 has solutions of dimension `n - 1`
    (∀ (n : ℕ) (a : Fin n → K), a ≠ 0 → ∃ S : Submodule K (Fin n → K),
      (∀ x, x ∈ S ↔ ∑ j, a j * x j = 0) ∧ finrank K S + 1 = n) ∧
    -- `k` homogeneous equations in `n > k` unknowns have a solution other than 0
    (∀ (n k : ℕ) (A : Fin k → Fin n → K), k < n →
      ∃ x : Fin n → K, x ≠ 0 ∧ ∀ i, ∑ j, A i j * x j = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _ n k H hV hH
    subst hV
    exact le_finrank_iInf k H hH
  · intro n a ha
    let f : (Fin n → K) →ₗ[K] K := Fintype.linearCombination K a
    have hf : ∀ x, f x = ∑ j, a j * x j := fun x => by
      simp [f, Fintype.linearCombination_apply, mul_comm]
    refine ⟨LinearMap.ker f, fun x => by rw [LinearMap.mem_ker, hf], ?_⟩
    have hne : f ≠ 0 := by
      intro h
      apply ha
      ext i
      have := hf (Pi.single i 1)
      rw [h] at this
      simpa [Pi.single_apply] using this.symm
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (LinearMap.ext h)
    have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun c =>
      ⟨(c / f x) • x, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hx]⟩
    have := f.finrank_range_add_finrank_ker
    rw [hr, finrank_top, finrank_self, finrank_fin_fun] at this
    omega
  · intro n k A hk
    obtain ⟨x, hx, h0⟩ := exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin (Matrix.of A)) (by simpa using hk))
    refine ⟨x, h0, fun i => ?_⟩
    simpa [Matrix.mulVec, dotProduct] using congrFun (LinearMap.mem_ker.1 hx) i

end Arche.Developments.ForcedToShare.Claim2
