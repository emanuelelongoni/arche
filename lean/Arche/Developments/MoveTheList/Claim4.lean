import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

set_option autoImplicit false

namespace Arche.Developments.MoveTheList.Claim4

open Polynomial

/-!
Certificate for the claim `m4` of `dev.lin.annihilate.cyclic.move-the-list`, stated in the problem
"A field made of matrices".
-/

/-- The matrix `(0 1; 1 1)` over the field with two elements. -/
def M : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

/-- The polynomials in `M` are `0`, `1`, `M` and `1 + M`. -/
theorem range_aeval_M :
    Set.range (fun p : (ZMod 2)[X] => aeval M p) =
      ((({0, 1, M, 1 + M} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2)))) : Set _) := by
  have hadd : ∀ A ∈ ({0, 1, M, 1 + M} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))),
      ∀ B ∈ ({0, 1, M, 1 + M} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))),
        A + B ∈ ({0, 1, M, 1 + M} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by decide
  have hmul : ∀ A ∈ ({0, 1, M, 1 + M} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))),
      A * M ∈ ({0, 1, M, 1 + M} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by decide
  have hC : ∀ a : ZMod 2, a • (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
      ({0, 1, M, 1 + M} : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by decide
  refine Set.Subset.antisymm ?_ fun A hA => ?_
  · rintro _ ⟨p, rfl⟩
    refine Finset.mem_coe.2 ?_
    change aeval M p ∈ _
    induction p using Polynomial.induction_on with
    | C a => rw [aeval_C, Algebra.algebraMap_eq_smul_one]; exact hC a
    | add p q hp hq => rw [map_add]; exact hadd _ hp _ hq
    | monomial k a h =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      exact hmul _ h
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨X, by simp⟩
    · exact ⟨1 + X, by simp⟩

/-- The characteristic polynomial of `M` is irreducible, so that `M` is an example of the claim. -/
theorem irreducible_charpoly_M : Irreducible M.charpoly := by
  have hdeg : M.charpoly.natDegree = 2 := by simp [Matrix.charpoly_natDegree_eq_dim]
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun x hx => ?_
  rw [Matrix.charpoly_fin_two, IsRoot.def] at hx
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hx
  revert hx
  revert x
  decide

/-- The claim `m4`. That the dimension is at least 1 need not be assumed: it follows from the
irreducibility, since the characteristic polynomial of the space `{0}` is 1. -/
theorem certificate :
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T : Module.End K V), Irreducible (LinearMap.charpoly T) →
      -- every vector other than 0 is cyclic
      (∀ v : V, v ≠ 0 → ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
        ∀ i, b i = (T ^ (i : ℕ)) v) ∧
      -- every polynomial in `T` that is not 0 has an inverse that is a polynomial in `T`
      (∀ f : K[X], aeval T f ≠ 0 →
        ∃ g : K[X], aeval T g * aeval T f = 1 ∧ aeval T f * aeval T g = 1)) ∧
    -- the example over the field with two elements
    Irreducible M.charpoly ∧
    (Set.range fun p : (ZMod 2)[X] => aeval M p).ncard = 4 := by
  refine ⟨?_, irreducible_charpoly_M, ?_⟩
  · intro K V _ _ _ _ T hT
    -- a polynomial that the characteristic polynomial does not divide is invertible at `T`
    have key : ∀ f : K[X], ¬ LinearMap.charpoly T ∣ f → ∃ g : K[X], aeval T g * aeval T f = 1 := by
      intro f hf
      obtain ⟨a, g, h⟩ := (hT.coprime_iff_not_dvd).2 hf
      refine ⟨g, ?_⟩
      have := congrArg (aeval T) h
      rwa [map_add, map_mul, map_mul, LinearMap.aeval_self_charpoly, mul_zero, zero_add,
        map_one] at this
    refine ⟨fun v hv => ?_, fun f hf => ?_⟩
    · have hli : LinearIndependent K
          (fun i : Fin (Module.finrank K V) => (T ^ (i : ℕ)) v) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        set p : K[X] := ∑ i : Fin (Module.finrank K V), C (c i) * X ^ (i : ℕ) with hp
        have hpv : aeval T p v = 0 := by
          rw [← hc]
          simp [hp, LinearMap.sum_apply]
        have hp0 : p = 0 := by
          by_contra hne
          have hnd : ¬ LinearMap.charpoly T ∣ p := by
            intro hd
            have h1 := degree_le_of_dvd hd hne
            have h2 : p.degree < (Module.finrank K V : ℕ) := degree_sum_fin_lt _
            rw [degree_eq_natDegree hT.ne_zero, LinearMap.charpoly_natDegree] at h1
            exact absurd h2 (not_lt.2 h1)
          obtain ⟨g, hg⟩ := key p hnd
          apply hv
          have := congrArg (fun A : Module.End K V => A v) hg
          simpa [hpv] using this.symm
        intro i
        have := congrArg (fun q : K[X] => q.coeff i) hp0
        simpa [hp, finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this
      have hpos : 0 < Module.finrank K V := Module.finrank_pos_iff_exists_ne_zero.2 ⟨v, hv⟩
      have : Nonempty (Fin (Module.finrank K V)) := ⟨⟨0, hpos⟩⟩
      exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), fun i => by simp⟩
    · obtain ⟨g, hg⟩ := key f fun ⟨q, hq⟩ => hf (by
        rw [hq, map_mul, LinearMap.aeval_self_charpoly, zero_mul])
      refine ⟨g, hg, ?_⟩
      rw [← map_mul, mul_comm, map_mul, hg]
  · rw [range_aeval_M, Set.ncard_coe_finset]
    decide

end Arche.Developments.MoveTheList.Claim4
