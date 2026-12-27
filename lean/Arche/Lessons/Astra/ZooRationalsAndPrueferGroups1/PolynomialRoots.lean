import Mathlib

namespace Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.PolynomialRoots
open Polynomial

lemma simple (n : ℕ) (hn : 0 < n) :
    (nthRoots n (1 : ℂ)).Nodup := by
  classical
  let f : ℂ[X] := X ^ n - C 1
  have degree : f.natDegree = n := natDegree_X_pow_sub_C _
  have nz : f ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at degree
    omega
  change f.roots.Nodup
  apply Multiset.nodup_iff_count_le_one.mpr
  intro w
  rw [count_roots]
  apply le_of_not_gt
  intro repeated
  obtain ⟨root,der⟩ := (one_lt_rootMultiplicity_iff_isRoot nz).mp repeated
  have hw : w^n = 1 := by simpa [f,IsRoot.def,sub_eq_zero] using root
  have ne : w ≠ 0 := by
    intro e
    rw [e,zero_pow hn.ne'] at hw
    exact zero_ne_one hw
  have val : (n : ℂ) * w^(n-1) = 0 := by
    simpa [f,IsRoot.def,derivative_X_pow] using der
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ ne) val

theorem certificate (n : ℕ) (hn : 0 < n) :
    (∀ z : ℂˣ, z ∈ rootsOfUnity n ℂ ↔ (z : ℂ)^n = 1) ∧
    IsCyclic (rootsOfUnity n ℂ) ∧ Nat.card (rootsOfUnity n ℂ) = n := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have finite : Finite (rootsOfUnity n ℂ) :=
    Finite.of_equiv _ (rootsOfUnityEquivNthRoots ℂ n).symm
  refine ⟨fun z => ?_,isCyclic_of_injective_ringHom
    ((Units.coeHom ℂ).comp (rootsOfUnity n ℂ).subtype) (fun _ _ h => Subtype.ext (Units.ext h)),?_⟩
  · rw [mem_rootsOfUnity]
    exact ⟨fun h => by rw [← Units.val_pow_eq_pow_val,h]; rfl,
      fun h => Units.ext (by rw [Units.val_pow_eq_pow_val,h]; rfl)⟩
  rw [Nat.card_congr (rootsOfUnityEquivNthRoots ℂ n),Nat.card_eq_fintype_card]
  change ((nthRoots n (1 : ℂ)).attach.dedup).card = n
  rw [Multiset.dedup_eq_self.mpr (simple n hn).attach,Multiset.card_attach,nthRoots,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_X_pow_sub_C]

end Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.PolynomialRoots
