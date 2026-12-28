import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Complement

open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (N : Module.End K V) (v : V) (f : V →ₗ[K] K) (m : ℕ)

noncomputable def observe : V →ₗ[K] (Fin m → K) :=
  LinearMap.pi fun j : Fin m => f.comp (N ^ j.val)

def row (i : Fin m) := (N ^ i.val) v

/-- Look at the first nonzero coefficient, testing it from the far end. -/
theorem detected (hn : N ^ m = 0) (hf : f ((N ^ (m-1)) v) = 1) :
    LinearIndependent K (observe N f m ∘ row N v m) := by
  classical
  rw [linearIndependent_iff']
  intro s c h i hi
  by_contra hci
  let t := s.filter fun j => c j ≠ 0
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi,hci⟩⟩
  let k := t.min' ht
  obtain ⟨hks,hk⟩ := Finset.mem_filter.mp (show k ∈ t from t.min'_mem ht)
  let j : Fin m := ⟨m-1-k.val, by omega⟩
  have e (l : Fin m) :
      (observe N f m ∘ row N v m) l j = f ((N ^ (j.val + l.val)) v) := by
    rw [pow_add]
    rfl
  have z := congrFun h j
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem k hks] at z
  · have je : j.val + k.val = m-1 := by dsimp [j]; omega
    simp only [Pi.smul_apply,e,je,hf,smul_eq_mul,mul_one,Pi.zero_apply] at z
    exact hk z
  · intro l hl ne
    by_cases hc : c l = 0
    · simp [hc]
    have kl : k ≤ l := Finset.min'_le t _ (Finset.mem_filter.mpr ⟨hl,hc⟩)
    have big : m ≤ j.val + l.val := by dsimp [j]; omega
    rw [Pi.smul_apply,e,pow_eq_zero_of_le big hn]
    simp

theorem certificate [FiniteDimensional K V] (hn : N ^ m = 0)
    (hf : f ((N ^ (m-1)) v) = 1) :
    let U := span K (Set.range (row N v m))
    let W := LinearMap.ker (observe N f m)
    (∀ x, x ∈ W ↔ ∀ j : ℕ, j < m → f ((N ^ j) x) = 0) ∧
    IsCompl U W ∧ U.map N ≤ U ∧ W.map N ≤ W ∧
    finrank K U = m ∧ finrank K V ≤ m + finrank K W := by
  intro U W
  have mem (x : V) : x ∈ W ↔ ∀ j : ℕ, j < m → f ((N ^ j) x) = 0 := by
    change observe N f m x = 0 ↔ _
    exact ⟨fun e j hj => congrFun e ⟨j,hj⟩, fun h => funext fun j => h j.val j.isLt⟩
  have li := detected N v f m hn hf
  have dimU : finrank K U = m := (finrank_span_eq_card (li.of_comp (observe N f m))).trans
    (Fintype.card_fin m)
  have dis : Disjoint U W := by
    apply Submodule.disjoint_ker_of_finrank_le (observe N f m)
    rw [dimU]
    unfold U
    rw [map_span, ← Set.range_comp, finrank_span_eq_card li, Fintype.card_fin]
  have dimW : finrank K V ≤ m + finrank K W := by
    rw [← (observe N f m).finrank_range_add_finrank_ker]
    exact Nat.add_le_add_right (by simpa using (observe N f m).range.finrank_le) _
  refine ⟨mem, (Submodule.isCompl_iff_disjoint U W (by rw [dimU]; exact dimW)).mpr dis,
    ?_, ?_,dimU,dimW⟩
  · apply (Submodule.map_span_le _ _ _).mpr
    rintro _ ⟨i,rfl⟩
    change (N * N ^ i.val) v ∈ U
    rw [← pow_succ']
    by_cases h : i.val + 1 < m
    · exact subset_span (Set.mem_range_self (f := row N v m) ⟨_,h⟩)
    · rw [pow_eq_zero_of_le (not_lt.mp h) hn]
      exact U.zero_mem
  · rintro _ ⟨x,hx,rfl⟩
    apply (mem _).mpr
    intro j hj
    change f ((N ^ j * N) x) = 0
    rw [← pow_succ]
    by_cases h : j+1 < m
    · exact (mem x).mp hx _ h
    · rw [pow_eq_zero_of_le (not_lt.mp h) hn]
      exact map_zero f

end Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Complement
