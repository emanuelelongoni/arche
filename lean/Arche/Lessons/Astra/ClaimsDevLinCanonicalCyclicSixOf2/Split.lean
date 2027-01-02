import Arche.Lessons.Next.LinCanonical.Split
import Mathlib.Tactic.FinCases

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf2.Split
open Arche.Lessons.Next.LinCanonical.Split
open Arche.Lessons.First.L2Annihilate.Equation Arche.Lessons.First.L2Annihilate.Vector
open Polynomial Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def SplitsOff (T : End K V) (x : V) :=
  ∃ W : Submodule K V, IsCompl (cyc T x) W ∧ ∀ y ∈ W, T y ∈ W

private lemma chain {T : End K V} (sq : T ^ 2 = 0) {v : V} (hv : T v ≠ 0) :
    VectorMinimal T v (X ^ 2) := by
  have kills : aeval T ((X : K[X]) ^ 2) v = 0 := by simp [sq]
  obtain ⟨m, hm, _⟩ := exists_unique_of (monic_X_pow 2).ne_zero kills
  obtain ⟨j, hj, ha⟩ := (dvd_prime_pow irreducible_X.prime 2).mp ((kills_iff hm _).mp kills)
  have e := eq_of_monic_of_associated hm.1 (monic_X_pow j) ha
  have h : ¬ j ≤ 1 := by
    intro h
    apply hv
    rw [← aeval_X (R := K) T]
    apply (kills_iff hm _).mpr
    rw [e]
    exact pow_dvd_pow _ h |>.trans (by rw [pow_one])
  rw [show j = 2 by omega] at e
  exact e ▸ hm

private lemma killed {T : End K V} {v : V} (hv : T v = 0) :
    cyc T v = K ∙ v := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | zero => simp
    | succ i => simp [pow_succ, mul_apply_eq_comp, hv]
  · apply span_le.mpr
    rw [Set.singleton_subset_iff]
    exact subset_span ⟨0, by simp⟩

theorem split_off (e : Basis (Fin 3) K V) (T : End K V)
    (a : T (e 0) = e 1) (b : T (e 1) = 0) (c : T (e 2) = 0) :
    IsMinimal T (X ^ 2) ∧ VectorMinimal T (e 0) (X ^ 2) ∧
    VectorMinimal T (e 0 + e 2) (X ^ 2) ∧
    LinearMap.ker T = span K {e 1, e 2} ∧
    (IsCompl (cyc T (e 2)) (span K {e 0, e 1}) ∧
      ∀ y ∈ span K {e 0, e 1}, T y ∈ span K {e 0, e 1}) ∧
    (∀ W : Submodule K V, IsCompl (cyc T (e 1)) W →
      finrank K W = 2 ∧ e 1 ∉ W ∧ ∃ w ∈ W, e.repr w 0 ≠ 0 ∧ T w = e 1) ∧
    SplitsOff T (e 0) ∧ ¬ SplitsOff T (e 1) ∧ SplitsOff T (e 2) ∧ SplitsOff T (e 0 + e 2) := by
  let : FiniteDimensional K V := Module.Finite.of_basis e
  have nz := e.ne_zero 1
  have sq : T ^ 2 = 0 := by
    apply e.ext
    intro i
    fin_cases i <;> simp [pow_two, mul_apply_eq_comp, a, b, c]
  have va := chain sq (v := e 0) (by rwa [a])
  have vac := chain sq (v := e 0 + e 2) (by rwa [map_add, a, c, add_zero])
  have hm : IsMinimal T (X ^ 2) := by
    refine ⟨monic_X_pow _, fun p => ⟨fun h => (kills_iff va p).mp (by rw [h]; rfl), ?_⟩⟩
    rintro ⟨q, rfl⟩
    simp [sq]
  have coord (x : V) : x = e.repr x 0 • e 0 + e.repr x 1 • e 1 + e.repr x 2 • e 2 := by
    have h := (e.sum_repr x).symm
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
    rw [add_assoc]
    exact h
  have shift (x : V) : T x = e.repr x 0 • e 1 := by
    conv_lhs => rw [coord x]
    simp [a,b,c]
  have ker : LinearMap.ker T = span K {e 1, e 2} := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, shift, smul_eq_zero] at hx
      rw [coord x, hx.resolve_right nz, zero_smul, zero_add]
      exact add_mem (smul_mem _ _ (subset_span (by simp))) (smul_mem _ _ (subset_span (by simp)))
    · apply span_le.mpr
      simp [Set.insert_subset_iff, b, c]
  have hc : IsCompl (cyc T (e 2)) (span K {e 0, e 1}) := by
    have parts : IsCompl ({2} : Set (Fin 3)) {0, 1} := by
      have eq : ({2} : Set (Fin 3))ᶜ = {0, 1} := by
        ext i
        fin_cases i <;> decide
      rw [← eq]
      exact isCompl_compl
    rw [killed c]
    simpa using e.linearIndependent.isCompl_span_image e.span_eq parts
  have stable (x) (_ : x ∈ span K {e 0, e 1}) : T x ∈ span K {e 0, e 1} := by
    rw [shift]
    exact smul_mem _ _ (subset_span (by simp))
  -- Resolve a along the line Kb and W. The W component maps to b itself.
  have obstruction (W : Submodule K V) (comp : IsCompl (cyc T (e 1)) W) :
      finrank K W = 2 ∧ e 1 ∉ W ∧ ∃ w ∈ W, e.repr w 0 ≠ 0 ∧ T w = e 1 := by
    rw [killed b] at comp
    have d := Submodule.finrank_add_eq_of_isCompl comp
    rw [finrank_span_singleton nz, finrank_eq_card_basis e, Fintype.card_fin] at d
    have mem : e 0 ∈ (K ∙ e 1) ⊔ W := by rw [comp.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, eq⟩ := mem_sup.mp mem
    obtain ⟨k, rfl⟩ := mem_span_singleton.mp hu
    have tw : T w = e 1 := by simpa [b,a] using congrArg T eq
    refine ⟨by omega, fun h => nz (disjoint_def.mp comp.disjoint _
      (mem_span_singleton_self _) h), w, hw, ?_, tw⟩
    intro h
    rw [shift, h, zero_smul] at tw
    exact nz tw.symm
  refine ⟨hm, va, vac, ker, ⟨hc, stable⟩, obstruction, complement hm va, ?_,
    ⟨_,hc,stable⟩, complement hm vac⟩
  rintro ⟨W, comp, inv⟩
  obtain ⟨_, out, w, hw, _, tw⟩ := obstruction W comp
  exact out (tw ▸ inv w hw)

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf2.Split
