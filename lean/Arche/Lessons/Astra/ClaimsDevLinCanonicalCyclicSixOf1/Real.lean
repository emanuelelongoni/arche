import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Real
open Polynomial Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma degree : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
  simp

private lemma irr : Irreducible (X ^ 2 + 1 : ℝ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree]; decide
  · intro x
    simp [IsRoot]
    nlinarith [sq_nonneg x]

/-- Every nonzero invariant space of dimension at most two is a plane,
and the restriction has minimal polynomial X² + 1. -/
private lemma small (T : End ℝ V) (hs : (T ^ 2 + 1) ^ 2 = 0)
    (W : Submodule ℝ V) (hw : ∀ x ∈ W, T x ∈ W)
    (pos : 0 < finrank ℝ W) (le : finrank ℝ W ≤ 2) :
    minpoly ℝ (T.restrict hw) = X ^ 2 + 1 ∧ finrank ℝ W = 2 ∧ W ≤ ker (T ^ 2 + 1) := by
  let : FiniteDimensional ℝ W := Module.finite_of_finrank_pos pos
  let : Nontrivial W := Module.nontrivial_of_finrank_pos pos
  let S : End ℝ W := T.restrict hw
  have eq (w : W) : ((S ^ 2 + 1 : End ℝ W) w : W).val = (T ^ 2 + 1 : End ℝ V) w := by
    simp [S, sq, mul_apply_eq_comp]
  have dvd : minpoly ℝ S ∣ (X ^ 2 + 1) ^ 2 := by
    apply minpoly.dvd
    simp only [map_pow, map_add, aeval_X, map_one]
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    rw [sq, mul_apply_eq_comp, eq, eq, ← mul_apply_eq_comp, ← sq, hs]
    rfl
  have bd := natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly S)
    (LinearMap.charpoly_monic S).ne_zero
  rw [LinearMap.charpoly_natDegree] at bd
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow irr.prime 2).mp dvd
  have mon : Monic (X ^ 2 + 1 : ℝ[X]) := by
    simpa using monic_X_pow_add_C (1 : ℝ) (by decide : (2 : ℕ) ≠ 0)
  have he := eq_of_monic_of_associated (minpoly.monic (LinearMap.isIntegral S)) (mon.pow i) assoc
  have nz : i ≠ 0 := by
    intro z
    apply minpoly.not_isUnit ℝ S
    rw [he, z, pow_zero]
    exact isUnit_one
  rw [he, natDegree_pow, degree] at bd
  have one : i = 1 := by omega
  rw [one, pow_one] at he
  refine ⟨he, by omega, ?_⟩
  have kill := minpoly.aeval ℝ S
  rw [he, map_add, map_pow, aeval_X, map_one] at kill
  intro w h
  rw [mem_ker, ← show ((S ^ 2 + 1 : End ℝ W) (⟨w,h⟩ : W) : W).val = (T ^ 2 + 1 : End ℝ V) w from eq ⟨w,h⟩, kill]
  rfl

/-- m1, in the stronger form that the prescribed minimal polynomial and
dimension already suffice. The kernel admits no invariant complement. -/
theorem uniquePlane (T : End ℝ V) (dim : finrank ℝ V = 4)
    (hp : minpoly ℝ T = (X ^ 2 + 1) ^ 2) :
    finrank ℝ (ker (T ^ 2 + 1)) = 2 ∧
    (∀ x ∈ ker (T ^ 2 + 1), T x ∈ ker (T ^ 2 + 1)) ∧
    (∀ W : Submodule ℝ V, finrank ℝ W = 2 → ∀ hw : ∀ x ∈ W, T x ∈ W,
      minpoly ℝ (T.restrict hw) = X ^ 2 + 1 ∧ W = ker (T ^ 2 + 1)) ∧
    ¬ ∃ W : Submodule ℝ V, IsCompl (ker (T ^ 2 + 1)) W ∧ ∀ x ∈ W, T x ∈ W := by
  let : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let N : End ℝ V := T ^ 2 + 1
  have hs : N ^ 2 = 0 := by
    have e := minpoly.aeval ℝ T
    rw [hp, map_pow, map_add, map_pow, aeval_X, map_one] at e
    exact e
  have hn : N ≠ 0 := by
    intro e
    have dv : minpoly ℝ T ∣ X ^ 2 + 1 := by
      apply minpoly.dvd
      rw [map_add, map_pow, aeval_X, map_one]
      exact e
    have := natDegree_le_of_dvd dv irr.ne_zero
    rw [hp, natDegree_pow, degree] at this
    omega
  have comm (x : V) : N (T x) = T (N x) := by simp [N, sq]
  have inv : ∀ x ∈ range N, T x ∈ range N := by
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, comm x⟩
  have sub : range N ≤ ker N := by
    apply range_le_ker_iff.mpr
    rw [sq] at hs
    exact hs
  have rn := N.finrank_range_add_finrank_ker
  have le := Submodule.finrank_mono sub
  have pos : 0 < finrank ℝ (range N) := by
    have : Nontrivial (range N) := Submodule.nontrivial_iff_ne_bot.mpr (mt range_eq_bot.mp hn)
    exact finrank_pos
  have rank := (small T hs (range N) inv pos (by omega)).2.1
  have nullity : finrank ℝ (ker N) = 2 := by omega
  have uniq (W : Submodule ℝ V) (d : finrank ℝ W = 2) (hw : ∀ x ∈ W, T x ∈ W) :
      minpoly ℝ (T.restrict hw) = X ^ 2 + 1 ∧ W = ker N := by
    obtain ⟨m, _, s⟩ := small T hs W hw (by omega) d.le
    exact ⟨m, Submodule.eq_of_le_of_finrank_le s (nullity.trans d.symm).le⟩
  refine ⟨nullity, ?_, uniq, ?_⟩
  · intro x hx
    change N (T x) = 0
    rw [comm, show N x = 0 from hx, map_zero]
  · rintro ⟨W, hc, hw⟩
    change IsCompl (ker N) W at hc
    have := Submodule.finrank_add_eq_of_isCompl hc
    have eq := (uniq W (by omega) hw).2
    rw [eq] at hc
    have bot := disjoint_self.mp hc.disjoint
    rw [bot, finrank_bot] at nullity
    contradiction

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Real
