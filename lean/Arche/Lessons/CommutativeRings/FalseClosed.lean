import Mathlib

namespace Arche.Lessons.CommutativeRings.FalseClosed

open Polynomial
variable (K : Type*) [Field K]

def cusp : Subalgebra K K[X] where
  carrier := {p | p.coeff 1 = 0}
  add_mem' := by intro p q hp hq; simpa [coeff_add, show p.coeff 1 = 0 from hp] using hq
  mul_mem' := by
    intro p q hp hq
    change (p*q).coeff 1 = 0
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, show p.coeff 1 = 0 from hp,
      show q.coeff 1 = 0 from hq]
  algebraMap_mem' := by intro a; change (C a).coeff 1 = 0; simp

noncomputable def square : cusp K := ⟨X^2, by change (X^2 : K[X]).coeff 1 = 0; simp [coeff_X_pow]⟩
noncomputable def cube : cusp K := ⟨X^3, by change (X^3 : K[X]).coeff 1 = 0; simp [coeff_X_pow]⟩

/-- ring.comm.false-closed.witness. The missing parameter in the fraction field. -/
theorem certificate :
    ∃ t : FractionRing (cusp K), IsIntegral (cusp K) t ∧
      ¬ ∃ a : cusp K, algebraMap (cusp K) (FractionRing (cusp K)) a = t := by
  let f := algebraMap (cusp K) (FractionRing (cusp K))
  have inj := IsFractionRing.injective (cusp K) (FractionRing (cusp K))
  have nz : f (square K) ≠ 0 := by
    rw [← map_zero f, Ne, inj.eq_iff]
    intro h
    have e : (X : K[X])^2 = 0 := congrArg Subtype.val h
    exact (pow_ne_zero _ X_ne_zero) e
  have relation : cube K ^ 2 = square K ^ 3 := by
    apply Subtype.ext
    change ((X : K[X])^3)^2 = (X^2)^3
    ring
  refine ⟨f (cube K) / f (square K), ?_, ?_⟩
  · refine ⟨X^2 - C (square K), monic_X_pow_sub_C _ (by decide), ?_⟩
    rw [← aeval_def, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, div_pow,
      div_eq_iff (pow_ne_zero _ nz), ← map_pow, relation, map_pow]
    change f (square K)^3 = f (square K) * f (square K)^2
    ring
  · rintro ⟨a, ha⟩
    have e : a * square K = cube K := inj (by rw [map_mul]; exact (eq_div_iff nz).mp ha)
    have h : (a : K[X]) * X^2 = X^3 := congrArg Subtype.val e
    have eq : (a : K[X]) = X := mul_right_cancel₀ (pow_ne_zero 2 X_ne_zero)
      (h.trans (by ring))
    have absent : (a : K[X]).coeff 1 = 0 := a.property
    simp [eq] at absent


private theorem smallDegree (p : cusp K) (hp : (p : K[X]) ≠ 0)
    (hu : ¬ IsUnit p) : 2 ≤ (p : K[X]).natDegree := by
  by_contra! h
  have h0 : (p : K[X]).natDegree = 0 := by
    have ne : (p : K[X]).natDegree ≠ 1 := by
      intro e
      have z := leadingCoeff_ne_zero.mpr hp
      rw [leadingCoeff, e] at z
      exact z p.property
    omega
  have e := eq_C_of_natDegree_eq_zero h0
  let c := (p : K[X]).coeff 0
  have hc : c ≠ 0 := by
    intro z
    apply hp
    rw [e]
    exact (congrArg C z).trans (map_zero _)
  have ep : p = algebraMap K (cusp K) c := Subtype.ext e
  exact hu (ep.symm ▸ (isUnit_iff_ne_zero.mpr hc).map (algebraMap K (cusp K)))

private theorem smallIrred (p : cusp K) (lo : 0 < (p : K[X]).natDegree)
    (hi : (p : K[X]).natDegree < 4) : Irreducible p := by
  have nz : (p : K[X]) ≠ 0 := by intro e; simp [e] at lo
  constructor
  · intro hu
    exact (not_isUnit_of_natDegree_pos _ lo) (hu.map (cusp K).val)
  intro a b e
  have eq : (p : K[X]) = (a : K[X]) * (b : K[X]) := congrArg Subtype.val e
  rw [eq] at nz hi
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp nz
  rw [natDegree_mul ha hb] at hi
  by_contra! h
  have := smallDegree K a ha h.1
  have := smallDegree K b hb h.2
  omega

/-- ring.comm.false-closed.witness. The two factorizations have lengths three and two. -/
theorem factorizations : Irreducible (square K) ∧ Irreducible (cube K) ∧
    square K ^ 3 = cube K ^ 2 := by
  refine ⟨smallIrred K _ ?_ ?_, smallIrred K _ ?_ ?_, ?_⟩
  · change 0 < (X^2 : K[X]).natDegree
    simp
  · change (X^2 : K[X]).natDegree < 4
    simp
  · change 0 < (X^3 : K[X]).natDegree
    simp
  · change (X^3 : K[X]).natDegree < 4
    simp
  · apply Subtype.ext
    change ((X : K[X])^2)^3 = (X^3)^2
    ring

end Arche.Lessons.CommutativeRings.FalseClosed
