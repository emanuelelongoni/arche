import Arche.Lessons.InverseGalois.Discriminant
import Arche.Lessons.Next.N3Equation.PrimeShows
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PowerBasis
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.Jordan
/-!
Tools for the examples of the lesson on the group of an equation: factors modulo a prime, the
discriminant as a product of values of the derivative, and the passage from the numbering of the
roots over `ℚ` to the roots of an integer polynomial.
-/
namespace Arche.Lessons.Next.N3Equation.SharedE
noncomputable section
open Polynomial Module Equiv.Perm
open Arche.Lessons.InverseGalois.Shared Arche.Lessons.InverseGalois.Discriminant

/-! ### Factors modulo a prime -/

/-- An integer polynomial with rational coefficients. -/
abbrev overQ (f : ℤ[X]) : ℚ[X] := f.map (Int.castRingHom ℚ)
/-- An integer polynomial modulo a number. -/
abbrev modulo (f : ℤ[X]) (p : ℕ) : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))

section Factors
variable {F : Type*} [Field F]

/-- A polynomial of degree 2 or 3 without roots is irreducible. -/
lemma irreducible_of_no_root {g : F[X]} (h2 : 2 ≤ g.natDegree) (h3 : g.natDegree ≤ 3)
    (none : ∀ x, g.eval x ≠ 0) : Irreducible g := by
  have g0 : g ≠ 0 := by rintro rfl; simp at h2
  exact (irreducible_iff_roots_eq_zero_of_degree_le_three h2 h3).mpr
    (Multiset.eq_zero_of_forall_notMem fun x hx => none x ((mem_roots g0).mp hx))

/-- A polynomial without multiple roots is a product of different irreducible factors. -/
lemma nodup_of_separable {s : Multiset F[X]} (irr : ∀ g ∈ s, Irreducible g)
    (sep : s.prod.Separable) : s.Nodup := by
  classical
  refine Multiset.nodup_iff_count_le_one.mpr fun g => ?_
  by_contra two
  have le : ({g, g} : Multiset F[X]) ≤ s := by
    rw [show ({g, g} : Multiset F[X]) = Multiset.replicate 2 g from rfl]
    exact Multiset.le_count_iff_replicate_le.mp (by omega)
  have mem : g ∈ s := Multiset.mem_of_le le (by simp)
  have dvd := Multiset.prod_dvd_prod_of_le le
  exact (irr g mem).not_isUnit (sep.squarefree g (by simpa using dvd))
end Factors

/-- A monic integer polynomial that is irreducible modulo a prime is irreducible over `ℚ`. -/
lemma irreducibleQ {f : ℤ[X]} (mon : f.Monic) (p : ℕ) [Fact p.Prime]
    (irr : Irreducible (modulo f p)) : Irreducible (overQ f) :=
  (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (mon.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) f irr)

/-! ### The discriminant -/

section Discriminant
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The value of the derivative at a root is the product of the differences with the others. -/
lemma derivative_value {n : ℕ} {f : K[X]} {α : Fin n → L}
    (fac : f.map (algebraMap K L) = ∏ i, (X - C (α i))) (i : Fin n) :
    aeval (α i) (derivative f) = ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  rw [← eval_map_algebraMap, ← derivative_map, fac, derivative_prod_finset, eval_finsetSum,
    Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro j _ hj
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ i⟩)
      (by simp), zero_mul]
  · simp

/-- For four roots, the square of the product of the differences is `∏ f'(αᵢ)`: each of the six
pairs occurs twice, once with each sign. -/
lemma delta_four {f : K[X]} {α : Fin 4 → L}
    (fac : f.map (algebraMap K L) = ∏ i, (X - C (α i))) :
    delta α ^ 2 = ∏ i, aeval (α i) (derivative f) := by
  simp only [derivative_value fac, delta, Fin.prod_univ_four,
      show Finset.Ioi (0:Fin 4) = {1,2,3} by decide,
      show Finset.Ioi (1:Fin 4) = {2,3} by decide,
      show Finset.Ioi (2:Fin 4) = {3} by decide,
      show Finset.Ioi (3:Fin 4) = ∅ by decide,
    show Finset.univ.erase (0 : Fin 4) = {1,2,3} by decide,
    show Finset.univ.erase (1 : Fin 4) = {0,2,3} by decide,
    show Finset.univ.erase (2 : Fin 4) = {0,1,3} by decide,
    show Finset.univ.erase (3 : Fin 4) = {0,1,2} by decide]
  simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  rw [← neg_sub (α 0) (α 1), ← neg_sub (α 0) (α 2), ← neg_sub (α 0) (α 3),
    ← neg_sub (α 1) (α 2), ← neg_sub (α 1) (α 3), ← neg_sub (α 2) (α 3)]
  generalize α 0 - α 1 = d01, α 0 - α 2 = d02, α 0 - α 3 = d03,
    α 1 - α 2 = d12, α 1 - α 3 = d13, α 2 - α 3 = d23
  ring

/-- The same for five roots, with ten pairs. -/
lemma delta_five {f : K[X]} {α : Fin 5 → L}
    (fac : f.map (algebraMap K L) = ∏ i, (X - C (α i))) :
    delta α ^ 2 = ∏ i, aeval (α i) (derivative f) := by
  simp only [derivative_value fac, delta, Fin.prod_univ_five,
      show Finset.Ioi (0:Fin 5) = {1,2,3,4} by decide,
      show Finset.Ioi (1:Fin 5) = {2,3,4} by decide,
      show Finset.Ioi (2:Fin 5) = {3,4} by decide,
      show Finset.Ioi (3:Fin 5) = {4} by decide,
      show Finset.Ioi (4:Fin 5) = ∅ by decide,
    show Finset.univ.erase (0 : Fin 5) = {1,2,3,4} by decide,
    show Finset.univ.erase (1 : Fin 5) = {0,2,3,4} by decide,
    show Finset.univ.erase (2 : Fin 5) = {0,1,3,4} by decide,
    show Finset.univ.erase (3 : Fin 5) = {0,1,2,4} by decide,
    show Finset.univ.erase (4 : Fin 5) = {0,1,2,3} by decide]
  simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  rw [← neg_sub (α 0) (α 1), ← neg_sub (α 0) (α 2), ← neg_sub (α 0) (α 3), ← neg_sub (α 0) (α 4),
    ← neg_sub (α 1) (α 2), ← neg_sub (α 1) (α 3), ← neg_sub (α 1) (α 4), ← neg_sub (α 2) (α 3),
    ← neg_sub (α 2) (α 4), ← neg_sub (α 3) (α 4)]
  generalize α 0 - α 1 = d01, α 0 - α 2 = d02, α 0 - α 3 = d03, α 0 - α 4 = d04,
    α 1 - α 2 = d12, α 1 - α 3 = d13, α 1 - α 4 = d14, α 2 - α 3 = d23,
    α 2 - α 4 = d24, α 3 - α 4 = d34
  ring

end Discriminant

/-! ### The numbering of the roots -/

section Numbering
variable {L : Type*} [Field L] [Algebra ℚ L] {n : ℕ} {f : ℤ[X]} {α : Fin n → L}

/-- The roots over `ℚ` in a splitting field are a list as in fld.equation.places-modulo-p. -/
lemma isRootList (mon : f.Monic) (h : Roots (overQ f) α) (sep : (overQ f).Separable)
    [sp : IsSplittingField ℚ L (overQ f)] : Places.IsRootList f α where
  injective := h.inj
  prod := by
    rw [← factorisation h (mon.map _) sep, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  gen := by
    have := IsSplittingField.finiteDimensional L (overQ f)
    rw [h.range, ← IntermediateField.toSubalgebra_inj,
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x]
    exact IsSplittingField.adjoin_rootSet L (overQ f)

/-- fld.equation.prime-shows-element for a numbering of the roots over `ℚ`: if `f` modulo `p` is the
product of the different monic irreducible polynomials in `s`, their degrees are the lengths of the
cycles of an element of the group. -/
lemma element (mon : f.Monic) (h : Roots (overQ f) α) (sep : (overQ f).Separable)
    [IsSplittingField ℚ L (overQ f)] (p : ℕ) [Fact p.Prime] (s : Multiset (ZMod p)[X])
    (hs : ∀ q ∈ s, q.Monic ∧ Irreducible q) (nd : s.Nodup) (hf : s.prod = modulo f p) :
    ∃ π ∈ group h, π.partition.parts = s.map natDegree ∧
      π.cycleType = (s.map natDegree).filter (2 ≤ ·) := by
  obtain ⟨σ, π, h1, h2⟩ := PrimeShows.exists_auto_of_factors (isRootList mon h sep) p s hs nd hf
  exact ⟨π, mem_group.mpr ⟨σ, h1⟩, h2⟩

/-- An irreducible polynomial has a transitive group. -/
lemma pretransitive (h : Roots (overQ f) α) (mon : f.Monic) (irr : Irreducible (overQ f))
    [NeZero n] [IsSplittingField ℚ L (overQ f)] : MulAction.IsPretransitive (group h) (Fin n) := by
  refine ⟨fun i j => ?_⟩
  obtain ⟨σ, hs⟩ := (irreducible_iff h (mon.map _) irr.separable).mp irr i j
  exact ⟨⟨_, σ, rfl⟩, h.inj ((acts h σ i).trans hs)⟩

/-- The order of a transitive group is divisible by the number of points. -/
lemma dvd_card {G : Subgroup (Equiv.Perm (Fin n))} [NeZero n]
    [MulAction.IsPretransitive G (Fin n)] : n ∣ Nat.card G := by
  have := (MulAction.stabilizer G (0 : Fin n)).index_mul_card
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact ⟨_, this.symm⟩
end Numbering

end
end Arche.Lessons.Next.N3Equation.SharedE
