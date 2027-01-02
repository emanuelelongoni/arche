import Arche.Lessons.Next.N3Equation.AllPermutations
import Arche.Lessons.Next.N3Radicals.UnsolvableNeighbour

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Quintic
open Polynomial Module Equiv Equiv.Perm
open Arche.Lessons.Next.N3Equation.SharedE
open Arche.Lessons.InverseGalois.Shared
open Arche.Lessons.Next.N3Equation.AllPermutations
  (quad_degree cubic_degree quad_irreducible cubic_irreducible cube_isSwap)
open Arche.Lessons.Galois.Radicals Arche.Lessons.Next.N3Radicals

-- Adapt the reduction method of N3Equation.AllPermutations, with 7 in place of 3.
def f : ℤ[X] := X^5 + 3*X + 1

lemma f_monic : f.Monic := by unfold f; monicity!
lemma f_overQ : overQ f = X^5 + 3*X + 1 := by simp [overQ, f]
lemma f_modulo (p : ℕ) : modulo f p = X^5 + 3*X + 1 := by simp [modulo, f]
lemma degree7 : (X^5 + 3*X + 1 : (ZMod 7)[X]).natDegree = 5 := by compute_degree!
lemma no_root7 : ∀ x : ZMod 7, x^5 + 3*x + 1 ≠ 0 := by decide

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

lemma no_root49 {E : Type*} [Field E] [Finite E] [CharP E 7] (card : Nat.card E = 49) (a : E) :
    a^5 + 3*a + 1 ≠ 0 := by
  let : Fintype E := Fintype.ofFinite E
  intro h
  have seven : (7 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 7
  have eq : a^7 = -3*a^3-a^2 := by linear_combination a^2*h
  have e := congrArg (frobenius E 7) eq
  rw [map_pow, map_sub, map_mul, map_neg, map_ofNat, map_pow, map_pow, frobenius_def,
    ← pow_mul, show (7:ℕ)*7 = Fintype.card E by rw [← Nat.card_eq_fintype_card,card],
    FiniteField.pow_card, eq] at e
  apply one_ne_zero (α := E)
  linear_combination
    (-2*a^8+2*a^7-a^5+2*a^4+2*a^3-a+1)*h -
    (-3*a^4-a^3+2*a^2-3*a+2)*e -
    (-35*a^13-46*a^12-13*a^10-a^9+12*a^8+9*a^7+a^4)*seven

lemma irreducible7 : Irreducible (X^5 + 3*X + 1 : (ZMod 7)[X]) := by
  have mon : (X^5 + 3*X + 1 : (ZMod 7)[X]).Monic := by monicity!
  have root : ∀ x : ZMod 7, eval x (X^5 + 3*X + 1 : (ZMod 7)[X]) ≠ 0 := fun x => by
    simpa using no_root7 x
  rw [mon.irreducible_iff_lt_natDegree_lt (fun h => by
    have := degree7; rw [h, natDegree_one] at this; omega), degree7]
  intro q mq dq dvd
  have dq' : q.natDegree = 1 ∨ q.natDegree = 2 := by
    rw [Finset.mem_Ioc] at dq; omega
  -- `q` has no root, because `f` has none.
  have nr : ∀ x, q.eval x ≠ 0 := fun x h => root x (eval_eq_zero_of_dvd_of_eval_eq_zero dvd h)
  rcases dq' with d | d
  · refine nr (-q.coeff 0) ?_
    rw [mq.eq_X_add_C d]; simp
  · -- A factor of degree 2 has a root in a field with 49 elements.
    have irr : Irreducible q := irreducible_of_no_root d.ge (by omega) nr
    have : Fact (Irreducible q) := ⟨irr⟩
    let pb := AdjoinRoot.powerBasis irr.ne_zero
    have fin : Module.Finite (ZMod 7) (AdjoinRoot q) := pb.finite
    have fd : finrank (ZMod 7) (AdjoinRoot q) = 2 := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, d]
    have : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 7)
    have : CharP (AdjoinRoot q) 7 := charP_of_injective_algebraMap
      (algebraMap (ZMod 7) (AdjoinRoot q)).injective 7
    have card : Nat.card (AdjoinRoot q) = 49 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 7), fd, Nat.card_zmod]; norm_num
    refine no_root49 card (AdjoinRoot.root q) ?_
    have := (AdjoinRoot.mk_eq_zero (f := q)).mpr dvd
    rw [map_add, map_add, map_mul, map_ofNat] at this
    simpa using this


lemma factors2 : (X^5 + 3*X + 1 : (ZMod 2)[X]) = (X^2 + X + 1) * (X^3 + X^2 + 1) := by
  have two : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
  rw [← Arche.Lessons.Next.N3Equation.AllPermutations.factors2]
  linear_combination (2*X+1)*two

lemma irreducible_f : Irreducible (overQ f) := by
  exact irreducibleQ f_monic 7 (by rw [f_modulo]; exact irreducible7)

section Group
variable {L : Type*} [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (overQ f)] {α : Fin 5 → L}
lemma two_and_three (h : Roots (overQ f) α) : ∃ π ∈ group h, π.cycleType = {2,3} := by
  obtain ⟨π, hp, -, ct⟩ := element f_monic h irreducible_f.separable 2
    {X^2 + X + 1, X^3 + X^2 + 1}
    (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        forall_eq_or_imp, forall_eq]
      exact ⟨⟨by monicity!, quad_irreducible⟩, by monicity!, cubic_irreducible⟩)
    (by
      simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton,
        Multiset.nodup_singleton, and_true]
      intro e
      have := congrArg natDegree e
      rw [quad_degree, cubic_degree] at this; omega)
    (by rw [f_modulo, factors2]; simp)
  refine ⟨π, hp, ?_⟩
  rw [ct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, quad_degree,
    cubic_degree]
  decide

lemma group_top (h : Roots (overQ f) α) : group h = ⊤ := by
  classical
  obtain ⟨π, hp, ct⟩ := two_and_three h
  have := pretransitive h f_monic irreducible_f
  refine subgroup_eq_top_of_swap_mem (by simp; norm_num) ?_ (pow_mem hp 3) (cube_isSwap ct)
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact dvd_card
end Group


theorem certificate : Irreducible (overQ f) ∧
    Nonempty ((overQ f).Gal ≃* Perm (Fin 5)) ∧
    (∀ (α : Fin 5 → (overQ f).SplittingField) (h : Roots (overQ f) α), group h = ⊤) ∧
    ∀ (M : IntermediateField ℚ ℂ), Tower M → ∀ x ∈ M, x^5 + 3*x + 1 ≠ 0 := by
  classical
  obtain ⟨α, h⟩ := numbering (L := (overQ f).SplittingField) (overQ f)
    irreducible_f.separable (n := 5) (by rw [f_overQ]; compute_degree!)
  let e : (overQ f).Gal ≃* Perm (Fin 5) :=
    (groupEquiv h).trans ((MulEquiv.subgroupCongr (group_top h)).trans Subgroup.topEquiv)
  have ns : ¬ Group.IsSolvable (overQ f).Gal := by
    intro h
    exact Equiv.Perm.not_isSolvable_fin_5
      (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)
  refine ⟨irreducible_f, ⟨e⟩, fun _ h => group_top h, fun M hm x hx he => ?_⟩
  exact (OneRootIsEnough.main _ irreducible_f).2 (overQ f).SplittingField ns ℂ M hm x hx
    (by rw [f_overQ, map_add, map_add, map_mul, map_ofNat]; simpa using he)

end Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash1.Quintic
