import Arche.Lessons.Next.N3Equation.AllPermutations
import Arche.Lessons.Permutations.PrimitiveWithATransposition
/-!
fld.equation.eg-between-two-bounds: the group of `x⁵ + 20x + 16` over `ℚ` is `A₅`. The discriminant
bounds it from above, the primes 3 and 7 from below.
-/
namespace Arche.Lessons.Next.N3Equation.TwoBounds
noncomputable section
open Polynomial Module Equiv Equiv.Perm SharedE
open Arche.Lessons.InverseGalois.Shared Arche.Lessons.InverseGalois.Discriminant

/-- The polynomial over the integers. -/
def f : ℤ[X] := X^5 + 20 * X + 16

lemma f_monic : f.Monic := by unfold f; monicity!
lemma f_overQ : overQ f = X^5 + 20 * X + 16 := by simp [overQ, f]
lemma f_modulo (p : ℕ) : modulo f p = X^5 + 20 * X + 16 := by simp [modulo, f]

/-! ### Modulo 3 -/

lemma reduce3 : (X^5 + 20 * X + 16 : (ZMod 3)[X]) = X^5 - X + 1 := by
  have three : (3 : (ZMod 3)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 3)[X] 3
  linear_combination (7 * X + 5) * three

/-- The polynomial is `-g(-x)` for the polynomial `g` of the first example. -/
lemma reflect3 : (X^5 - X + 1 : (ZMod 3)[X]) = -(X^5 - X - 1 : (ZMod 3)[X]).comp (-X) := by
  simp; ring

lemma irreducible3 : Irreducible (X^5 + 20 * X + 16 : (ZMod 3)[X]) := by
  rw [reduce3, reflect3]
  have := (MulEquiv.irreducible_iff (algEquivAevalNegX (R := ZMod 3))).mpr
    AllPermutations.irreducible3
  rw [← neg_one_mul]
  refine (irreducible_isUnit_mul isUnit_one.neg).mpr ?_
  rwa [comp_eq_aeval]

lemma irreducible_f : Irreducible (overQ f) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact irreducibleQ f_monic 3 (by rw [f_modulo]; exact irreducible3)

/-! ### Modulo 7 -/

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma factors7 : (X^5 + 20 * X + 16 : (ZMod 7)[X]) =
    (X + 2) * (X + 3) * (X^3 + 2 * X^2 + 5 * X + 5) := by
  have seven : (7 : (ZMod 7)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 7)[X] 7
  linear_combination -(X^4 + 3 * X^3 + 6 * X^2 + 5 * X + 2) * seven

lemma cubic_degree : (X^3 + 2 * X^2 + 5 * X + 5 : (ZMod 7)[X]).natDegree = 3 := by compute_degree!

lemma cubic_irreducible : Irreducible (X^3 + 2 * X^2 + 5 * X + 5 : (ZMod 7)[X]) :=
  irreducible_of_no_root (by rw [cubic_degree]; norm_num) cubic_degree.le fun x => by
    simpa using (by decide : ∀ x : ZMod 7, x^3 + 2 * x^2 + 5 * x + 5 ≠ 0) x

section Group
variable {L : Type*} [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (overQ f)] {α : Fin 5 → L}

/-! ### From above -/

omit [IsSplittingField ℚ L (overQ f)] in
/-- `α f'(α) = -80 (α + 1)` for a root `α`. -/
lemma root_derivative (h : Roots (overQ f) α) (i : Fin 5) :
    α i * aeval (α i) (derivative (overQ f)) = -80 * (α i + 1) := by
  have root : α i ^ 5 + 20 * α i + 16 = 0 := by
    simpa [f_overQ, map_ofNat] using (mem_rootSet.mp (h.mem i)).2
  have d : aeval (α i) (derivative (overQ f)) = 5 * α i ^ 4 + 20 := by
    rw [f_overQ]; simp [map_ofNat]; norm_num
  rw [d]
  linear_combination 5 * root

/-- The discriminant is `1024000000 = 32000²`. -/
lemma discriminant (h : Roots (overQ f) α) :
    ∏ i, α i = -16 ∧ ∏ i, (α i + 1) = 5 ∧
    delta α ^ 2 = ∏ i, aeval (α i) (derivative (overQ f)) ∧
    -16 * delta α ^ 2 = (-80)^5 * 5 ∧ delta α ^ 2 = 1024000000 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have fac := factorisation h (f_monic.map _) irreducible_f.separable
  have val : ∀ x : L, x^5 + 20 * x + 16 = ∏ i, (x - α i) := fun x => by
    have := congrArg (eval x) fac
    rw [f_overQ] at this
    simpa [eval_prod] using this
  have p0 : ∏ i, α i = -16 := by
    have := val 0
    simp only [Fin.prod_univ_five] at this ⊢
    linear_combination this
  have p1 : ∏ i, (α i + 1) = 5 := by
    have := val (-1)
    simp only [Fin.prod_univ_five] at this ⊢
    linear_combination this
  have dd := delta_five fac
  have key : -16 * delta α ^ 2 = (-80)^5 * 5 := by
    rw [dd, ← p0, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => root_derivative h i,
      Finset.prod_mul_distrib, p1]
    simp
  exact ⟨p0, p1, dd, key, by linear_combination -key / 16⟩

lemma upper (h : Roots (overQ f) α) : group h ≤ alternatingGroup (Fin 5) := by
  refine (square_iff irreducible_f.separable h two_ne_zero (D := 1024000000) ?_).mp
    ⟨32000, by norm_num⟩
  rw [(discriminant h).2.2.2.2, map_ofNat]

/-! ### From below -/

lemma three_cycle (h : Roots (overQ f) α) : ∃ π ∈ group h, π.IsThreeCycle := by
  have e2 : (X + 2 : (ZMod 7)[X]) = X + C 2 := rfl
  have e3 : (X + 3 : (ZMod 7)[X]) = X + C 3 := rfl
  obtain ⟨π, hp, -, ct⟩ := element f_monic h irreducible_f.separable 7
    {X + C 2, X + C 3, X^3 + 2 * X^2 + 5 * X + 5}
    (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        forall_eq_or_imp, forall_eq]
      exact ⟨⟨monic_X_add_C _, irreducible_of_degree_eq_one (degree_X_add_C _)⟩,
        ⟨monic_X_add_C _, irreducible_of_degree_eq_one (degree_X_add_C _)⟩,
        by monicity!, cubic_irreducible⟩)
    (by
      simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
        Multiset.mem_singleton, Multiset.nodup_singleton, and_true, not_or]
      refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun e => ?_⟩
      · exact absurd (C_injective (add_left_cancel e)) (by decide : (2 : ZMod 7) ≠ 3)
      all_goals
        have := congrArg natDegree e
        rw [cubic_degree, natDegree_X_add_C] at this; omega)
    (by rw [f_modulo, factors7, ← e2, ← e3]; simp [mul_assoc])
  refine ⟨π, hp, ?_⟩
  change π.cycleType = {3}
  rw [ct, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_singleton, natDegree_X_add_C, natDegree_X_add_C, cubic_degree]
  decide

/-- A transitive group on 5 points is primitive. -/
lemma primitive (h : Roots (overQ f) α) : MulAction.IsPreprimitive (group h) (Fin 5) := by
  have := pretransitive h f_monic irreducible_f
  exact MulAction.IsPreprimitive.of_prime_card (by simp; norm_num)

lemma group_eq (h : Roots (overQ f) α) : group h = alternatingGroup (Fin 5) :=
  le_antisymm (upper h) ((Arche.Lessons.Permutations.PrimitiveWithATransposition.primitiveCycles
    (group h) (primitive h)).2 (three_cycle h)).1
end Group

/-- **fld.equation.eg-between-two-bounds**. `delta α` is the product of the `α i - α j` with
`i < j`. -/
theorem main :
    -- Modulo 3
    (X^5 + 20 * X + 16 : (ZMod 3)[X]) = X^5 - X + 1 ∧
    (X^5 - X + 1 : (ZMod 3)[X]) = -(X^5 - X - 1 : (ZMod 3)[X]).comp (-X) ∧
    Irreducible (X^5 + 20 * X + 16 : (ZMod 3)[X]) ∧ Irreducible (X^5 + 20 * X + 16 : ℚ[X]) ∧
    -- Modulo 7
    (X^5 + 20 * X + 16 : (ZMod 7)[X]) = (X + 2) * (X + 3) * (X^3 + 2 * X^2 + 5 * X + 5) ∧
    Irreducible (X^3 + 2 * X^2 + 5 * X + 5 : (ZMod 7)[X]) ∧
    -- For every splitting field and every numbering of the roots
    ∀ (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X^5 + 20 * X + 16 : ℚ[X])],
      (∃ α : Fin 5 → L, Roots (X^5 + 20 * X + 16 : ℚ[X]) α) ∧
      Nonempty ((L ≃ₐ[ℚ] L) ≃* alternatingGroup (Fin 5)) ∧ Nat.card (L ≃ₐ[ℚ] L) = 60 ∧
      ∀ (α : Fin 5 → L) (h : Roots (X^5 + 20 * X + 16 : ℚ[X]) α),
        -- From above
        (∏ i, α i = -16 ∧ ∏ i, (α i + 1) = 5 ∧
          delta α ^ 2 = ∏ i, aeval (α i) (derivative (X^5 + 20 * X + 16 : ℚ[X])) ∧
          -16 * delta α ^ 2 = (-80)^5 * 5 ∧ delta α ^ 2 = 1024000000) ∧
        group h ≤ alternatingGroup (Fin 5) ∧
        -- From below
        (∃ π ∈ group h, π.IsThreeCycle) ∧ MulAction.IsPreprimitive (group h) (Fin 5) ∧
        -- Together
        group h = alternatingGroup (Fin 5) := by
  refine ⟨reduce3, reflect3, irreducible3, f_overQ ▸ irreducible_f, factors7, cubic_irreducible, ?_⟩
  rw [← f_overQ]
  intro L _ _ _
  obtain ⟨α, h⟩ := numbering (L := L) (overQ f) irreducible_f.separable (n := 5)
    (by rw [f_overQ]; compute_degree!)
  let e : (L ≃ₐ[ℚ] L) ≃* alternatingGroup (Fin 5) :=
    (groupEquiv h).trans (MulEquiv.subgroupCongr (group_eq h))
  refine ⟨⟨α, h⟩, ⟨e⟩, ?_, fun α h =>
    ⟨discriminant h, upper h, three_cycle h, primitive h, group_eq h⟩⟩
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]
  simp [Nat.factorial]

end
end Arche.Lessons.Next.N3Equation.TwoBounds
