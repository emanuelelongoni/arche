import Arche.Lessons.Next.N3Equation.SharedE
/-!
fld.equation.eg-all-permutations: the group of `x⁵ - x - 1` over `ℚ` is `S₅`, shown by the primes
3 and 2.
-/
namespace Arche.Lessons.Next.N3Equation.AllPermutations
noncomputable section
open Polynomial Module Equiv Equiv.Perm SharedE
open Arche.Lessons.InverseGalois.Shared

/-- The polynomial over the integers. -/
def f : ℤ[X] := X^5 - X - 1

lemma f_monic : f.Monic := by unfold f; monicity!
lemma f_overQ : overQ f = X^5 - X - 1 := by simp [overQ, f]
lemma f_modulo (p : ℕ) : modulo f p = X^5 - X - 1 := by simp [modulo, f]

/-! ### Modulo 3 -/

lemma degree3 : (X^5 - X - 1 : (ZMod 3)[X]).natDegree = 5 := by compute_degree!

/-- There is no root modulo 3. -/
lemma no_root3 : ∀ x : ZMod 3, x^5 - x - 1 ≠ 0 := by decide

/-- There is no root in a field with 9 elements: `a⁸ = 1`, so `a⁴ = 1` or `a⁴ = -1`. -/
lemma no_root9 {E : Type*} [Field E] [Finite E] [CharP E 3] (card : Nat.card E = 9) (a : E) :
    a^5 - a - 1 ≠ 0 := by
  have : Fintype E := Fintype.ofFinite E
  intro h
  have three : (3 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 3
  have a0 : a ≠ 0 := by rintro rfl; norm_num at h
  have a8 : a^8 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one a a0
    rwa [← Nat.card_eq_fintype_card, card] at this
  rcases mul_eq_zero.mp (show (a^4 - 1) * (a^4 + 1) = 0 by linear_combination a8) with e | e
  · -- For `a⁴ = 1` the value is `-1`.
    exact one_ne_zero (α := E) (by linear_combination a * e - h)
  · -- For `a⁴ = -1` the value is `-2a - 1 = a - 1`, and `a = 1` has `a⁴ = 1`.
    have a1 : a = 1 := by linear_combination h - a * e + a * three
    rw [a1] at e
    exact one_ne_zero (α := E) (by linear_combination three - e)

lemma irreducible3 : Irreducible (X^5 - X - 1 : (ZMod 3)[X]) := by
  have mon : (X^5 - X - 1 : (ZMod 3)[X]).Monic := by monicity!
  have root : ∀ x : ZMod 3, eval x (X^5 - X - 1 : (ZMod 3)[X]) ≠ 0 := fun x => by
    simpa using no_root3 x
  rw [mon.irreducible_iff_lt_natDegree_lt (fun h => by
    have := degree3; rw [h, natDegree_one] at this; omega), degree3]
  intro q mq dq dvd
  have dq' : q.natDegree = 1 ∨ q.natDegree = 2 := by
    rw [Finset.mem_Ioc] at dq; omega
  -- `q` has no root, because `f` has none.
  have nr : ∀ x, q.eval x ≠ 0 := fun x h => root x (eval_eq_zero_of_dvd_of_eval_eq_zero dvd h)
  rcases dq' with d | d
  · refine nr (-q.coeff 0) ?_
    rw [mq.eq_X_add_C d]; simp
  · -- A factor of degree 2 has a root in a field with 9 elements.
    have irr : Irreducible q := irreducible_of_no_root d.ge (by omega) nr
    have : Fact (Irreducible q) := ⟨irr⟩
    let pb := AdjoinRoot.powerBasis irr.ne_zero
    have fin : Module.Finite (ZMod 3) (AdjoinRoot q) := pb.finite
    have fd : finrank (ZMod 3) (AdjoinRoot q) = 2 := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, d]
    have : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 3)
    have : CharP (AdjoinRoot q) 3 := charP_of_injective_algebraMap
      (algebraMap (ZMod 3) (AdjoinRoot q)).injective 3
    have card : Nat.card (AdjoinRoot q) = 9 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 3), fd, Nat.card_zmod]; norm_num
    refine no_root9 card (AdjoinRoot.root q) ?_
    have := (AdjoinRoot.mk_eq_zero (f := q)).mpr dvd
    simpa using this

/-! ### Modulo 2 -/

lemma factors2 : (X^5 - X - 1 : (ZMod 2)[X]) = (X^2 + X + 1) * (X^3 + X^2 + 1) := by
  have two : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination -(X + 1 + X^2 + X^3 + X^4) * two

lemma quad_degree : (X^2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
lemma cubic_degree : (X^3 + X^2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!

lemma quad_irreducible : Irreducible (X^2 + X + 1 : (ZMod 2)[X]) :=
  irreducible_of_no_root quad_degree.ge (by rw [quad_degree]; norm_num) fun x => by
    simpa using (by decide : ∀ x : ZMod 2, x^2 + x + 1 ≠ 0) x

lemma cubic_irreducible : Irreducible (X^3 + X^2 + 1 : (ZMod 2)[X]) :=
  irreducible_of_no_root (by rw [cubic_degree]; norm_num) cubic_degree.le fun x => by
    simpa using (by decide : ∀ x : ZMod 2, x^3 + x^2 + 1 ≠ 0) x

/-! ### Together -/

set_option maxRecDepth 100000 in
lemma third_power : ∀ π : Perm (Fin 5), π.cycleType = {2,3} → (π^3).cycleType = {2} := by
  decide +kernel

/-- The third power of an element with one cycle of length 2 and one of length 3 exchanges two
points and fixes the others. -/
lemma cube_isSwap {π : Perm (Fin 5)} (h : π.cycleType = {2,3}) : (π^3).IsSwap :=
  isSwap_iff_cycleType.mpr (third_power π h)

lemma irreducible_f : Irreducible (overQ f) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact irreducibleQ f_monic 3 (by rw [f_modulo]; exact irreducible3)

section Group
variable {L : Type*} [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (overQ f)] {α : Fin 5 → L}

lemma long_cycle (h : Roots (overQ f) α) :
    ∃ π ∈ group h, π.IsCycle ∧ π.supportFinset.card = 5 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨π, hp, -, ct⟩ := element f_monic h irreducible_f.separable 3 {X^5 - X - 1}
    (by simp only [Multiset.mem_singleton, forall_eq]; exact ⟨by monicity!, irreducible3⟩)
    (Multiset.nodup_singleton _) (by rw [Multiset.prod_singleton, f_modulo])
  rw [Multiset.map_singleton, degree3] at ct
  have ct' : π.cycleType = {5} := by rw [ct]; decide
  exact ⟨π, hp, card_cycleType_eq_one.mp (by rw [ct']; rfl), by rw [← sum_cycleType, ct']; rfl⟩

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

/-- **fld.equation.eg-all-permutations**. -/
theorem main :
    -- Modulo 3
    Irreducible (X^5 - X - 1 : (ZMod 3)[X]) ∧ Irreducible (X^5 - X - 1 : ℚ[X]) ∧
    -- Modulo 2
    (X^5 - X - 1 : (ZMod 2)[X]) = (X^2 + X + 1) * (X^3 + X^2 + 1) ∧
    Irreducible (X^2 + X + 1 : (ZMod 2)[X]) ∧ Irreducible (X^3 + X^2 + 1 : (ZMod 2)[X]) ∧
    (X^2 + X + 1 : (ZMod 2)[X]) ≠ X^3 + X^2 + 1 ∧
    -- Together, for every splitting field and every numbering of the roots
    ∀ (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (X^5 - X - 1 : ℚ[X])],
      (∃ α : Fin 5 → L, Roots (X^5 - X - 1 : ℚ[X]) α) ∧
      Nonempty ((L ≃ₐ[ℚ] L) ≃* Perm (Fin 5)) ∧ Nat.card (L ≃ₐ[ℚ] L) = 120 ∧
      ∀ (α : Fin 5 → L) (h : Roots (X^5 - X - 1 : ℚ[X]) α),
        (∃ π ∈ group h, π.IsCycle ∧ π.supportFinset.card = 5) ∧
        (∃ π ∈ group h, π.cycleType = {2,3} ∧ (π^3).IsSwap) ∧
        group h = ⊤ := by
  refine ⟨irreducible3, f_overQ ▸ irreducible_f, factors2, quad_irreducible, cubic_irreducible,
    fun e => ?_, ?_⟩
  · have := congrArg natDegree e
    rw [quad_degree, cubic_degree] at this; omega
  rw [← f_overQ]
  intro L _ _ _
  obtain ⟨α, h⟩ := numbering (L := L) (overQ f) irreducible_f.separable (n := 5)
    (by rw [f_overQ]; compute_degree!)
  let e : (L ≃ₐ[ℚ] L) ≃* Perm (Fin 5) :=
    (groupEquiv h).trans ((MulEquiv.subgroupCongr (group_top h)).trans Subgroup.topEquiv)
  refine ⟨⟨α, h⟩, ⟨e⟩, ?_, fun α h => ⟨long_cycle h, ?_, group_top h⟩⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  · obtain ⟨π, hp, ct⟩ := two_and_three h
    exact ⟨π, hp, ct, cube_isSwap ct⟩

end
end Arche.Lessons.Next.N3Equation.AllPermutations
