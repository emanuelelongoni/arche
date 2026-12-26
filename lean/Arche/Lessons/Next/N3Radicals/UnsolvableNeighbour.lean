import Arche.Lessons.Next.N3Radicals.OneRootIsEnough

/-!
# An equation of degree five with all 120 symmetries

Certifies `fld.radical.unsolvable-neighbour.proof`, for `f = x⁵ - 5x + 1`.
-/

namespace Arche.Lessons.Next.N3Radicals.UnsolvableNeighbour

noncomputable section
open Polynomial Polynomial.Gal IntermediateField Galois.Radicals

universe v

def f : ℚ[X] := X ^ 5 - C 5 * X + C 1

lemma deg : f.natDegree = 5 := by unfold f; compute_degree!

/-- The polynomial that arises when `x - 1` is put for `x`, with integral coefficients. -/
def g : ℤ[X] := X ^ 5 - C 5 * X ^ 4 + C 10 * X ^ 3 - C 10 * X ^ 2 + C 5

lemma shifted : f.comp (X - C 1) = g.map (Int.castRingHom ℚ) := by
  simp only [f, g, sub_comp, add_comp, pow_comp, mul_comp, X_comp, C_comp, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  simp only [map_ofNat, map_one]
  ring

/-- The criterion of Eisenstein with the prime 5, and the transfer to rational coefficients. -/
lemma g_irreducible : Irreducible (g.map (Int.castRingHom ℚ)) := by
  have hm : g.Monic := by unfold g; monicity!
  have hd : g.degree = 5 := by unfold g; compute_degree!
  have hp := (Ideal.span_singleton_prime (by decide : (5 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_five)
  refine (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp ?_
  refine irreducible_of_eisenstein_criterion hp ?_ ?_ (by rw [hd]; norm_num) ?_ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [hd] at hn
    have : n < 5 := by exact_mod_cast hn
    interval_cases n <;>
      norm_num [Ideal.mem_span_singleton, g, coeff_add, coeff_sub, coeff_X_pow, coeff_C, coeff_ofNat_mul]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [g, coeff_add, coeff_sub, coeff_X_pow, coeff_C, coeff_ofNat_mul]

/-- Step 1. -/
theorem step1 : Irreducible f := by
  have h := g_irreducible
  rw [← shifted] at h
  have e : algEquivAevalXAddC (-1 : ℚ) f = f.comp (X - C 1) := by
    rw [algEquivAevalXAddC_apply, map_neg, ← sub_eq_add_neg]; rfl
  rw [← e] at h
  exact (MulEquiv.irreducible_iff (algEquivAevalXAddC (-1 : ℚ))).mp h

/-- Step 2. Exactly three roots are real. -/
theorem step2 : Fintype.card (f.rootSet ℝ) = 3 := by
  classical
  let F := fun x : ℝ => x ^ 5 - 5 * x + 1
  have hc : Continuous F := by unfold F; fun_prop
  -- the values at -2, -1, 0, 1, 2
  have values : F (-2) = -21 ∧ F (-1) = 5 ∧ F 0 = 1 ∧ F 1 = -3 ∧ F 2 = 23 := by norm_num [F]
  obtain ⟨v1, v2, v3, v4, v5⟩ := values
  obtain ⟨a, ha, ea⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (F (-2)) (F (-1)) by rw [v1, v2]; norm_num)
  obtain ⟨b, hb, eb⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (F 1) (F 0) by rw [v3, v4]; norm_num)
  obtain ⟨c, hc', ec⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (F 1) (F 2) by rw [v4, v5]; norm_num)
  have mem : ∀ x, F x = 0 → x ∈ f.rootSet ℝ := fun x h =>
    mem_rootSet.mpr ⟨step1.ne_zero, by simpa [F, f] using h⟩
  have lower : 3 ≤ Fintype.card (f.rootSet ℝ) := by
    rw [← Set.toFinset_card]
    have ab : a < b := by linarith [ha.2, hb.1]
    have bc : b < c := hb.2.trans hc'.1
    have sub : ({a, b, c} : Finset ℝ) ⊆ (f.rootSet ℝ).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Set.mem_toFinset.mpr (mem _ (by assumption))
    simpa [ab.ne, bc.ne, (ab.trans bc).ne] using Finset.card_le_card sub
  -- the derivative `5(x⁴ - 1)` has only the real zeros `1` and `-1`; then the theorem of Rolle
  have upper : Fintype.card (f.derivative.rootSet ℝ) ≤ 2 := by
    rw [← Set.toFinset_card]
    refine (Finset.card_le_card (t := {1, -1}) fun x hx => ?_).trans Finset.card_le_two
    have h := (mem_rootSet.mp (Set.mem_toFinset.mp hx)).2
    have e : 5 * (x ^ 4 - 1) = 0 := by
      norm_num [f, derivative_mul, derivative_X_pow] at h
      linear_combination h
    have hs : x ^ 2 = 1 := by nlinarith [sq_nonneg x]
    simpa using mul_self_eq_one_iff.mp ((sq x).symm.trans hs)
  exact le_antisymm ((card_rootSet_le_derivative f).trans (by omega)) lower

instance : Fact (f.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩

lemma five : Fintype.card (f.rootSet ℂ) = 5 := by
  rw [card_rootSet_eq_natDegree step1.separable (IsAlgClosed.splits _), deg]

/-- Step 3. The group consists of all permutations of the five complex roots. -/
theorem step3 : Function.Bijective (galActionHom f ℂ) := by
  classical
  let H := (galActionHom f ℂ).range
  -- the group is transitive, so 5 divides its order
  have trans := galAction_isPretransitive f ℂ step1
  have dvd : Fintype.card (f.rootSet ℂ) ∣ Fintype.card H := by
    have : Nonempty (f.rootSet ℂ) := Fintype.card_pos_iff.mp (by rw [five]; norm_num)
    obtain ⟨x⟩ := this
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr (MonoidHom.ofInjective (galActionHom_injective f ℂ)).toEquiv,
      ← MulAction.index_stabilizer_of_transitive f.Gal x]
    exact Subgroup.index_dvd_card _
  -- complex conjugation fixes three roots and exchanges the other two
  let τ := restrict f ℂ (Complex.conjAe.restrictScalars ℚ)
  have swap : (galActionHom f ℂ τ).IsSwap := by
    rw [← Equiv.Perm.card_supportFinset_eq_two]
    have e := card_complex_roots_eq_card_real_add_card_not_gal_inv f
    rw [Set.toFinset_card, Set.toFinset_card, five, step2] at e
    exact Nat.add_left_cancel (n := 3) e.symm
  have full : H = ⊤ := Equiv.Perm.subgroup_eq_top_of_swap_mem (by rw [five]; norm_num)
    (by convert dvd) ⟨τ, rfl⟩ swap
  exact ⟨galActionHom_injective f ℂ, MonoidHom.range_eq_top.mp full⟩

/-- Step 4. The group is not solvable. -/
theorem step4 : ¬ Group.IsSolvable f.Gal := by
  intro h
  let e := (MulEquiv.ofBijective _ step3).trans
    (Equiv.permCongrHom (Fintype.equivFinOfCardEq five))
  exact Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)

/-- `fld.radical.unsolvable-neighbour.proof`. The polynomial `x⁵ - 5x + 1` has five complex roots,
its group over `ℚ` acts on them faithfully by all 120 permutations, and no root in any extension of
`ℚ` lies in a field that is reached from `ℚ` by radicals. -/
theorem main : Nat.card (f.rootSet ℂ) = 5 ∧ Function.Bijective (galActionHom f ℂ) ∧
    Nat.card f.Gal = 120 ∧
    ∀ (F : Type v) [Field F] [Algebra ℚ F] (M : IntermediateField ℚ F), Tower M →
      ∀ x ∈ M, x ^ 5 - 5 * x + 1 ≠ 0 := by
  classical
  refine ⟨Nat.card_eq_fintype_card.trans five, step3, ?_, fun F _ _ M h x hx e => ?_⟩
  · rw [Nat.card_congr (Equiv.ofBijective _ step3), Nat.card_eq_fintype_card, Fintype.card_perm,
      five]
    rfl
  · exact (OneRootIsEnough.main f step1).2 f.SplittingField step4 F M h x hx (by simpa [f] using e)

end
end Arche.Lessons.Next.N3Radicals.UnsolvableNeighbour
