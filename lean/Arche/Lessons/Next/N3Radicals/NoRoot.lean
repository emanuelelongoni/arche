import Arche.Lessons.Next.N3Radicals.UnsolvableNeighbour

/-!
# What radicals cannot reach

Certifies `x.fld.radical.no-root.solution`. The five roots of `f = x⁵ - 5x + 1` are complex numbers,
numbered by `α : Fin 5 → ℂ`.
-/

namespace Arche.Lessons.Next.N3Radicals.NoRoot

noncomputable section
open Polynomial Polynomial.Gal IntermediateField Galois.Radicals UnsolvableNeighbour
open InverseGalois InverseGalois.Shared
open InverseGalois.PrimeDegree (SolvableByRadicals)

/-- A number can be reached if it lies in a field that arises from `ℚ` by adjoining radicals. -/
def Reach (z : ℂ) : Prop := ∃ M : IntermediateField ℚ ℂ, Tower M ∧ z ∈ M

/-- No root of `f` can be reached. -/
lemma root_not_reach {z : ℂ} (hz : z ∈ f.rootSet ℂ) : ¬ Reach z := by
  rintro ⟨M, h, mem⟩
  exact UnsolvableNeighbour.main.2.2.2 ℂ M h z mem (by simpa [f] using (mem_rootSet.mp hz).2)

/-- Step 1. Part (a), with the polynomial `xⁿ⁻⁵(x⁵ - 5x + 1)`. -/
theorem step1 {n : ℕ} (hn : 5 ≤ n) :
    (X ^ (n - 5) * f).natDegree = n ∧ ¬ SolvableByRadicals (X ^ (n - 5) * f) := by
  have f0 : f ≠ 0 := UnsolvableNeighbour.step1.ne_zero
  have p0 : X ^ (n - 5) * f ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) f0
  constructor
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) f0, natDegree_X_pow, deg]; omega
  · rintro ⟨M, h, le⟩
    -- the roots of the second factor could be reached
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) f
      (by rw [degree_eq_natDegree f0, deg]; norm_num)
    have mem : x ∈ M := le (subset_adjoin _ _ (mem_rootSet.mpr ⟨p0, by rw [map_mul, hx, mul_zero]⟩))
    exact UnsolvableNeighbour.main.2.2.2 _ M h x mem (by simpa [f] using hx)

variable {α : Fin 5 → ℂ}

/-- The same roots in the splitting field. -/
def low (h : Roots f α) (i : Fin 5) : f.SplittingField :=
  ((rootsEquivRootsAux f ℂ).symm ⟨α i, h.mem i⟩).val

lemma low_map (h : Roots f α) (i : Fin 5) : algebraMap f.SplittingField ℂ (low h i) = α i :=
  congrArg Subtype.val ((rootsEquivRootsAux f ℂ).apply_symm_apply ⟨α i, h.mem i⟩)

lemma low_roots (h : Roots f α) : Roots f (low h) := by
  constructor
  · intro i j e
    apply h.inj
    rw [← low_map h, ← low_map h, e]
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ((rootsEquivRootsAux f ℂ).symm ⟨α i, h.mem i⟩).2
    · intro hx
      obtain ⟨i, hi⟩ := h.exists (rootsEquivRootsAux f ℂ ⟨x, hx⟩).2
      refine ⟨i, (algebraMap f.SplittingField ℂ).injective ?_⟩
      rw [low_map h, hi]; rfl

/-- The group consists of all permutations of the numbered roots. -/
lemma all_perms (h : Roots f α) (π : Equiv.Perm (Fin 5)) : ∃ σ : f.Gal, ∀ i,
    algebraMap f.SplittingField ℂ (σ (low h i)) = α (π i) := by
  let e : Fin 5 ≃ f.rootSet ℂ := Equiv.ofBijective (fun i => ⟨α i, h.mem i⟩)
    ⟨fun i j q => h.inj (congrArg Subtype.val q), fun x => by
      obtain ⟨i, hi⟩ := h.exists x.2; exact ⟨i, Subtype.ext hi⟩⟩
  obtain ⟨σ, hσ⟩ := UnsolvableNeighbour.step3.2 (e.permCongr π)
  refine ⟨σ, fun i => ?_⟩
  have := congrArg Subtype.val (Equiv.ext_iff.mp hσ (e i))
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at this
  exact this

/-- The group carries `αᵢαⱼ` to every other product, so they have one minimal polynomial. -/
lemma conjugate (h : Roots f α) (i j : Fin 5) (π : Equiv.Perm (Fin 5)) :
    aeval (α (π i) * α (π j)) (minpoly ℚ (α i * α j)) = 0 := by
  obtain ⟨σ, hσ⟩ := all_perms h π
  let ι := IsScalarTower.toAlgHom ℚ f.SplittingField ℂ
  have low0 : aeval (low h i * low h j) (minpoly ℚ (α i * α j)) = 0 := by
    have e : ι (low h i * low h j) = α i * α j := by
      rw [map_mul]; exact congrArg₂ _ (low_map h i) (low_map h j)
    have e' := aeval_algHom_apply ι (low h i * low h j) (minpoly ℚ (α i * α j))
    rw [e, minpoly.aeval] at e'
    exact (map_eq_zero ι).mp e'.symm
  have e : α (π i) * α (π j) = ι (σ (low h i * low h j)) := by
    rw [map_mul, map_mul, ← hσ, ← hσ]; rfl
  rw [e, aeval_algHom_apply, aeval_algHom_apply, low0, map_zero, map_zero]

/-- Step 2. A product of two different roots cannot be reached. -/
theorem step2 (h : Roots f α) {i j : Fin 5} (ij : i ≠ j) : ¬ Reach (α i * α j) := by
  rintro ⟨M, tower, mem⟩
  have int (i : Fin 5) : IsIntegral ℚ (α i) :=
    (isAlgebraic_iff_isIntegral.mp ⟨f, (mem_rootSet.mp (h.mem i)).1, (mem_rootSet.mp (h.mem i)).2⟩)
  have hint := (int i).mul (int j)
  -- one field `N` contains all products
  obtain ⟨N, hN, all⟩ := OneRootIsEnough.all_roots (minpoly.irreducible hint) tower mem
    (minpoly.aeval _ _) ℂ
  have prod (π : Equiv.Perm (Fin 5)) : α (π i) * α (π j) ∈ N :=
    all (mem_rootSet.mpr ⟨minpoly.ne_zero hint, conjugate h i j π⟩)
  obtain ⟨k, ki, kj⟩ : ∃ k : Fin 5, k ≠ i ∧ k ≠ j :=
    (by decide : ∀ i j : Fin 5, ∃ k : Fin 5, k ≠ i ∧ k ≠ j) i j
  have p1 : α i * α j ∈ N := prod 1
  have p2 : α i * α k ∈ N := by
    simpa [Equiv.swap_apply_of_ne_of_ne ij ki.symm] using prod (Equiv.swap j k)
  have p3 : α k * α j ∈ N := by
    simpa [Equiv.swap_apply_of_ne_of_ne ij.symm kj.symm] using prod (Equiv.swap i k)
  -- no root is zero
  have nz (i : Fin 5) : α i ≠ 0 := by
    intro e
    have := (mem_rootSet.mp (h.mem i)).2
    rw [e] at this
    norm_num [f] at this
  have sq : α i ^ 2 ∈ N := by
    have e : α i ^ 2 = (α i * α j) * (α i * α k) / (α k * α j) := by
      field_simp [nz j, nz k]
    rw [e]
    exact div_mem (mul_mem p1 p2) p3
  -- after adjoining a square root the field contains the root
  exact root_not_reach (h.mem i) ⟨N ⊔ ℚ⟮α i⟯, .step hN (α i) 2 two_ne_zero sq,
    (le_sup_right : ℚ⟮α i⟯ ≤ _) (mem_adjoin_simple_self _ _)⟩

/-- The product of all five roots is `-1`. -/
theorem product (h : Roots f α) : ∏ i, α i = -1 := by
  have mon : f.Monic := by unfold f; monicity!
  have fac := congrArg (eval 0) (factorisation (low_roots h) mon UnsolvableNeighbour.step1.separable)
  have one : aeval (0 : f.SplittingField) f = 1 := by
    change aeval (0 : f.SplittingField) (X ^ 5 - C 5 * X + C 1 : ℚ[X]) = 1
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
    ring
  rw [eval_prod, eval_map_algebraMap, one] at fac
  have e : (1 : f.SplittingField) = -∏ i, low h i := by
    rw [fac, Fin.prod_univ_five, Fin.prod_univ_five]
    simp only [eval_sub, eval_X, eval_C]
    ring
  have := congrArg (algebraMap f.SplittingField ℂ) e
  rw [map_one, map_neg, map_prod, Finset.prod_congr rfl fun i _ => low_map h i] at this
  rw [this, neg_neg]

/-- Step 3. The square of the product of the differences is the discriminant, a rational number. -/
theorem step3 (h : Roots f α) : Reach (∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j)) := by
  obtain ⟨D, hD, -⟩ := Discriminant.disc_mem UnsolvableNeighbour.step1.separable (low_roots h)
  set d := ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j)
  have hd : algebraMap f.SplittingField ℂ (Discriminant.delta (low h)) = d := by
    simp only [Discriminant.delta, map_prod, map_sub, low_map, d]
  have sq : d ^ 2 = algebraMap ℚ ℂ D := by
    rw [← hd, ← map_pow, ← hD, ← IsScalarTower.algebraMap_apply]
  exact ⟨⊥ ⊔ ℚ⟮d⟯, .step .start d 2 two_ne_zero (by rw [sq]; exact IntermediateField.algebraMap_mem _ D),
    (le_sup_right : ℚ⟮d⟯ ≤ _) (mem_adjoin_simple_self _ _)⟩

/-- `x.fld.radical.no-root.solution`. (a) For every `n ≥ 5` some polynomial of degree `n` over `ℚ` is
not solvable by radicals. The polynomial `x⁵ - 5x + 1` has five different complex roots
`α₁, …, α₅`, and for every numbering: (b) no product of two different roots can be reached, but the
product of all five is `-1` and can be reached; (c) the product of all differences `αᵢ - αⱼ` with
`i < j` can be reached. -/
theorem main :
    (∀ n ≥ 5, ∃ p : ℚ[X], p.natDegree = n ∧ ¬ SolvableByRadicals p) ∧
    (∃ α : Fin 5 → ℂ, Roots (X ^ 5 - C 5 * X + C 1 : ℚ[X]) α) ∧
    ∀ α : Fin 5 → ℂ, Roots (X ^ 5 - C 5 * X + C 1 : ℚ[X]) α →
      (∀ i j, i ≠ j → ¬ Reach (α i * α j)) ∧
      (∏ i, α i = -1 ∧ Reach (∏ i, α i)) ∧
      Reach (∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j)) := by
  refine ⟨fun n hn => ⟨_, step1 hn⟩, ?_, fun α h => ⟨fun i j => step2 h, ⟨product h, ?_⟩, step3 h⟩⟩
  · let e := (Fintype.equivFinOfCardEq five).symm
    refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
    exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  · rw [product h]
    exact ⟨⊥, .start, neg_mem (one_mem _)⟩

end
end Arche.Lessons.Next.N3Radicals.NoRoot
