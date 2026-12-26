import Arche.Lessons.InverseGalois.Shared
import Mathlib.GroupTheory.CosetCover
/-!
fld.equation.galois-table.proof: one number `V` that generates the splitting field, its minimal
polynomial, and the table of the arrangements of the roots that belong to the group.
-/
namespace Arche.Lessons.Next.N3Equation.GaloisTable
noncomputable section
open Polynomial Module IntermediateField Equiv
open Arche.Lessons.InverseGalois.Shared
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}

/-- The number `V_π = c₁ α_{π(1)} + ⋯ + cₙ α_{π(n)}`. -/
def value (α : Fin n → L) (c : Fin n → K) (π : Perm (Fin n)) : L :=
  ∑ i, algebraMap K L (c i) * α (π i)

/-- Step 1. The coefficients for which `V_π` and `V_ρ` are equal form a subspace. -/
def coincide (K : Type*) [Field K] [Algebra K L] (α : Fin n → L) (π ρ : Perm (Fin n)) :
    Subspace K (Fin n → K) where
  carrier := {c | ∑ i, algebraMap K L (c i) * (α (π i) - α (ρ i)) = 0}
  zero_mem' := by simp
  add_mem' {c d} hc hd := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] at *
    rw [hc, hd, add_zero]
  smul_mem' t c hc := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      ← Finset.mul_sum] at *
    rw [hc, mul_zero]

/-- Step 1. The subspace is proper: a unit vector does not belong to it. -/
lemma coincide_ne_top {α : Fin n → L} (inj : Function.Injective α) {π ρ : Perm (Fin n)}
    (ne : π ≠ ρ) : coincide K α π ρ ≠ ⊤ := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, π i ≠ ρ i := by
    by_contra h
    push Not at h
    exact ne (Equiv.ext h)
  intro top
  have mem : (Pi.single i (1 : K) : Fin n → K) ∈ coincide K α π ρ := top ▸ Submodule.mem_top
  change ∑ j, algebraMap K L ((Pi.single i (1 : K) : Fin n → K) j) * (α (π j) - α (ρ j)) = 0 at mem
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, map_one, one_mul, sub_eq_zero] at mem
  exact hi (inj mem)

/-- Step 1. There are coefficients outside all these subspaces. -/
lemma exists_coefficients [Infinite K] {α : Fin n → L} (inj : Function.Injective α) :
    ∃ c : Fin n → K, Function.Injective (value α c) := by
  classical
  let s : Finset (Subspace K (Fin n → K)) :=
    (Finset.univ.filter fun q : Perm (Fin n) × Perm (Fin n) => q.1 ≠ q.2).image
      fun q => coincide K α q.1 q.2
  have top : ⊤ ∉ s := by
    intro h
    obtain ⟨q, hq, e⟩ := Finset.mem_image.mp h
    exact coincide_ne_top inj (Finset.mem_filter.mp hq).2 e
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).mp (Subspace.biUnion_ne_univ_of_top_notMem top)
  refine ⟨c, fun π ρ e => ?_⟩
  by_contra ne
  refine hc (Set.mem_biUnion (x := coincide K α π ρ)
    (Finset.mem_image.mpr ⟨(π, ρ), by simpa using ne, rfl⟩) ?_)
  change ∑ i, algebraMap K L (c i) * (α (π i) - α (ρ i)) = 0
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr e

variable {f : K[X]} {α : Fin n → L}

/-- Step 2. An automorphism with the permutation `σ` sends `V_π` to `V_{σπ}`. -/
lemma moves_value (h : Roots f α) (c : Fin n → K) (τ : L ≃ₐ[K] L) (π : Perm (Fin n)) :
    τ (value α c π) = value α c (toPerm h τ * π) := by
  simp only [value, map_sum, map_mul, AlgEquiv.commutes]
  exact Finset.sum_congr rfl fun i _ => by rw [← acts h τ (π i)]; rfl

/-- The different conjugates of `V_π` are the `V_{σπ}` with `σ` in the group, and they are the
roots of the minimal polynomial. -/
lemma minpoly_value [IsGalois K L] [FiniteDimensional K L] (h : Roots f α) {c : Fin n → K}
    (inj : Function.Injective (value α c)) (π : Perm (Fin n)) [Fintype (group h)] :
    (minpoly K (value α c π)).map (algebraMap K L) =
      ∏ σ : group h, (X - C (value α c (σ.1 * π))) := by
  classical
  set x := value α c π
  have int : IsIntegral K x := IsIntegral.of_finite K x
  have j : Function.Injective fun σ : group h => value α c (σ.1 * π) :=
    fun σ τ e => Subtype.ext (mul_right_cancel (inj e))
  have nd : ((minpoly K x).map (algebraMap K L)).roots.Nodup :=
    nodup_roots (Separable.map (show (minpoly K x).Separable from IsGalois.separable K x))
  have eq : ((minpoly K x).map (algebraMap K L)).roots =
      (Finset.univ.image fun σ : group h => value α c (σ.1 * π)).val := by
    apply (Multiset.Nodup.ext nd (Finset.nodup _)).mpr
    intro y
    rw [mem_roots ((minpoly.monic int).map _).ne_zero, IsRoot.def, eval_map_algebraMap,
      Finset.mem_val, Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨τ, ht⟩ := minpoly.exists_algEquiv_of_root' int.isAlgebraic hy
      exact ⟨⟨_, τ, rfl⟩, Finset.mem_univ _, by rw [← ht]; exact (moves_value h c τ π).symm⟩
    · rintro ⟨⟨_, τ, rfl⟩, -, rfl⟩
      rw [← moves_value h c τ π]
      change aeval (τ x) (minpoly K x) = 0
      rw [aeval_algHom_apply τ x, minpoly.aeval, map_zero]
  rw [((IsGalois.splits K x)).eq_prod_roots_of_monic ((minpoly.monic int).map _), eq,
    ← Finset.prod_image (s := Finset.univ) (g := fun σ : group h => value α c (σ.1 * π))
      (f := fun y => X - C y) (fun _ _ _ _ e => j e)]
  rfl

/-- Step 2. Only the identity fixes `V`, so `V` generates the splitting field. -/
lemma generates [IsSplittingField K L f] [IsGalois K L] [FiniteDimensional K L] (h : Roots f α)
    {c : Fin n → K} (inj : Function.Injective (value α c)) : K⟮value α c 1⟯ = ⊤ := by
  have bot : K⟮value α c 1⟯.fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro τ ht
    have fix : τ (value α c 1) = value α c 1 :=
      (mem_fixingSubgroup_iff _ _).mp ht _ (mem_adjoin_simple_self K _)
    rw [moves_value h] at fix
    have one : toPerm h τ = 1 := by simpa using inj fix
    exact faithful h (one.trans (map_one _).symm)
  rw [← IsGalois.fixedField_fixingSubgroup K⟮value α c 1⟯, bot, fixedField_bot]

/-- Step 3. The product over all permutations has its coefficients in `K`. -/
lemma all_lifts [IsGalois K L] [FiniteDimensional K L] (h : Roots f α) (c : Fin n → K) :
    ∃ R : K[X], R.map (algebraMap K L) = ∏ π : Perm (Fin n), (X - C (value α c π)) := by
  apply (mem_lifts _).mp
  rw [lifts_iff_coeff_lifts]
  intro k
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro τ
  have fixed : (∏ π : Perm (Fin n), (X - C (value α c π))).map (τ : L →+* L) =
      ∏ π : Perm (Fin n), (X - C (value α c π)) := by
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft (toPerm h τ)) _ _ fun π => ?_
    rw [Polynomial.map_sub, map_X, map_C]
    exact congrArg (fun y => X - C y) (moves_value h c τ π)
  conv_rhs => rw [← fixed]
  rw [coeff_map]; rfl

/-- **fld.equation.galois-table**, with `fld.equation.galois-table.proof`. `f` has no multiple
roots (its leading coefficient need not be 1), `α` numbers its roots in the splitting field `L`,
and `group h` is the group of `L/K` as a subgroup of `S_n` by `σ(α i) = α (σ i)`. -/
theorem main [Infinite K] (f : K[X]) (sep : f.Separable) [IsSplittingField K L f]
    (α : Fin n → L) (h : Roots f α) [Fintype (group h)] :
    -- (a)
    (∃ c : Fin n → K, Function.Injective (value α c)) ∧
    ∀ c : Fin n → K, Function.Injective (value α c) →
      -- (b)
      K⟮value α c 1⟯ = ⊤ ∧
      (minpoly K (value α c 1)).map (algebraMap K L) = ∏ σ : group h, (X - C (value α c σ.1)) ∧
      (∃ R : K[X], R.map (algebraMap K L) = ∏ π : Perm (Fin n), (X - C (value α c π)) ∧
        ∀ g : K[X], Irreducible g → g ∣ R → g.natDegree = Nat.card (group h)) ∧
      -- (c)
      (∃ A : Fin n → K[X], ∀ i, aeval (value α c 1) (A i) = α i) ∧
      ∀ A : Fin n → K[X], (∀ i, aeval (value α c 1) (A i) = α i) →
        (∀ σ ∈ group h, ∀ i, aeval (value α c σ) (A i) = α (σ i)) ∧
        Set.BijOn (fun V' i => aeval V' (A i)) ((minpoly K (value α c 1)).rootSet L)
          {l | ∃ σ ∈ group h, l = fun i => α (σ i)} := by
  classical
  have := IsSplittingField.finiteDimensional L f
  have : IsGalois K L := IsGalois.of_separable_splitting_field sep
  refine ⟨exists_coefficients h.inj, fun c inj => ?_⟩
  have gen := generates h inj
  have min : (minpoly K (value α c 1)).map (algebraMap K L) =
      ∏ σ : group h, (X - C (value α c σ.1)) := by simpa using minpoly_value h inj 1
  refine ⟨gen, min, ?_, ?_, fun A hA => ?_⟩
  · -- Step 3
    obtain ⟨R, hR⟩ := all_lifts h c
    refine ⟨R, hR, fun g irr dvd => ?_⟩
    have split : (g.map (algebraMap K L)).Splits :=
      ((hR ▸ Splits.prod fun π _ => Splits.X_sub_C _ :
        (R.map (algebraMap K L)).Splits)).of_dvd
        (hR ▸ Finset.prod_ne_zero_iff.mpr fun π _ => X_sub_C_ne_zero _)
        (Polynomial.map_dvd _ dvd)
    obtain ⟨y, hy⟩ := split.exists_eval_eq_zero (by
      rw [degree_map]; exact (degree_pos_of_irreducible irr).ne')
    have root : eval y (R.map (algebraMap K L)) = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ dvd) hy
    rw [hR, eval_prod, Finset.prod_eq_zero_iff] at root
    obtain ⟨π, -, hp⟩ := root
    have e : y = value α c π := by simpa [sub_eq_zero] using hp
    rw [eval_map_algebraMap, e] at hy
    have deg := congrArg natDegree (minpoly_value h inj π)
    rw [natDegree_map, natDegree_prod _ _ fun σ _ => X_sub_C_ne_zero _] at deg
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one] at deg
    rw [Nat.card_eq_fintype_card, ← deg, ← minpoly.eq_of_irreducible irr hy,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr irr.ne_zero))]
  · -- The roots are polynomials in `V`, because `V` generates `L`.
    have all : ∀ i, ∃ p : K[X], aeval (value α c 1) p = α i := by
      intro i
      have mem : α i ∈ K⟮value α c 1⟯ := gen ▸ mem_top
      rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic
          (IsIntegral.of_finite K _).isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval] at mem
      exact mem
    choose A hA using all
    exact ⟨A, hA⟩
  · -- Step 4
    have table : ∀ σ ∈ group h, ∀ i, aeval (value α c σ) (A i) = α (σ i) := by
      rintro _ ⟨τ, rfl⟩ i
      rw [← mul_one (toPerm h τ), ← moves_value h, mul_one, acts h, ← hA i,
        aeval_algHom_apply τ]
    have roots : ∀ y, y ∈ (minpoly K (value α c 1)).rootSet L ↔ ∃ σ ∈ group h, y = value α c σ := by
      intro y
      rw [mem_rootSet, and_iff_right (minpoly.ne_zero (IsIntegral.of_finite K _)),
        ← eval_map_algebraMap, min, eval_prod, Finset.prod_eq_zero_iff]
      simp [sub_eq_zero]
    refine ⟨table, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨σ, hs, rfl⟩ := (roots y).mp hy
      exact ⟨σ, hs, funext (table σ hs)⟩
    · intro y hy z hz e
      obtain ⟨σ, hs, rfl⟩ := (roots y).mp hy
      obtain ⟨ρ, hr, rfl⟩ := (roots z).mp hz
      congr 1
      refine Equiv.ext fun i => h.inj ?_
      rw [← table σ hs i, ← table ρ hr i]
      exact congrFun e i
    · rintro _ ⟨σ, hs, rfl⟩
      exact ⟨_, (roots _).mpr ⟨σ, hs, rfl⟩, funext (table σ hs)⟩

end
end Arche.Lessons.Next.N3Equation.GaloisTable
