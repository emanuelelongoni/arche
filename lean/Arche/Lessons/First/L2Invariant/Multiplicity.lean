import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-! The dimensions of the eigenspaces and the multiplicities of the roots. -/

open Module Polynomial Finset
namespace Arche.Lessons.First.L2Invariant.Multiplicity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `V` has a basis that consists of eigenvectors of `T`. -/
def HasEigenbasis (T : End K V) : Prop :=
  ∃ b : Basis (Fin (finrank K V)) K V, ∀ j, ∃ μ, T.HasEigenvector μ (b j)

/-- `lam` lists the different eigenvalues of `T`, each of them once. -/
structure Lists (T : End K V) {k : ℕ} (lam : Fin k → K) : Prop where
  injective : Function.Injective lam
  all : ∀ μ, T.HasEigenvalue μ ↔ ∃ i, lam i = μ

/-- In finite dimension there is such a list. -/
theorem exists_lists [FiniteDimensional K V] (T : End K V) :
    ∃ (k : ℕ) (lam : Fin k → K), Lists T lam := by
  classical
  have fin : {μ | T.HasEigenvalue μ}.Finite := by
    refine T.charpoly.roots.toFinset.finite_toSet.subset fun μ h => ?_
    simpa [T.charpoly_monic.ne_zero] using (End.hasEigenvalue_iff_isRoot_charpoly T μ).mp h
  let e := fin.toFinset.equivFin.symm
  refine ⟨_, fun i => (e i : K), Subtype.val_injective.comp e.injective, fun μ => ?_⟩
  constructor
  · intro h
    exact ⟨e.symm ⟨μ, by simpa using h⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact fin.mem_toFinset.mp (e i).2

/-- Step 1: on the eigenspace, `T` is multiplication by `μ`, with the polynomial `(t - μ) ^ d`. -/
theorem charpoly_eigenspace [FiniteDimensional K V] (T : End K V) (μ : K)
    (h : ∀ v ∈ T.eigenspace μ, T v ∈ T.eigenspace μ) :
    (LinearMap.restrict T h).charpoly = (X - C μ) ^ finrank K (T.eigenspace μ) := by
  classical
  let b := finBasis K (T.eigenspace μ)
  have scalar : LinearMap.restrict T h = μ • LinearMap.id := by
    ext v
    simpa using End.mem_eigenspace_iff.mp v.2
  have matrix : LinearMap.toMatrix b b (LinearMap.restrict T h) = Matrix.diagonal fun _ => μ := by
    rw [scalar, map_smul, LinearMap.toMatrix_id, Matrix.smul_one_eq_diagonal]
  rw [← LinearMap.charpoly_toMatrix _ b, matrix, Matrix.charpoly_diagonal]
  simp

/-- Step 1. -/
theorem compare [FiniteDimensional K V] (T : End K V) {μ : K} (hμ : T.HasEigenvalue μ) :
    1 ≤ finrank K (T.eigenspace μ) ∧
      finrank K (T.eigenspace μ) ≤ T.charpoly.rootMultiplicity μ := by
  constructor
  · exact Submodule.one_le_finrank_iff.mpr hμ
  · have invariant : ∀ v ∈ T.eigenspace μ, T v ∈ T.eigenspace μ := by
      intro v hv
      rw [End.mem_eigenspace_iff.mp hv]
      exact Submodule.smul_mem _ _ hv
    have product := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ _ T invariant
    rw [charpoly_eigenspace] at product
    exact (le_rootMultiplicity_iff T.charpoly_monic.ne_zero).mpr (Dvd.intro _ product.symm)

/-- Step 2: bases of the eigenspaces are independent together. -/
theorem together (T : End K V) {k : ℕ} {lam : Fin k → K} (inj : Function.Injective lam)
    {ι : Fin k → Type*} [∀ i, Fintype (ι i)] (B : ∀ i, Basis (ι i) K (T.eigenspace (lam i))) :
    LinearIndependent K fun p : Σ i, ι i => (B p.1 p.2 : V) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c rel
  -- collect the terms that belong to `B i`
  let u (i : Fin k) : T.eigenspace (lam i) := ∑ j, c ⟨i, j⟩ • B i j
  have sum : ∑ i, (u i : V) = 0 := by
    rw [← rel, Fintype.sum_sigma]
    simp [u]
  have vanish : ∀ i, u i = 0 := by
    by_contra some
    push Not at some
    obtain ⟨r, hr⟩ := some
    -- those that are not zero are eigenvectors for different eigenvalues
    let v (i : {i // u i ≠ 0}) : V := u i
    have independent : LinearIndependent K v :=
      T.eigenvectors_linearIndependent' (fun i : {i // u i ≠ 0} => lam i)
        (inj.comp Subtype.val_injective) v
        fun i => ⟨(u i).2, fun h => i.2 (Subtype.ext h)⟩
    have relation : ∑ i, (1 : K) • v i = 0 := by
      simp only [one_smul, v]
      rw [← sum, ← Finset.sum_subtype {i | u i ≠ 0} (by simp) fun i => (u i : V)]
      exact sum_subset (subset_univ _) fun i _ hi => by simpa using hi
    exact one_ne_zero (Fintype.linearIndependent_iff.mp independent (fun _ => 1) relation ⟨r, hr⟩)
  rintro ⟨i, j⟩
  exact Fintype.linearIndependent_iff.mp (B i).linearIndependent (fun j => c ⟨i, j⟩) (vanish i) j

/-- Step 2, the count. -/
theorem sum_le [FiniteDimensional K V] (T : End K V) {k : ℕ} {lam : Fin k → K}
    (inj : Function.Injective lam) :
    ∑ i, finrank K (T.eigenspace (lam i)) ≤ finrank K V := by
  simpa using (together T inj fun i => finBasis K (T.eigenspace (lam i))).fintype_card_le_finrank

/-- Step 3. -/
theorem basis_iff [FiniteDimensional K V] (T : End K V) {k : ℕ} {lam : Fin k → K}
    (h : Lists T lam) :
    HasEigenbasis T ↔ ∑ i, finrank K (T.eigenspace (lam i)) = finrank K V := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    refine le_antisymm (sum_le T h.injective) ?_
    -- each basis vector lies in some eigenspace
    have place : ∀ j, ∃ i, b j ∈ T.eigenspace (lam i) := by
      intro j
      obtain ⟨μ, hμ⟩ := hb j
      obtain ⟨i, rfl⟩ := (h.all μ).mp (End.hasEigenvalue_of_hasEigenvector hμ)
      exact ⟨i, hμ.1⟩
    choose σ hσ using place
    -- at most `d i` of them lie in the space with number `i`
    have few : ∀ i, #{j | σ j = i} ≤ finrank K (T.eigenspace (lam i)) := by
      intro i
      let w (j : {j // σ j = i}) : T.eigenspace (lam i) := ⟨b j, by have := hσ j; rwa [j.2] at this⟩
      have independent : LinearIndependent K w :=
        LinearIndependent.of_comp (T.eigenspace (lam i)).subtype
          (b.linearIndependent.comp _ Subtype.val_injective)
      simpa [Fintype.card_subtype] using independent.fintype_card_le_finrank
    calc finrank K V = #(univ : Finset (Fin (finrank K V))) := by simp
      _ = ∑ i, #{j | σ j = i} := card_eq_sum_card_fiberwise fun _ _ => mem_univ _
      _ ≤ _ := sum_le_sum fun i _ => few i
  · intro full
    let B i := finBasis K (T.eigenspace (lam i))
    have independent := together T h.injective B
    let e : Fin (finrank K V) ≃ Σ i, Fin (finrank K (T.eigenspace (lam i))) :=
      (Fintype.equivFinOfCardEq (by simpa using full)).symm
    refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ (independent.comp e e.injective) (by simp),
      fun j => ⟨lam (e j).1, ?_⟩⟩
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank', Function.comp_apply]
    exact ⟨(B _ _).2, fun zero => (B (e j).1).ne_zero (e j).2 (Subtype.ext zero)⟩

/-- `p` is a product of factors `t - μ` with `μ` in `K`. -/
def LinearProduct (p : K[X]) : Prop := ∃ s : Multiset K, p = (s.map fun μ => X - C μ).prod

/-- Step 4: the powers of the different factors divide the characteristic polynomial. -/
theorem powers_dvd [FiniteDimensional K V] (T : End K V) {k : ℕ} {lam : Fin k → K}
    (inj : Function.Injective lam) :
    ∏ i, (X - C (lam i)) ^ T.charpoly.rootMultiplicity (lam i) ∣ T.charpoly :=
  Finset.prod_dvd_of_coprime
    (fun _ _ _ _ hij => (pairwise_coprime_X_sub_C inj hij).pow)
    fun _ _ => pow_rootMultiplicity_dvd _ _

theorem degree_powers {k : ℕ} (lam : Fin k → K) (m : Fin k → ℕ) :
    (∏ i, (X - C (lam i)) ^ m i).natDegree = ∑ i, m i := by
  rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _]
  simp

/-- Step 4: the second inequality. -/
theorem multiplicities_le [FiniteDimensional K V] (T : End K V) {k : ℕ} {lam : Fin k → K}
    (inj : Function.Injective lam) :
    ∑ i, T.charpoly.rootMultiplicity (lam i) ≤ finrank K V := by
  rw [← degree_powers lam, ← T.charpoly_natDegree]
  exact natDegree_le_of_dvd (powers_dvd T inj) T.charpoly_monic.ne_zero

/-- Step 4: when the second inequality is an equality. -/
theorem multiplicities_eq [FiniteDimensional K V] (T : End K V) {k : ℕ} {lam : Fin k → K}
    (h : Lists T lam) :
    ∑ i, T.charpoly.rootMultiplicity (lam i) = finrank K V ↔ LinearProduct T.charpoly := by
  classical
  have monic : (∏ i, (X - C (lam i)) ^ T.charpoly.rootMultiplicity (lam i)).Monic :=
    monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow _
  have same : ∑ i, T.charpoly.rootMultiplicity (lam i) = finrank K V ↔
      T.charpoly = ∏ i, (X - C (lam i)) ^ T.charpoly.rootMultiplicity (lam i) := by
    constructor
    · intro sum
      refine eq_of_monic_of_dvd_of_natDegree_le monic T.charpoly_monic (powers_dvd T h.injective) ?_
      rw [degree_powers, sum, T.charpoly_natDegree]
    · intro eq
      rw [← degree_powers lam, ← eq, T.charpoly_natDegree]
  rw [same]
  constructor
  · intro eq
    refine ⟨∑ i, Multiset.replicate (T.charpoly.rootMultiplicity (lam i)) (lam i), ?_⟩
    conv_lhs => rw [eq]
    have collect : ∀ t : Finset (Fin k), ((∑ i ∈ t, Multiset.replicate
        (T.charpoly.rootMultiplicity (lam i)) (lam i)).map fun μ => X - C μ).prod =
        ∏ i ∈ t, (X - C (lam i)) ^ T.charpoly.rootMultiplicity (lam i) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [sum_insert ha, prod_insert ha, Multiset.map_add, Multiset.prod_add,
          ih, Multiset.map_replicate, Multiset.prod_replicate]
    exact (collect univ).symm
  · rintro ⟨s, hs⟩
    have roots : T.charpoly.roots = s := by rw [hs, roots_multiset_prod_X_sub_C]
    -- every factor belongs to an eigenvalue
    have mem : ∀ μ ∈ s, μ ∈ univ.image lam := by
      intro μ hμ
      have root : T.charpoly.IsRoot μ := isRoot_of_mem_roots (roots ▸ hμ)
      simpa using (h.all μ).mp ((End.hasEigenvalue_iff_isRoot_charpoly T μ).mpr root)
    have collected : (s.map fun μ => X - C μ).prod = ∏ μ ∈ univ.image lam, (X - C μ) ^ s.count μ := by
      rw [Finset.prod_multiset_map_count]
      refine prod_subset (fun μ hμ => mem μ (Multiset.mem_toFinset.mp hμ)) fun μ _ hμ => ?_
      rw [Multiset.count_eq_zero_of_notMem fun h => hμ (Multiset.mem_toFinset.mpr h), pow_zero]
    conv_lhs => rw [hs, collected, prod_image fun i _ j _ hij => h.injective hij]
    exact prod_congr rfl fun i _ => by rw [← roots, count_roots]

/-- Step 4. -/
theorem dimensions_eq [FiniteDimensional K V] (T : End K V) {k : ℕ} {lam : Fin k → K}
    (h : Lists T lam) :
    ∑ i, finrank K (T.eigenspace (lam i)) = finrank K V ↔ LinearProduct T.charpoly ∧
      ∀ i, finrank K (T.eigenspace (lam i)) = T.charpoly.rootMultiplicity (lam i) := by
  have first : ∀ i ∈ univ, finrank K (T.eigenspace (lam i)) ≤ T.charpoly.rootMultiplicity (lam i) :=
    fun i _ => (compare T ((h.all _).mpr ⟨i, rfl⟩)).2
  have second := multiplicities_le T h.injective
  rw [← multiplicities_eq T h]
  constructor
  · intro sum
    have middle := le_antisymm second (sum ▸ sum_le_sum first)
    exact ⟨middle, fun i => (sum_eq_sum_iff_of_le first).mp (sum.trans middle.symm) i (mem_univ i)⟩
  · rintro ⟨sum, each⟩
    rw [← sum]
    exact sum_congr rfl fun i _ => each i

/-- Step 5. -/
theorem distinct [FiniteDimensional K V] (T : End K V) {lam : Fin (finrank K V) → K}
    (h : Lists T lam) : HasEigenbasis T := by
  refine (basis_iff T h).mpr (le_antisymm (sum_le T h.injective) ?_)
  calc finrank K V = ∑ _i : Fin (finrank K V), 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => (compare T ((h.all _).mpr ⟨i, rfl⟩)).1

/-- lin.invariant.multiplicity.proof. The conclusions are (a), (b) with its count, (c) and (d);
the last one takes any `n` different eigenvalues. -/
theorem multiplicity [FiniteDimensional K V] (T : End K V) {k : ℕ} (lam : Fin k → K)
    (h : Lists T lam) :
    (∀ i, 1 ≤ finrank K (T.eigenspace (lam i)) ∧
      finrank K (T.eigenspace (lam i)) ≤ T.charpoly.rootMultiplicity (lam i)) ∧
    (∀ (ι : Fin k → Type*) (B : ∀ i, Basis (ι i) K (T.eigenspace (lam i))),
      LinearIndependent K fun p : Σ i, ι i => (B p.1 p.2 : V)) ∧
    ∑ i, finrank K (T.eigenspace (lam i)) ≤ finrank K V ∧
    [HasEigenbasis T,
      ∑ i, finrank K (T.eigenspace (lam i)) = finrank K V,
      LinearProduct T.charpoly ∧
        ∀ i, finrank K (T.eigenspace (lam i)) = T.charpoly.rootMultiplicity (lam i)].TFAE ∧
    ((∃ μ : Fin (finrank K V) → K, Function.Injective μ ∧ ∀ i, T.HasEigenvalue (μ i)) →
      HasEigenbasis T) := by
  refine ⟨fun i => compare T ((h.all _).mpr ⟨i, rfl⟩), fun ι B => ?_, sum_le T h.injective, ?_, ?_⟩
  · have := fun i => FiniteDimensional.fintypeBasisIndex (B i)
    exact together T h.injective B
  · tfae_have 1 ↔ 2 := basis_iff T h
    tfae_have 2 ↔ 3 := dimensions_eq T h
    tfae_finish
  · rintro ⟨μ, inj, eigen⟩
    -- there are no others, since the `n` eigenspaces have dimension at least one
    refine distinct T ⟨inj, fun ν => ⟨fun hν => ?_, fun ⟨i, hi⟩ => hi ▸ eigen i⟩⟩
    by_contra none
    push Not at none
    have more := sum_le T (Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => none i hi, inj⟩)
    have low : ∑ _i : Fin (finrank K V + 1), 1 ≤ ∑ i, finrank K (T.eigenspace
        ((Fin.cons ν μ : Fin (finrank K V + 1) → K) i)) := by
      refine sum_le_sum fun i _ => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (compare T hν).1
      · exact (compare T (eigen j)).1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at low
    omega

end Arche.Lessons.First.L2Invariant.Multiplicity
