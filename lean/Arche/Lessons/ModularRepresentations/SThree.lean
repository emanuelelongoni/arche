import Arche.Lessons.ModularRepresentations.SThreeModules

/-! The symmetric group on three letters in characteristic 3: simple modules, decomposition matrix,
Cartan matrix, and the dimensions of the projective covers. -/

namespace Arche.Lessons.ModularRepresentations.SThree

open Module IsLocalRing MonoidAlgebra Shared ProjectiveHead ProjectiveMaps Projective
  ProjectiveCharactersLift BrauerCharactersLift BrauerCharactersBasic DecompositionTraces
  Decomposition SThreeModules
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
universe u v w

/-! ### Step 1 -/

/-- The 3-regular elements are `1` and the transpositions. -/
theorem regular_cases (g : G) (hg : ¬ 3 ∣ orderOf g) : g = 1 ∨ IsConj g (Equiv.swap 0 1) := by
  have all : ∀ g : G, g = 1 ∨ (∃ c : G, c * g * c⁻¹ = Equiv.swap 0 1) ∨ g ^ 3 = 1 ∧ g ≠ 1 := by decide
  rcases all g with h | ⟨c, h⟩ | ⟨h, h1⟩
  · exact Or.inl h
  · exact Or.inr (isConj_iff.mpr ⟨c, h⟩)
  · exact absurd (dvd_of_eq (orderOf_eq_prime h h1).symm) hg

/-- They form at most two classes. -/
theorem card_classes : Nat.card (RegularClasses 3 G) ≤ 2 := by
  have r0 : ¬ 3 ∣ orderOf (1 : G) := by rw [orderOf_one]; decide
  have r1 : ¬ 3 ∣ orderOf (Equiv.swap 0 1 : G) := by
    rw [orderOf_eq_prime (p := 2) (by decide) (by decide)]; decide
  let f : Fin 2 → RegularClasses 3 G
    | 0 => ⟨ConjClasses.mk 1, 1, rfl, r0⟩
    | 1 => ⟨ConjClasses.mk (Equiv.swap 0 1), _, rfl, r1⟩
  have sur : Function.Surjective f := by
    rintro ⟨_, g, rfl, hg⟩
    rcases regular_cases g hg with rfl | h
    · exact ⟨0, rfl⟩
    · exact ⟨1, Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr h.symm)⟩
  simpa using Nat.card_le_card_of_surjective f sur

section CharThree
variable (K : Type u) [Field K] [IsAlgClosed K] [CharP K 3]

/-- The trivial module and the sign, over `K`. -/
abbrev S (j : Fin 2) := Mod K j.castSucc

/-- Step 1. These are all the simple modules. -/
theorem list_three : IsSimpleList K[G] (S K) := by
  obtain ⟨⟨T, _, _, hT⟩, -⟩ := Simple.brauer.{_, _, 0} 3 K G
  have ne : (1 : K) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : K) = 0 := by push_cast; linear_combination h
    exact absurd ((CharP.cast_eq_zero_iff K 3 2).mp h2) (by decide)
  have v0 : val 0 (Equiv.swap 0 1) = 1 := by decide
  have v1 : val 1 (Equiv.swap 0 1) = -1 := by decide
  refine list_of_card hT (simple_line K) (fun i j h => ?_) fun f hf _ => ?_
  · fin_cases i <;> fin_cases j
    · rfl
    · refine absurd h (distinct_of_val K (i := 0) (j := 1) (Equiv.swap 0 1) ?_)
      rw [v0, v1]; push_cast; exact ne
    · refine absurd h (distinct_of_val K (i := 1) (j := 0) (Equiv.swap 0 1) ?_)
      rw [v0, v1]; push_cast; exact ne.symm
    · rfl
  · have h2 := Fintype.card_le_of_injective f hf
    have h3 := card_classes
    simp only [Fintype.card_fin] at h2
    exact ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf, by simp only [Fintype.card_fin]; omega⟩).2

end CharThree

/-! ### The irreducible representations in characteristic 0 -/
section CharZero
variable (F : Type u) [Field F] [IsAlgClosed F] [CharZero F]

/-- The sum of the squares of the degrees is 6. -/
theorem sum_squares {n : ℕ} {T : Fin n → Type v} [∀ i, AddCommGroup (T i)] [∀ i, Module F (T i)]
    [∀ i, Module F[G] (T i)] [∀ i, IsScalarTower F F[G] (T i)] [∀ i, FiniteDimensional F (T i)]
    (hT : IsSimpleList F[G] T) : ∑ i, finrank F (T i) * finrank F (T i) = 6 := by
  obtain ⟨m, hm, ⟨e⟩⟩ := decompose F F[G] hT
  have hm' (i) : m i = finrank F (T i) := by
    rw [← hm, homDim_symm]
    exact (LinearEquiv.finrank_eq
      { toFun := fun x => LinearMap.toSpanSingleton F[G] (T i) x
        invFun := fun f => f 1
        map_add' := fun x y => LinearMap.ext_ring (by simp)
        map_smul' := fun c x => LinearMap.ext_ring (by simp)
        left_inv := fun x => by simp
        right_inv := fun f => LinearMap.ext_ring (by simp) }).symm
  have h := (e.restrictScalars F).finrank_eq
  rw [finrank_pi_fintype] at h
  have six : finrank F F[G] = 6 := by
    rw [(coeffLinearEquiv F).finrank_eq, finrank_finsupp_self]; rfl
  rw [← six, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm', smul_eq_mul]

/-- The representations with the characters `1`, the sign and `χ` are all irreducible ones. -/
theorem list_zero : IsSimpleList F[G] (Mod F) := by
  obtain ⟨n, T, _, _, _, _, hT⟩ := exists_list F F[G]
  have := hT.simple
  have fin (i) : FiniteDimensional F (T i) := finite_of_simple F (A := F[G])
  have cast {a b : ℤ} (h : a ≠ b) : (a : F) ≠ b := fun e => h (Int.cast_injective e)
  refine list_of_card hT (fun i => ?_) (fun i j h => ?_) fun f hf iso k => ?_
  · fin_cases i
    · exact simple_line F 0
    · exact simple_line F 1
    · exact simple_two F
  · by_contra hij
    have : ∀ i j : Fin 3, i ≠ j → ∃ g : G, val i g ≠ val j g := by decide
    obtain ⟨g, hg⟩ := this i j hij
    exact distinct_of_val F g (cast hg) h
  · by_contra! hk
    have d (i) : finrank F (T (f i)) = deg i := by
      obtain ⟨e⟩ := iso i
      rw [(e.restrictScalars F).finrank_eq, finrank_mod]
    have h1 := sum_squares F hT
    have h2 : ∑ i ∈ insert k (Finset.univ.image f), finrank F (T i) * finrank F (T i) ≤ 6 := by
      rw [← h1]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert (by simpa using hk), Finset.sum_image fun a _ b _ h => hf h] at h2
    simp only [d] at h2
    have h3 : ∑ i : Fin 3, deg i * deg i = 6 := by decide
    have : Nontrivial (T k) := IsSimpleModule.nontrivial F[G] _
    have h4 : 0 < finrank F (T k) := finrank_pos
    have := Nat.mul_pos h4 h4
    omega

end CharZero

/-! ### Steps 2 and 3 -/

/-- The decomposition matrix. -/
def D : Matrix (Fin 3) (Fin 2) ℕ := !![1, 0; 0, 1; 1, 1]

/-- The Cartan matrix. -/
def C : Matrix (Fin 2) (Fin 2) ℕ := !![2, 1; 1, 2]

section Matrices
variable {O : Type*} {K : Type u} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
  [Field K] [IsAlgClosed K] [CharP K 3] {res : O →+* K} (hres : Function.Surjective res)
  {F : Type*} [Field F] [IsAlgClosed F] [Algebra O F] (hF : Function.Injective (algebraMap O F))
  {P : Fin 2 → Type*} [∀ i, AddCommGroup (P i)]
  [∀ i, Module K[G] (P i)] [∀ i, Module K (P i)] [∀ i, IsScalarTower K K[G] (P i)]
  [∀ i, FiniteDimensional K (P i)] (hP : ∀ i, IsCover K[G] (P i) (S K i))
  {Q : Fin 2 → Type*} [∀ i, AddCommGroup (Q i)]
  [∀ i, Module O[G] (Q i)] [∀ i, Module O (Q i)] [∀ i, IsScalarTower O O[G] (Q i)]
  [∀ i, Module.Finite O[G] (Q i)] [∀ i, Module.Projective O[G] (Q i)]
  {π : ∀ i, Q i →ₛₗ[res] P i} (hπ : ∀ i, IsReduction G (π i))

include hres in
/-- The Brauer characters `φ₁, φ₂`: the values `1, 1` and `1, -1`. -/
theorem phi_line (j : Fin 2) (g : G) : phi 3 res (S K j) g = (val j.castSucc g : O) := by
  have h1 : finrank K (S K j) = 1 := by rw [finrank_mod]; fin_cases j <;> rfl
  have sq : ∀ (j : Fin 2) (g : G), val j.castSucc g ^ 2 = 1 := by decide
  rw [phi, br_basis 3 (finBasisOfFinrankEq K (S K j) h1)
    (μ := fun _ => (val j.castSucc g : K)) fun i => act_line K j g _]
  have := tau_unique 3 hres (m := 2) (by decide) (y := (val j.castSucc g : O))
    (by exact_mod_cast congrArg (Int.cast : ℤ → O) (sq j g))
  rw [map_intCast] at this
  simp [this]

include hres hF hP hπ in
/-- Step 2. On the 3-regular elements `χ = φ₁ + φ₂`, so `D` is as given. -/
theorem decomp_three : decomp O G F Q (Mod F) = D := by
  have : CharZero F := charZero_of_injective_algebraMap hF
  have values : ∀ i : Fin 3, ∀ g : G, g = 1 ∨ (∃ c : G, c * g * c⁻¹ = Equiv.swap 0 1) →
      val i g = ∑ j : Fin 2, (D i j : ℤ) * val j.castSucc g := by decide
  have h := (decomposition.{0, 0} 3 hres hF (list_three K) hP hπ (list_zero F)).2.1
    (D.map (Nat.cast : ℕ → F)) fun i g hg => by
      refine (chi_mod F i g).trans ?_
      rw [values i g ((regular_cases g hg).imp_right isConj_iff.mp)]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [phi_line hres, map_intCast]; rfl
  ext i j
  have := congrFun (congrFun h i) j
  exact Nat.cast_injective (R := F) this.symm

include hres hF hP hπ in
/-- Step 3. `C = DᵀD`. -/
theorem cartan_three : cartan K K[G] P = C := by
  have : CharZero F := charZero_of_injective_algebraMap hF
  rw [cartan_eq 3 hres hF hP hπ (list_zero F), decomp_three hres hF hP hπ]
  decide

include hres hP in
/-- The dimension of `P_j` is the sum of the `j`-th column of `C`. -/
theorem finrank_cover (j : Fin 2) : finrank K (P j) = ∑ i, cartan K K[G] P i j := by
  have dim (M : Type _) [AddCommGroup M] [Module K M] [Module K[G] M] [IsScalarTower K K[G] M]
      [FiniteDimensional K M] : phi 3 res M (1 : G) = (finrank K M : O) := by
    rw [phi, br_basis 3 (finBasis K M) (μ := fun _ => 1) fun i => by rw [act_one, one_smul]; rfl,
      tau_one 3 hres]
    simp
  have : IsNoetherian K[G] (P j) := isNoetherian_of_tower K inferInstance
  have : IsArtinian K[G] (P j) := isArtinian_of_tower K inferInstance
  obtain ⟨l, Λ, hΛ⟩ := exists_chain (A := K[G]) (P j)
  have h := phi_occurs 3 (P j) hres (list_three K) hΛ 1
  have := (list_three K).simple
  have := fun i => (hP i).projective
  have one (i : Fin 2) : phi 3 res (S K i) (1 : G) = 1 := by
    rw [phi_line hres]; fin_cases i <;> simp [val, mat_one]
  rw [dim] at h
  simp only [one, mul_one] at h
  have h' : finrank K (P j) = ∑ i, occurs Λ (S K i) := by exact_mod_cast h
  rw [h']
  exact Finset.sum_congr rfl fun i _ => homDim_chain K (isHead_of_equiv (hP i).head.some) hΛ

end Matrices

/-- **x.grp.modular-representations.s-three.solution** — `Mod K 0`, `Mod K 1` are the trivial module
and the sign over `K`, and `Mod F 0`, `Mod F 1`, `Mod F 2` have the characters `1`, `sgn`, `χ`. -/
theorem sThree (K : Type u) [Field K] [IsAlgClosed K] [CharP K 3] :
    -- the simple modules
    IsSimpleList K[G] (fun j : Fin 2 => Mod K j.castSucc) ∧
    (∀ (g : G) (x : Mod K (Fin.castSucc 0)), (single g (1 : K) : K[G]) • x = x) ∧
    (∀ (g : G) (x : Mod K (Fin.castSucc 1)),
      (single g (1 : K) : K[G]) • x = ((Equiv.Perm.sign g : ℤ) : K) • x) ∧
    (∀ j : Fin 2, finrank K (Mod K j.castSucc) = 1) ∧
    -- the Cartan matrix and the dimensions
    (∀ (P : Fin 2 → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module K[G] (P i)]
      [∀ i, Module K (P i)] [∀ i, IsScalarTower K K[G] (P i)] [∀ i, FiniteDimensional K (P i)],
      (∀ i, IsCover K[G] (P i) (Mod K i.castSucc)) →
      cartan K K[G] P = !![2, 1; 1, 2] ∧ ∀ j, finrank K (P j) = 3) ∧
    -- the decomposition matrix
    (∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [IsAdicComplete (maximalIdeal O) O] [CharZero O] (res : O →+* K), Function.Surjective res →
      ∀ (F : Type u) [Field F] [IsAlgClosed F] [Algebra O F], Function.Injective (algebraMap O F) →
      IsSimpleList F[G] (Mod F) ∧
      (∀ g : G, chi F (Mod F 0) g = 1 ∧ chi F (Mod F 1) g = (Equiv.Perm.sign g : ℤ)) ∧
      chi F (Mod F 2) (1 : G) = 2 ∧
      ∀ (P : Fin 2 → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module K[G] (P i)]
        [∀ i, Module K (P i)] [∀ i, IsScalarTower K K[G] (P i)] [∀ i, FiniteDimensional K (P i)]
        (Q : Fin 2 → Type w) [∀ i, AddCommGroup (Q i)] [∀ i, Module O[G] (Q i)]
        [∀ i, Module O (Q i)] [∀ i, IsScalarTower O O[G] (Q i)] [∀ i, Module.Finite O[G] (Q i)]
        [∀ i, Module.Projective O[G] (Q i)] (π : ∀ i, Q i →ₛₗ[res] P i),
        (∀ i, IsCover K[G] (P i) (Mod K i.castSucc)) → (∀ i, IsReduction G (π i)) →
        decomp O G F Q (Mod F) = !![1, 0; 0, 1; 1, 1]) := by
  have w0 : ∀ g : G, val 0 g = 1 := by decide
  have w1 : ∀ g : G, val 1 g = Equiv.Perm.sign g := by decide
  have w2 : val 2 1 = 2 := by decide
  refine ⟨list_three K, fun g x => ?_, fun g x => ?_, fun j => ?_, fun P _ _ _ _ _ hP => ?_,
    fun O _ _ _ _ _ res hres F _ _ _ hF => ?_⟩
  · refine (act_line K 0 g x).trans ?_
    change ((val 0 g : ℤ) : K) • x = x
    rw [w0, Int.cast_one, one_smul]
  · refine (act_line K 1 g x).trans ?_
    change ((val 1 g : ℤ) : K) • x = _
    rw [w1]
  · rw [finrank_mod]; fin_cases j <;> rfl
  · -- `O` is the ring of Witt vectors
    obtain ⟨_, _, _, _, hres⟩ := BrauerCharacters.witt 3 K
    let F := AlgebraicClosure (FractionRing (WittVector 3 K))
    have hF : Function.Injective (algebraMap (WittVector 3 K) F) := by
      rw [IsScalarTower.algebraMap_eq (WittVector 3 K) (FractionRing (WittVector 3 K)) F]
      exact (algebraMap (FractionRing (WittVector 3 K)) F).injective.comp
        (IsFractionRing.injective _ _)
    have := fun i => (hP i).projective
    choose n L π h1 h2 h3 using fun i => exists_lift hres (G := G) (P i)
    have hC := cartan_three hres hF hP h3
    refine ⟨hC, fun j => ?_⟩
    rw [finrank_cover hres hP, hC]
    revert j; decide
  · have : CharZero F := charZero_of_injective_algebraMap hF
    refine ⟨list_zero F, fun g => ⟨?_, ?_⟩, ?_, fun P _ _ _ _ _ Q _ _ _ _ _ _ π hP hπ =>
      decomp_three hres hF hP hπ⟩
    · rw [chi_mod, w0, Int.cast_one]
    · rw [chi_mod, w1]
    · rw [chi_mod, w2]; norm_num

end
end Arche.Lessons.ModularRepresentations.SThree
