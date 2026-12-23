import Arche.Lessons.Transcendental.Basis
import Arche.Lessons.Galois.Artin
import Arche.Lessons.Permutations.Cayley

/-! The field of symmetric rational functions. The first part works in any field `M = K(x₁,…,x_n)`;
the last part is about the fraction field of the polynomial ring. -/

namespace Arche.Lessons.Transcendental.SymmetricFunctions
open Polynomial IntermediateField Module

section
variable {K M : Type*} [Field K] [Field M] [Algebra K M] {n : ℕ} (x : Fin n → M)

/-- The elementary symmetric function `s_{i+1}` of the elements `x_j`. -/
noncomputable def s (K : Type*) {M : Type*} [Field K] [Field M] [Algebra K M] {n : ℕ}
    (x : Fin n → M) (i : Fin n) : M := MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K (i + 1))

/-- `F = K(s₁,…,s_n)`. -/
noncomputable abbrev F (K : Type*) {M : Type*} [Field K] [Field M] [Algebra K M] {n : ℕ}
    (x : Fin n → M) : IntermediateField K M := adjoin K (Set.range (s K x))

/-- Step 1: `∏ (T - x_i)` has the coefficients `± s_j`, so it is a polynomial over `F`. -/
lemma exists_poly : ∃ f : (F K x)[X], f.map (algebraMap (F K x) M) = ∏ i, (X - C (x i)) := by
  refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun k => ?_)
  have hprod : ∏ i, (X - C (x i)) =
      ((Finset.univ.val.map x).map fun t => X - C t).prod := by
    rw [Multiset.map_map]; rfl
  have hcard : Multiset.card (Finset.univ.val.map x) = n := by simp
  rcases lt_or_ge n k with hk | hk
  · refine ⟨0, ?_⟩
    rw [map_zero, coeff_eq_zero_of_natDegree_lt]
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simpa using hk
  · rw [hprod, Multiset.prod_X_sub_C_coeff _ (hk.trans hcard.ge), hcard,
      ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) K]
    have hmem : MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) K (n - k)) ∈ F K x := by
      rcases Nat.eq_zero_or_pos (n - k) with h0 | h0
      · rw [h0, MvPolynomial.esymm_zero, map_one]; exact one_mem _
      · refine subset_adjoin _ _ ⟨⟨n - k - 1, by omega⟩, ?_⟩
        rw [s]; congr 2; exact Nat.sub_add_cancel h0
    exact ⟨⟨_, mul_mem (pow_mem (neg_mem (one_mem _)) _) hmem⟩, rfl⟩

/-- Step 1: if `E` contains `x_j` for `j ∈ S`, then `f / ∏_{j ∈ S} (T - x_j)` has coefficients in
`E`, and so another `x_i` has degree at most `n - |S|` over `E`. -/
lemma degree_step {E : Type*} [Field E] [Algebra E M] (f : E[X])
    (hf : f.map (algebraMap E M) = ∏ i, (X - C (x i))) (S : Finset (Fin n))
    (hS : ∀ j ∈ S, x j ∈ (algebraMap E M).range) {i : Fin n} (hi : i ∉ S) :
    IsIntegral E (x i) ∧ finrank E E⟮x i⟯ ≤ n - S.card := by
  classical
  have hS' : ∀ j, ∃ z : E, j ∈ S → algebraMap E M z = x j := fun j => by
    by_cases h : j ∈ S
    · obtain ⟨z, hz⟩ := hS j h; exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz using hS'
  have mon : (∏ j ∈ S, (X - C (z j))).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hq : (∏ j ∈ S, (X - C (z j))).map (algebraMap E M) = ∏ j ∈ S, (X - C (x j)) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Polynomial.map_sub, map_X, map_C, hz j hj]
  set g := f /ₘ ∏ j ∈ S, (X - C (z j))
  have hg : g.map (algebraMap E M) = ∏ j ∈ Sᶜ, (X - C (x j)) := by
    rw [map_divByMonic _ mon, hf, hq, ← Finset.prod_mul_prod_compl S, mul_divByMonic_cancel_left]
    exact monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have gmon : g.Monic := by
    refine monic_of_injective (algebraMap E M).injective ?_
    rw [hg]; exact monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have gdeg : g.natDegree = n - S.card := by
    rw [← natDegree_map (algebraMap E M), hg,
      natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp [Finset.card_compl]
  have hroot : aeval (x i) g = 0 := by
    rw [← eval_map_algebraMap, hg, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (by simp)
  have int : IsIntegral E (x i) := ⟨g, gmon, hroot⟩
  refine ⟨int, ?_⟩
  rw [adjoin.finrank int, ← gdeg]
  exact natDegree_le_of_dvd (minpoly.dvd E _ hroot) gmon.ne_zero

/-- The degrees of two steps multiply. -/
lemma tower_mul {F M : Type*} [Field F] [Field M] [Algebra F M] (E : IntermediateField F M) (c : M)
    (h : FiniteDimensional F E) (hc : IsIntegral E c) :
    FiniteDimensional F E⟮c⟯ ∧ finrank F E⟮c⟯ = finrank F E * finrank E E⟮c⟯ := by
  have := adjoin.finiteDimensional hc
  have : Module.Free E E⟮c⟯ := Module.Free.of_divisionRing E E⟮c⟯
  exact ⟨Module.Finite.trans E E⟮c⟯, (finrank_mul_finrank F E E⟮c⟯).symm⟩

/-- Step 1: `[F(x_j : j < i) : F] ≤ n (n-1) ⋯ (n-i+1)`. -/
lemma tower {F : IntermediateField K M} (f : F[X])
    (hf : f.map (algebraMap F M) = ∏ i, (X - C (x i))) (i : ℕ) (hi : i ≤ n) :
    FiniteDimensional F (adjoin F (x '' {j | j.val < i})) ∧
      finrank F (adjoin F (x '' {j | j.val < i})) ≤ n.descFactorial i := by
  classical
  induction i with
  | zero =>
    have : x '' {j | j.val < 0} = ∅ := by simp
    rw [this, adjoin_empty]
    exact ⟨inferInstance, by rw [IntermediateField.finrank_bot, Nat.descFactorial_zero]⟩
  | succ i ih =>
    obtain ⟨fd, ih⟩ := ih (Nat.le_of_succ_le hi)
    set E := adjoin F (x '' {j | j.val < i}) with hE
    obtain ⟨int, hstep⟩ := degree_step x (E := E) (f.map (algebraMap F E))
      (by rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hf])
      (Finset.univ.filter fun j : Fin n => j.val < i)
      (fun j hj => ⟨⟨x j, subset_adjoin _ _ ⟨j, by simpa using hj, rfl⟩⟩, rfl⟩)
      (i := ⟨i, hi⟩) (by simp)
    have hc : (Finset.univ.filter fun j : Fin n => j.val < i).card = i := by
      rw [Fin.card_filter_val_lt]; omega
    rw [hc] at hstep
    have e : adjoin F (x '' {j | j.val < i + 1}) = (E⟮x ⟨i, hi⟩⟯).restrictScalars F := by
      rw [hE, adjoin_adjoin_left, ← Set.image_singleton, ← Set.image_union]
      congr 2
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [e]
    obtain ⟨fd', mul⟩ := tower_mul E (x ⟨i, hi⟩) fd int
    refine ⟨fd', ?_⟩
    rw [Nat.descFactorial_succ, mul_comm]
    exact mul.trans_le (Nat.mul_le_mul ih hstep)

variable (hx : adjoin K (Set.range x) = ⊤)

include hx in
/-- Step 1: `[M : F] ≤ n!`. -/
theorem degree_le : FiniteDimensional (F K x) M ∧ finrank (F K x) M ≤ n.factorial := by
  obtain ⟨f, hf⟩ := exists_poly (K := K) x
  have h := tower x f hf n le_rfl
  have e : adjoin (F K x) (x '' {j | j.val < n}) = ⊤ := by
    have : x '' {j | j.val < n} = Set.range x := by
      rw [← Set.image_univ]; congr 1; ext j; simp
    rw [this, ← restrictScalars_eq_top_iff (K := K), restrictScalars_adjoin, eq_top_iff, ← hx]
    exact adjoin.mono _ _ _ Set.subset_union_right
  rw [e, Nat.descFactorial_self, finrank_top'] at h
  have := h.1
  exact ⟨Module.Finite.equiv (topEquiv (F := F K x) (E := M)).toLinearEquiv, h.2⟩

/-- Artin's theorem, in the form that is used: a finite group `H` of automorphisms of `M` is the
Galois group of `M` over its fixed field. -/
theorem artin (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    FiniteDimensional (fixedField H) M ∧ finrank (fixedField H) M = Nat.card H ∧
      IsGalois (fixedField H) M ∧
      ∃ e : H ≃* (M ≃ₐ[fixedField H] M), ∀ (h : H) (z : M), e h z = (h : M ≃ₐ[K] M) z := by
  have := Fintype.ofFinite H
  obtain ⟨fd, deg, bij⟩ := Galois.Artin.orbits H M
  have fd : FiniteDimensional (fixedField H) M := fd
  have deg : finrank (fixedField H) M = Nat.card H := by rw [Nat.card_eq_fintype_card]; exact deg
  let e : H ≃* (M ≃ₐ[fixedField H] M) := MulEquiv.ofBijective _ bij
  exact ⟨fd, deg, IsGalois.of_card_aut_eq_finrank _ _ ((Nat.card_congr e.toEquiv).symm.trans deg.symm),
    e, fun _ _ => rfl⟩

variable (hind : AlgebraicIndependent K x) (φ : Equiv.Perm (Fin n) →* (M ≃ₐ[K] M))
  (hφ : ∀ σ i, φ σ (x i) = x (σ i))

include hind hφ in
/-- Step 2: different permutations give different automorphisms, as the variables are distinct. -/
lemma action_injective : Function.Injective φ := by
  intro σ τ h
  refine Equiv.ext fun i => hind.injective ?_
  rw [← hφ, ← hφ, h]

include hφ in
/-- The symmetric functions lie in the fixed field. -/
lemma le_fixed : F K x ≤ fixedField φ.range := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i, rfl⟩
  rintro ⟨_, σ, rfl⟩
  change φ σ (s K x i) = s K x i
  have h1 : φ σ (s K x i) = MvPolynomial.aeval (fun j => x (σ j))
      (MvPolynomial.esymm (Fin n) K (i + 1)) := by
    have h := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) x ((φ σ : M ≃ₐ[K] M) : M →ₐ[K] M))
      (MvPolynomial.esymm (Fin n) K (i + 1))
    exact h.trans (congrArg (fun y : Fin n → M => MvPolynomial.aeval y
      (MvPolynomial.esymm (Fin n) K (i + 1))) (funext (hφ σ)))
  rw [h1, s]
  conv_rhs => rw [← MvPolynomial.rename_esymm (Fin n) K (i + 1) σ, MvPolynomial.aeval_rename]
  rfl

include hx hind hφ in
/-- Step 2: parts (a) and (b). -/
theorem fixed_field : fixedField φ.range = F K x ∧ IsGalois (F K x) M ∧
    finrank (F K x) M = n.factorial ∧
    ∃ e : Equiv.Perm (Fin n) ≃* (M ≃ₐ[F K x] M), ∀ σ z, e σ z = φ σ z := by
  have inj := action_injective x hind φ hφ
  let r : Equiv.Perm (Fin n) ≃* φ.range := MonoidHom.ofInjective inj
  have : Finite φ.range := Finite.of_equiv _ r.toEquiv
  obtain ⟨fd, deg, gal, e, he⟩ := artin φ.range
  have hcard : Nat.card φ.range = n.factorial := by
    rw [← Nat.card_congr r.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨fdF, hle⟩ := degree_le x hx
  have eq : F K x = fixedField φ.range := by
    refine eq_of_le_of_finrank_le' (le_fixed x φ hφ) ?_
    rw [deg, hcard]; exact hle
  rw [eq]
  exact ⟨rfl, gal, deg.trans hcard, r.trans e, fun σ z => he (r σ) z⟩

include hx hind in
/-- Step 3: part (c). A subset of `{s₁,…,s_n}` is a transcendence basis, and it has `n` elements. -/
theorem independent : AlgebraicIndependent K (s K x) := by
  have fd := (degree_le x hx).1
  have hxB : IsTranscendenceBasis K ((↑) : Set.range x → M) :=
    Basis.isBasis_iff.mpr ⟨hind.to_subtype_range, fun z => by
      rw [hx]; exact isAlgebraic_algebraMap (⟨z, mem_top⟩ : (⊤ : IntermediateField K M))⟩
  obtain ⟨B, -, hBT, hB⟩ := Basis.exists_basis (Set.empty_subset (Set.range (s K x)))
    ((algebraicIndependent_empty_iff K M).mpr (algebraMap K M).injective)
    fun z => Algebra.IsAlgebraic.isAlgebraic (R := F K x) z
  have hcard : B.ncard = n := by
    have h : Nat.card B = Nat.card (Set.range x) := congrArg Cardinal.toNat (Basis.card_eq hB hxB)
    rw [← Nat.card_coe_set_eq, h, Nat.card_range_of_injective hind.injective, Nat.card_fin]
  have hfin : (Set.range (s K x)).Finite := Set.finite_range _
  have hTn : (Set.range (s K x)).ncard ≤ n := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_fin]
  have hBe : B = Set.range (s K x) := Set.eq_of_subset_of_ncard_le hBT (hTn.trans hcard.ge) hfin
  have hsinj : Function.Injective (s K x) := by
    rw [← Set.injOn_univ]
    refine Set.injOn_of_ncard_image_eq ?_ Set.finite_univ
    rw [Set.image_univ, ← hBe, hcard, Set.ncard_univ, Nat.card_fin]
  subst hBe
  exact (algebraicIndependent_subtype_range hsinj).mp hB.1

end

section
variable (K : Type*) [Field K] (n : ℕ)

/-- `M = K(x₁,…,x_n)`. -/
abbrev Rat := FractionRing (MvPolynomial (Fin n) K)

/-- The action of `S_n` on `K(x₁,…,x_n)` that permutes the variables. -/
noncomputable def act : Equiv.Perm (Fin n) →* (Rat K n ≃ₐ[K] Rat K n) :=
  (IsFractionRing.fieldEquivOfAlgEquivHom K (Rat K n)).comp
    { toFun := fun σ => MvPolynomial.renameEquiv K σ
      map_one' := MvPolynomial.renameEquiv_refl K
      map_mul' := fun σ τ => (MvPolynomial.renameEquiv_trans K τ σ).symm }

/-- The action on polynomials is the renaming of the variables. -/
lemma act_algebraMap (σ : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) K) :
    act K n σ (algebraMap _ (Rat K n) f) = algebraMap _ (Rat K n) (MvPolynomial.rename σ f) :=
  IsFractionRing.fieldEquivOfAlgEquiv_algebraMap K (Rat K n) (Rat K n)
    (MvPolynomial.renameEquiv K σ) f

/-- The variable `x_i` in `K(x₁,…,x_n)`. -/
noncomputable def var (i : Fin n) : Rat K n :=
  algebraMap (MvPolynomial (Fin n) K) (Rat K n) (MvPolynomial.X i)

lemma aeval_var (f : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (var K n) f = algebraMap _ (Rat K n) f := by
  have : MvPolynomial.aeval (var K n) =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (Rat K n) :=
    MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.aeval_X]; rfl
  rw [this]; rfl

lemma var_independent : AlgebraicIndependent K (var K n) := by
  intro f g h
  have h : MvPolynomial.aeval (var K n) f = MvPolynomial.aeval (var K n) g := h
  rw [aeval_var, aeval_var] at h
  exact IsFractionRing.injective _ _ h

lemma adjoin_var : adjoin K (Set.range (var K n)) = ⊤ := by
  have hpoly (f : MvPolynomial (Fin n) K) :
      algebraMap _ (Rat K n) f ∈ adjoin K (Set.range (var K n)) := by
    rw [← aeval_var]
    refine algebra_adjoin_le_adjoin K _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨f, g, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) z
  exact div_mem (hpoly f) (hpoly g)

/-- The elementary symmetric polynomial `s_{i+1}` in `K(x₁,…,x_n)`. -/
noncomputable def symm (i : Fin n) : Rat K n :=
  algebraMap (MvPolynomial (Fin n) K) (Rat K n) (MvPolynomial.esymm (Fin n) K (i + 1))

/-- Step 4: by Cayley a finite group is a subgroup of `S_n`, and so it acts on `K(x₁,…,x_n)`. -/
theorem every_group_over (K : Type) [Field K] (G : Type*) [Group G] [Finite G] :
    ∃ (E M : Type) (_ : Field E) (_ : Field M) (_ : Algebra E M),
      FiniteDimensional E M ∧ IsGalois E M ∧ Nonempty (G ≃* (M ≃ₐ[E] M)) := by
  obtain ⟨H, ⟨g⟩⟩ := (Permutations.Cayley.left_multiplication G).2.2.2 _ inferInstance rfl
  have inj : Function.Injective (act K (Nat.card G)) :=
    action_injective (var K _) (var_independent K _) (act K _) fun σ i => by
      rw [var, act_algebraMap, MvPolynomial.rename_X]; rfl
  let r : H ≃* H.map (act K (Nat.card G)) := H.equivMapOfInjective _ inj
  have : Finite (H.map (act K (Nat.card G))) := Finite.of_equiv _ r.toEquiv
  obtain ⟨fd, -, gal, e, -⟩ := artin (H.map (act K (Nat.card G)))
  exact ⟨fixedField (H.map (act K (Nat.card G))), Rat K (Nat.card G), inferInstance, inferInstance,
    inferInstance, fd, gal, ⟨(g.trans r).trans e⟩⟩

/-- Step 4: part (d), with `K = ℚ`. -/
theorem every_group (G : Type*) [Group G] [Finite G] :
    ∃ (E M : Type) (_ : Field E) (_ : Field M) (_ : Algebra E M),
      FiniteDimensional E M ∧ IsGalois E M ∧ Nonempty (G ≃* (M ≃ₐ[E] M)) :=
  every_group_over ℚ G

/-- `fld.transcendental.symmetric.proof`. Let `S_n` act on `M = K(x₁,…,x_n)` by permuting the
variables. (a) The fixed field is `K(s₁,…,s_n)`. (b) `M/K(s₁,…,s_n)` is a Galois extension of the
degree `n!` with the group `S_n`, acting as above. (c) `s₁,…,s_n` are algebraically independent.
(d) Every finite group is the Galois group of some finite Galois extension of fields. -/
theorem symmetric :
    (∀ σ i, act K n σ (var K n i) = var K n (σ i)) ∧
    (∀ z : Rat K n, z ∈ adjoin K (Set.range (symm K n)) ↔ ∀ σ, act K n σ z = z) ∧
    (IsGalois (adjoin K (Set.range (symm K n))) (Rat K n) ∧
      finrank (adjoin K (Set.range (symm K n))) (Rat K n) = n.factorial ∧
      ∃ e : Equiv.Perm (Fin n) ≃* (Rat K n ≃ₐ[adjoin K (Set.range (symm K n))] Rat K n),
        ∀ σ z, e σ z = act K n σ z) ∧
    AlgebraicIndependent K (symm K n) ∧
    (∀ (G : Type*) [Group G] [Finite G],
      ∃ (E M : Type) (_ : Field E) (_ : Field M) (_ : Algebra E M),
        FiniteDimensional E M ∧ IsGalois E M ∧ Nonempty (G ≃* (M ≃ₐ[E] M))) := by
  have hs : symm K n = s K (var K n) := funext fun i => (aeval_var K n _).symm
  have hact : ∀ σ i, act K n σ (var K n i) = var K n (σ i) := fun σ i => by
    rw [var, act_algebraMap, MvPolynomial.rename_X]; rfl
  obtain ⟨h1, h2⟩ := fixed_field (var K n) (adjoin_var K n) (var_independent K n) (act K n) hact
  rw [hs]
  refine ⟨hact, fun z => ?_, h2, independent _ (adjoin_var K n) (var_independent K n),
    fun G _ _ => every_group G⟩
  change z ∈ F K (var K n) ↔ _
  rw [← h1]
  exact ⟨fun h σ => h ⟨_, σ, rfl⟩, fun h => by rintro ⟨_, σ, rfl⟩; exact h σ⟩

end
end Arche.Lessons.Transcendental.SymmetricFunctions
