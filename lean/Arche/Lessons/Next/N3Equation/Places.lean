import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-! The roots of an integer polynomial in characteristic `p`: the ring `R = ℤ[α₁, …, αₙ]` has
homomorphisms to an algebraically closed field of characteristic `p`, and two of them differ by one
automorphism of `ℚ(α₁, …, αₙ)`. -/

noncomputable section
namespace Arche.Lessons.Next.N3Equation.Places

open Polynomial

variable {ι : Type*} [Fintype ι] {L : Type*} [Field L] [Algebra ℚ L]

/-- `f = ∏ (x - α i)` with different `α i`, and `L = ℚ(α i | i)`. -/
structure IsRootList (f : ℤ[X]) (α : ι → L) : Prop where
  injective : Function.Injective α
  prod : f.map (Int.castRingHom L) = ∏ i, (X - C (α i))
  gen : IntermediateField.adjoin ℚ (Set.range α) = ⊤

/-- The ring `R = ℤ[α₁, …, αₙ]`. -/
abbrev R (α : ι → L) : Subalgebra ℤ L := Algebra.adjoin ℤ (Set.range α)

/-- The element `α i` of `R`. -/
def root (α : ι → L) (i : ι) : R α := ⟨α i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

omit [Fintype ι] [Algebra ℚ L] in
@[simp] lemma coe_root (α : ι → L) (i : ι) : (root α i : L) = α i := rfl

variable {f : ℤ[X]} {α : ι → L}

section Setting

lemma charZero (L : Type*) [Field L] [Algebra ℚ L] : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℚ L).injective

lemma IsRootList.monic (h : IsRootList f α) : f.Monic := by
  have := charZero L
  refine monic_of_injective (f := Int.castRingHom L) Int.cast_injective ?_
  rw [h.prod]
  exact monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma IsRootList.eval_eq_zero_iff (h : IsRootList f α) (x : L) :
    (f.map (Int.castRingHom L)).eval x = 0 ↔ ∃ i, x = α i := by
  rw [h.prod, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

lemma IsRootList.exists_perm (h : IsRootList f α) (σ : L ≃ₐ[ℚ] L) :
    ∃ π : Equiv.Perm ι, ∀ i, σ (α i) = α (π i) := by
  have key : ∀ i, ∃ j, σ (α i) = α j := fun i => by
    rw [← h.eval_eq_zero_iff]
    have h0 := (h.eval_eq_zero_iff (α i)).mpr ⟨i, rfl⟩
    have h1 := congrArg (σ : L →+* L) h0
    rw [eval_map, hom_eval₂, map_zero] at h1
    rw [eval_map, ← h1]
    congr 1
    exact Subsingleton.elim _ _
  choose π hπ using key
  have inj : Function.Injective π := fun i j e => h.injective (σ.injective (by rw [hπ, hπ, e]))
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp inj), hπ⟩

/-- The permutation of the roots that belongs to `σ`. -/
def IsRootList.perm (h : IsRootList f α) (σ : L ≃ₐ[ℚ] L) : Equiv.Perm ι := (h.exists_perm σ).choose

lemma IsRootList.perm_spec (h : IsRootList f α) (σ : L ≃ₐ[ℚ] L) (i : ι) :
    σ (α i) = α (h.perm σ i) := (h.exists_perm σ).choose_spec i

/-- An automorphism that permutes the roots maps `R` onto `R`. -/
lemma IsRootList.map_R (h : IsRootList f α) (σ : L ≃ₐ[ℚ] L) :
    (R α).map (σ : L →+* L).toIntAlgHom = R α := by
  rw [R, AlgHom.map_adjoin]
  congr 1
  ext x
  constructor
  · rintro ⟨-, ⟨i, rfl⟩, rfl⟩
    exact ⟨h.perm σ i, (h.perm_spec σ i).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨α ((h.perm σ).symm i), ⟨_, rfl⟩, ?_⟩
    exact (h.perm_spec σ _).trans (by simp)

lemma IsRootList.mem_R (h : IsRootList f α) (σ : L ≃ₐ[ℚ] L) (a : R α) : σ a ∈ R α := by
  have : (σ : L →+* L).toIntAlgHom (a : L) ∈ (R α).map (σ : L →+* L).toIntAlgHom :=
    ⟨a, a.2, rfl⟩
  rwa [h.map_R σ] at this

/-- The restriction of `σ` to `R`. -/
def IsRootList.res (h : IsRootList f α) (σ : L ≃ₐ[ℚ] L) : R α →+* R α where
  toFun a := ⟨σ a, h.mem_R σ a⟩
  map_one' := Subtype.ext (map_one σ)
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_zero' := Subtype.ext (map_zero σ)
  map_add' _ _ := Subtype.ext (map_add σ _ _)

@[simp] lemma IsRootList.coe_res (h : IsRootList f α) (σ : L ≃ₐ[ℚ] L) (a : R α) :
    (h.res σ a : L) = σ a := rfl

lemma IsRootList.res_root (h : IsRootList f α) (σ : L ≃ₐ[ℚ] L) (i : ι) :
    h.res σ (root α i) = root α (h.perm σ i) := Subtype.ext (h.perm_spec σ i)

/-- `L` is a splitting field of `f` over `ℚ`. -/
lemma IsRootList.isGalois (h : IsRootList f α) : IsGalois ℚ L ∧ FiniteDimensional ℚ L := by
  classical
  have cmp : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = ∏ i, (X - C (α i)) := by
    rw [Polynomial.map_map, ← h.prod]
    congr 1
    exact Subsingleton.elim _ _
  have ne : f.map (Int.castRingHom ℚ) ≠ 0 := (h.monic.map _).ne_zero
  have sep : (f.map (Int.castRingHom ℚ)).Separable := by
    rw [← separable_map (algebraMap ℚ L), cmp]
    exact separable_prod_X_sub_C_iff.mpr h.injective
  have rs : (f.map (Int.castRingHom ℚ)).rootSet L = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne ne, aeval_def, ← eval_map, cmp, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  have int : ∀ x ∈ Set.range α, IsAlgebraic ℚ x := by
    rw [← rs]
    intro x hx
    exact ⟨_, ne, ((mem_rootSet_of_ne ne).mp hx)⟩
  have spl : (f.map (Int.castRingHom ℚ)).IsSplittingField ℚ L := by
    refine ⟨?_, ?_⟩
    · rw [cmp]; exact Splits.prod fun i _ => Splits.X_sub_C _
    · rw [rs, ← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic int, h.gen]
      rfl
  exact ⟨IsGalois.of_separable_splitting_field sep,
    IsSplittingField.finiteDimensional L (f.map (Int.castRingHom ℚ))⟩

end Setting

/-! ### Step 1 -/

/-- fld.equation.values (a) for the integers: a symmetric polynomial has an integer value. -/
lemma IsRootList.symmetric_value (h : IsRootList f α) {P : MvPolynomial ι ℤ} (hP : P.IsSymmetric) :
    ∃ m : ℤ, MvPolynomial.aeval α P = (m : L) := by
  have h1 := MvPolynomial.symmetricSubalgebra.aevalMultiset_map (R := ℤ) α ⟨P, hP⟩
  have h2 : MvPolynomial.symmetricSubalgebra.aevalMultiset ι ℤ (Finset.univ.val.map α) ⟨P, hP⟩ ∈
      (⊥ : Subalgebra ℤ L) := by
    refine MvPolynomial.symmetricSubalgebra.aevalMultiset_mem _ fun i hi => ?_
    have hc : Multiset.card (Finset.univ.val.map α) = Fintype.card ι := by simp
    have h3 := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map α)
      (k := Fintype.card ι - (i + 1)) (by rw [hc]; omega)
    have h4 : ((Finset.univ.val.map α).map fun t => X - C t).prod = f.map (Int.castRingHom L) := by
      rw [h.prod, Multiset.map_map]; rfl
    rw [h4, coeff_map, hc, show Fintype.card ι - (Fintype.card ι - (i + 1)) = i + 1 by omega] at h3
    have h5 : (Finset.univ.val.map α).esymm (i + 1)
        = (((-1) ^ (i + 1) * f.coeff (Fintype.card ι - (i + 1)) : ℤ) : L) := by
      push_cast
      have := congrArg (fun t => (-1 : L) ^ (i + 1) * t) h3
      simp only [← mul_assoc, ← mul_pow] at this
      simpa using this.symm
    rw [h5]
    exact Subalgebra.intCast_mem _ _
  rw [h1] at h2
  obtain ⟨m, hm⟩ := Algebra.mem_bot.mp h2
  exact ⟨m, by simpa using hm.symm⟩

/-- fld.equation.values (b) for the list of the `P(α_{π(1)}, …, α_{π(n)})`: the polynomial
`∏ (T - P(α_{π(1)}, …, α_{π(n)}))` has integer coefficients. -/
lemma IsRootList.all_orders (h : IsRootList f α) [DecidableEq ι] (P : MvPolynomial ι ℤ) :
    ∃ F : ℤ[X], F.Monic ∧ F.map (Int.castRingHom L) =
      ∏ π : Equiv.Perm ι, (X - C (MvPolynomial.aeval (α ∘ π) P)) := by
  let N : (MvPolynomial ι ℤ)[X] := ∏ π : Equiv.Perm ι, (X - C (MvPolynomial.rename π P))
  have sym : ∀ k, (N.coeff k).IsSymmetric := by
    intro k τ
    have : N.map (MvPolynomial.rename (R := ℤ) τ : MvPolynomial ι ℤ →+* MvPolynomial ι ℤ) = N := by
      simp only [N, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun π => ?_
      simp only [RingHom.coe_coe, MvPolynomial.rename_rename]
      rfl
    have := congrArg (fun q => q.coeff k) this
    simpa [coeff_map] using this
  have hN : N.map (MvPolynomial.aeval α : MvPolynomial ι ℤ →ₐ[ℤ] L).toRingHom =
      ∏ π : Equiv.Perm ι, (X - C (MvPolynomial.aeval (α ∘ π) P)) := by
    simp only [N, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_congr rfl fun π _ => ?_
    simp [MvPolynomial.aeval_rename]
  rw [← hN]
  have mon : (N.map (MvPolynomial.aeval α : MvPolynomial ι ℤ →ₐ[ℤ] L).toRingHom).Monic :=
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).map _
  have lift : N.map (MvPolynomial.aeval α : MvPolynomial ι ℤ →ₐ[ℤ] L).toRingHom ∈
      lifts (Int.castRingHom L) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    obtain ⟨m, hm⟩ := h.symmetric_value (sym k)
    exact ⟨m, by rw [coeff_map]; exact hm.symm⟩
  obtain ⟨F, h1, -, h2⟩ := lifts_and_natDegree_eq_and_monic lift mon
  exact ⟨F, h2, h1⟩

/-- A rational element of `R` is an integer. -/
lemma IsRootList.rational_integer (h : IsRootList f α) {r : L} (hr : r ∈ R α) {q : ℚ}
    (hq : algebraMap ℚ L q = r) : ∃ m : ℤ, r = (m : L) := by
  classical
  obtain ⟨P, rfl⟩ : ∃ P : MvPolynomial ι ℤ, MvPolynomial.aeval α P = r := by
    rw [R, Algebra.adjoin_range_eq_range_aeval] at hr
    exact hr
  obtain ⟨F, mon, hF⟩ := h.all_orders P
  have root : aeval q F = 0 := by
    apply (algebraMap ℚ L).injective
    rw [map_zero, ← aeval_algebraMap_apply, hq, aeval_def, ← eval_map,
      show algebraMap ℤ L = Int.castRingHom L from rfl, hF, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  obtain ⟨m, hm, -⟩ := exists_integer_of_is_root_of_monic mon root
  exact ⟨m, by rw [← hq, hm]; simp⟩

/-! ### Step 2 -/

variable {Ω : Type*} [Field Ω]

/-- `1/p` is not in `R`, so `pR ≠ R`. -/
lemma IsRootList.span_ne_top (h : IsRootList f α) (p : ℕ) [hp : Fact p.Prime] :
    Ideal.span {(p : R α)} ≠ ⊤ := by
  have := charZero L
  rw [Ne, Ideal.span_singleton_eq_top]
  rintro hu
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  have hb' : (p : L) * b = 1 := by simpa using congrArg (Subtype.val) hb
  have p0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨m, hm⟩ := h.rational_integer b.2 (q := (p : ℚ)⁻¹) (by
    rw [map_inv₀, map_natCast]; exact inv_eq_of_mul_eq_one_right hb')
  rw [hm] at hb'
  have : (p : ℤ) * m = 1 := by exact_mod_cast hb'
  exact hp.out.one_lt.ne' (by simpa using Int.isUnit_iff_natAbs_eq.mp (IsUnit.of_mul_eq_one _ this))

/-- `R` is generated by finitely many products of the `α i` as a group. -/
lemma IsRootList.finite_R (h : IsRootList f α) : Module.Finite ℤ (R α) := by
  refine Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range α) ?_
  rintro - ⟨i, rfl⟩
  refine ⟨f, h.monic, ?_⟩
  rw [← eval_map]
  exact (h.eval_eq_zero_iff _).mpr ⟨i, rfl⟩

/-- There is a homomorphism `R → Ω`: divide by a maximal ideal that contains `p`, and embed the
finite field that arises. -/
lemma IsRootList.exists_hom (h : IsRootList f α) (p : ℕ) [Fact p.Prime] (Ω : Type*) [Field Ω]
    [IsAlgClosed Ω] [CharP Ω p] : Nonempty (R α →+* Ω) := by
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (h.span_ne_top p)
  let _ : Field (R α ⧸ M) := Ideal.Quotient.field M
  have hp0 : ((p : ℕ) : R α ⧸ M) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk M), Ideal.Quotient.eq_zero_iff_mem]
    exact le (Ideal.mem_span_singleton_self _)
  have : CharP (R α ⧸ M) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp0
  let _ : Algebra (ZMod p) (R α ⧸ M) := ZMod.algebra _ p
  let _ : Algebra (ZMod p) Ω := ZMod.algebra _ p
  have := h.finite_R
  have : Module.Finite ℤ (R α ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ M).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (ZMod p) (R α ⧸ M) := Module.Finite.of_restrictScalars_finite ℤ _ _
  exact ⟨((IsAlgClosed.lift : (R α ⧸ M) →ₐ[ZMod p] Ω) : (R α ⧸ M) →+* Ω).comp
    (Ideal.Quotient.mk M)⟩

/-! ### Step 3 -/

/-- `φ` applied to the coefficients of `f = ∏ (x - α i)`. -/
lemma IsRootList.reduction_eq (h : IsRootList f α) (φ : R α →+* Ω) :
    f.map (Int.castRingHom Ω) = ∏ i, (X - C (φ (root α i))) := by
  have h1 : f.map (Int.castRingHom (R α)) = ∏ i, (X - C (root α i)) := by
    apply Polynomial.map_injective (R α).val.toRingHom Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    refine Eq.trans ?_ (h.prod.trans (Finset.prod_congr rfl fun i _ => ?_))
    · congr 1
    · simp
  have h2 := congrArg (Polynomial.map φ) h1
  rw [Polynomial.map_map, Polynomial.map_prod] at h2
  rw [show Int.castRingHom Ω = φ.comp (Int.castRingHom (R α)) from Subsingleton.elim _ _, h2]
  simp

lemma IsRootList.roots_eq (h : IsRootList f α) (φ : R α →+* Ω) :
    (f.map (Int.castRingHom Ω)).roots = Finset.univ.val.map fun i => φ (root α i) := by
  rw [h.reduction_eq φ, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => φ (root α i)),
    Multiset.map_map]
  rfl

lemma IsRootList.hom_injective (h : IsRootList f α) (φ : R α →+* Ω)
    (hn : (f.map (Int.castRingHom Ω)).roots.Nodup) : Function.Injective fun i => φ (root α i) := by
  rw [h.roots_eq φ] at hn
  exact fun i j e => Multiset.inj_on_of_nodup_map hn i (Finset.mem_univ_val i) j
    (Finset.mem_univ_val j) e

lemma IsRootList.hom_range (h : IsRootList f α) (φ : R α →+* Ω) :
    Set.range (fun i => φ (root α i)) = {x | (f.map (Int.castRingHom Ω)).IsRoot x} := by
  ext x
  change _ ↔ (f.map (Int.castRingHom Ω)).eval x = 0
  rw [h.reduction_eq φ, eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
  exact exists_congr fun i => eq_comm

/-! ### Step 4 -/

/-- `N = ∏ (T - u₁ σ(α₁) - ⋯ - uₙ σ(αₙ))`, with `T = X none` and `uᵢ = X (some i)`. -/
def IsRootList.N (h : IsRootList f α) [Fintype (L ≃ₐ[ℚ] L)] : MvPolynomial (Option ι) (R α) :=
  ∏ σ : L ≃ₐ[ℚ] L, (MvPolynomial.X none -
    ∑ i, MvPolynomial.X (some i) * MvPolynomial.C (h.res σ (root α i)))

/-- The coefficients of `N` are fixed by `G`. -/
lemma IsRootList.map_N (h : IsRootList f α) [Fintype (L ≃ₐ[ℚ] L)] (τ : L ≃ₐ[ℚ] L) :
    MvPolynomial.map (h.res τ) h.N = h.N := by
  simp only [IsRootList.N, map_prod, map_sub, map_sum, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C]
  refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  rfl

/-- So they are rational, and integers by the first step. -/
lemma IsRootList.coeff_N (h : IsRootList f α) [Fintype (L ≃ₐ[ℚ] L)] (m : Option ι →₀ ℕ) :
    ∃ k : ℤ, h.N.coeff m = (k : R α) := by
  obtain ⟨_, _⟩ := h.isGalois
  have fix : ∀ τ : L ≃ₐ[ℚ] L, τ (h.N.coeff m : L) = (h.N.coeff m : L) := fun τ => by
    have := congrArg (fun q => q.coeff m) (h.map_N τ)
    simp only [MvPolynomial.coeff_map] at this
    exact congrArg Subtype.val this
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fix
  obtain ⟨k, hk⟩ := h.rational_integer (h.N.coeff m).2 hq
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

/-- Every `ψ` is `φ ∘ σ` for some `σ`. -/
lemma IsRootList.exists_auto (h : IsRootList f α) (φ ψ : R α →+* Ω) :
    ∃ σ : L ≃ₐ[ℚ] L, ∀ a, ψ a = φ (h.res σ a) := by
  classical
  obtain ⟨_, _⟩ := h.isGalois
  let _ : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  have same : MvPolynomial.map φ h.N = MvPolynomial.map ψ h.N := by
    ext m
    obtain ⟨k, hk⟩ := h.coeff_N m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hk, map_intCast, map_intCast]
  -- substitute `T = ∑ uᵢ ψ(αᵢ)`
  let e : MvPolynomial (Option ι) Ω →ₐ[Ω] MvPolynomial ι Ω := MvPolynomial.aeval fun o =>
    o.elim (∑ i, MvPolynomial.X i * MvPolynomial.C (ψ (root α i))) MvPolynomial.X
  have eC : ∀ c, e (MvPolynomial.C c) = MvPolynomial.C c := fun c => MvPolynomial.aeval_C _ c
  have en : e (MvPolynomial.X none) = ∑ i, MvPolynomial.X i * MvPolynomial.C (ψ (root α i)) :=
    MvPolynomial.aeval_X _ _
  have es : ∀ i, e (MvPolynomial.X (some i)) = MvPolynomial.X i := fun i => MvPolynomial.aeval_X _ _
  have value : ∀ χ : R α →+* Ω, e (MvPolynomial.map χ h.N) = ∏ σ : L ≃ₐ[ℚ] L,
      ∑ i, MvPolynomial.X i * MvPolynomial.C (ψ (root α i) - χ (h.res σ (root α i))) := by
    intro χ
    simp only [IsRootList.N, map_prod, map_sub, map_sum, map_mul, MvPolynomial.map_X,
      MvPolynomial.map_C, eC, en, es, mul_sub, Finset.sum_sub_distrib]
  have zero : e (MvPolynomial.map ψ h.N) = 0 := by
    rw [value]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) (Finset.sum_eq_zero fun i _ => ?_)
    have : h.res 1 (root α i) = root α i := rfl
    rw [this, sub_self, map_zero, mul_zero]
  rw [← same, value, Finset.prod_eq_zero_iff] at zero
  obtain ⟨σ, -, hσ⟩ := zero
  have on_roots : ∀ i, ψ (root α i) = φ (h.res σ (root α i)) := fun j => by
    have := congrArg (MvPolynomial.eval (Pi.single j (1 : Ω))) hσ
    simpa [Pi.single_apply, sub_eq_zero] using this
  refine ⟨σ, fun a => ?_⟩
  -- the `α i` generate the ring `R`
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact on_roots i
  | algebraMap k =>
    have : (⟨algebraMap ℤ L k, Subalgebra.algebraMap_mem _ k⟩ : R α) = (k : R α) :=
      Subtype.ext (by simp)
    rw [this, map_intCast, map_intCast, map_intCast]
  | add x y hx hy h1 h2 =>
    have := congrArg₂ (· + ·) h1 h2
    rw [← map_add, ← map_add, ← map_add] at this
    exact this
  | mul x y hx hy h1 h2 =>
    have := congrArg₂ (· * ·) h1 h2
    rw [← map_mul, ← map_mul, ← map_mul] at this
    exact this

/-- An automorphism is known from its values at the roots. -/
lemma IsRootList.ext (h : IsRootList f α) {σ τ : L ≃ₐ[ℚ] L} (e : ∀ i, σ (α i) = τ (α i)) :
    σ = τ := by
  refine AlgEquiv.ext fun x => ?_
  have hx : x ∈ IntermediateField.adjoin ℚ (Set.range α) := h.gen ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact e i
  | algebraMap q => rw [σ.commutes, τ.commutes]
  | add x y _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | inv x _ h1 => rw [map_inv₀, map_inv₀, h1]
  | mul x y _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]

/-- `fld.equation.places-modulo-p.proof`. -/
theorem places (p : ℕ) [Fact p.Prime] {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [CharP Ω p]
    (h : IsRootList f α) (hn : (f.map (Int.castRingHom Ω)).roots.Nodup) :
    -- every `σ` permutes the roots, and `σ(R) = R`
    (∀ σ : L ≃ₐ[ℚ] L, (∃ π : Equiv.Perm ι, ∀ i, σ (α i) = α (π i)) ∧
      (R α).map (σ : L →+* L).toIntAlgHom = R α) ∧
    -- (a)
    Nonempty (R α →+* Ω) ∧
    (∀ φ : R α →+* Ω, Function.Injective (fun i => φ (root α i)) ∧
      Set.range (fun i => φ (root α i)) = {x | (f.map (Int.castRingHom Ω)).IsRoot x}) ∧
    -- (b)
    (∀ φ ψ : R α →+* Ω, ∃! σ : L ≃ₐ[ℚ] L, ψ = φ.comp (h.res σ)) := by
  refine ⟨fun σ => ⟨h.exists_perm σ, h.map_R σ⟩, h.exists_hom p Ω,
    fun φ => ⟨h.hom_injective φ hn, h.hom_range φ⟩, fun φ ψ => ?_⟩
  obtain ⟨σ, hσ⟩ := h.exists_auto φ ψ
  refine ⟨σ, RingHom.ext hσ, fun τ hτ => h.ext fun i => ?_⟩
  have e : φ (h.res τ (root α i)) = φ (h.res σ (root α i)) := by
    rw [← hσ]; exact (DFunLike.congr_fun hτ _).symm
  rw [h.res_root, h.res_root] at e
  rw [h.perm_spec, h.perm_spec, h.hom_injective φ hn e]

end Arche.Lessons.Next.N3Equation.Places
