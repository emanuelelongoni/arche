import Arche.Lessons.First.W7Extensions.MinimalPolynomial
import Arche.Lessons.Rings.SeveralRemainders

/-!
# What becomes of a field when the base grows

Certifies `fld.symmetry.base-change.proof`. The extension `K(a)/K` is a field `L` with an element
`a` such that `K⟮a⟯ = ⊤`.
-/

namespace Arche.Lessons.First.W7Symmetry.BaseChange

open Polynomial IntermediateField TensorProduct Module
open W7Extensions.OneElement W7Extensions.MinimalPolynomial

/-- A ring that is isomorphic to a product of fields. -/
def IsProductOfFields.{u, v} (A : Type u) [CommRing A] : Prop :=
  ∃ (κ : Type) (F : κ → Type v) (_ : ∀ i, Field (F i)), Nonempty (A ≃+* ∀ i, F i)

section
universe u
variable {K : Type*} {E : Type u} {L : Type*}
  [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  {a : L} (ha : IsAlgebraic K a) (htop : K⟮a⟯ = ⊤)

variable (K E a) in
/-- The minimal polynomial of `a` over `K`, regarded as a polynomial over `E`. -/
noncomputable abbrev up : E[X] := (minpoly K a).map (algebraMap K E)

/-! ### Step 1 -/

variable (K E a) in
/-- The map `h ↦ h(1 ⊗ a)`. -/
noncomputable abbrev value : E[X] →ₐ[E] E ⊗[K] L := aeval (1 ⊗ₜ a : E ⊗[K] L)

theorem value_up : value K E a (up K E a) = 0 := by
  have h (f : K[X]) : value K E a (f.map (algebraMap K E)) = 1 ⊗ₜ aeval a f := by
    rw [value, aeval_map_algebraMap]
    exact aeval_algHom_apply (Algebra.TensorProduct.includeRight : L →ₐ[K] E ⊗[K] L) a f
  rw [h, minpoly.aeval, tmul_zero]

include ha in
theorem up_monic : (up K E a).Monic := (minpoly.monic ha.isIntegral).map _

include ha in
theorem up_not_unit : ¬ IsUnit (up K E a) := fun h => by
  have h1 := natDegree_eq_zero_of_isUnit h
  rw [natDegree_map] at h1
  exact (minpoly.natDegree_pos ha.isIntegral).ne' h1

/-- The basis `1, a, …, a^(n-1)` of `K(a)`. -/
noncomputable def powersTop : Basis (Fin (minpoly K a).natDegree) K L :=
  (powers (generates_minpoly ha)).map ((equivOfEq htop).trans topEquiv).toLinearEquiv

theorem powersTop_apply (i) : powersTop ha htop i = a ^ (i : ℕ) := by
  rw [← powers_apply (generates_minpoly ha) i]
  rfl

variable (E) in
/-- The elements `(1 ⊗ a)^i = 1 ⊗ a^i` with `i < n` are a basis over `E`. -/
noncomputable def tensorPowers : Basis (Fin (minpoly K a).natDegree) E (E ⊗[K] L) :=
  Algebra.TensorProduct.basis E (powersTop ha htop)

theorem tensorPowers_apply (i) :
    tensorPowers E ha htop i = (1 ⊗ₜ a : E ⊗[K] L) ^ (i : ℕ) := by
  rw [tensorPowers, Algebra.TensorProduct.basis_apply, powersTop_apply,
    Algebra.TensorProduct.tmul_pow, one_pow]

/-- The value of a polynomial of degree less than `n`, in the basis. -/
theorem value_small {r : E[X]} (hr : r.natDegree < (minpoly K a).natDegree) :
    value K E a r = ∑ i : Fin (minpoly K a).natDegree, r.coeff i • tensorPowers E ha htop i := by
  rw [value, aeval_eq_sum_range' hr, ← Fin.sum_univ_eq_sum_range
    (fun i => r.coeff i • (1 ⊗ₜ a : E ⊗[K] L) ^ i)]
  exact Finset.sum_congr rfl fun i _ => by rw [tensorPowers_apply]

include ha in
/-- Division with remainder by `m`. -/
theorem value_rem (h : E[X]) : value K E a (h %ₘ up K E a) = value K E a h ∧
    (h %ₘ up K E a).natDegree < (minpoly K a).natDegree := by
  constructor
  · conv_rhs => rw [← modByMonic_add_div h (up K E a)]
    rw [map_add, map_mul, value_up, zero_mul, add_zero]
  · have := natDegree_modByMonic_lt h (up_monic (E := E) ha)
      fun e => up_not_unit (E := E) ha (e ▸ isUnit_one)
    rwa [natDegree_map] at this

include ha htop in
theorem value_eq_zero (h : E[X]) : value K E a h = 0 ↔ up K E a ∣ h := by
  constructor
  · intro h0
    obtain ⟨h1, h2⟩ := value_rem (E := E) ha h
    rw [h0, value_small ha htop h2] at h1
    have hc := Fintype.linearIndependent_iff.1 (tensorPowers E ha htop).linearIndependent _ h1
    rw [← modByMonic_eq_zero_iff_dvd (up_monic ha)]
    ext i
    by_cases hi : i < (minpoly K a).natDegree
    · simpa using hc ⟨i, hi⟩
    · rw [coeff_zero, coeff_eq_zero_of_natDegree_lt (h2.trans_le (not_lt.1 hi))]
  · rintro ⟨g, rfl⟩
    rw [map_mul, value_up, zero_mul]

include ha htop in
theorem value_surjective : Function.Surjective (value K E a) := by
  intro y
  refine ⟨∑ i, C ((tensorPowers E ha htop).repr y i) * X ^ (i : ℕ), ?_⟩
  conv_rhs => rw [← (tensorPowers E ha htop).sum_repr y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorPowers_apply, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

variable (E) in
/-- Step 1. `E[X]/(m) ≅ E ⊗ K(a)`, `h ↦ h(1 ⊗ a)`. -/
noncomputable def first : (E[X] ⧸ Ideal.span {up K E a}) ≃ₐ[E] E ⊗[K] L :=
  (Ideal.quotientEquivAlgOfEq E (by
    ext h
    rw [Ideal.mem_span_singleton, ← value_eq_zero ha htop, RingHom.mem_ker]
    rfl)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (value_surjective (E := E) ha htop))

theorem first_mk (h : E[X]) :
    first E ha htop (Ideal.Quotient.mk (Ideal.span {up K E a}) h) = value K E a h := rfl

/-! ### Step 2 -/

section Factors
variable {ι : Type*} [Fintype ι] {q : ι → E[X]} {e : ι → ℕ}

omit [Fintype ι] in
/-- Different monic irreducible polynomials have no common divisor. -/
theorem coprime (hm : ∀ i, (q i).Monic) (hi : ∀ i, Irreducible (q i)) (hq : Function.Injective q)
    {i j : ι} (hij : i ≠ j) : IsCoprime (q i ^ e i) (q j ^ e j) := by
  refine IsCoprime.pow (((hi i).isCoprime_or_dvd _).resolve_right fun h => hij (hq ?_))
  exact eq_of_monic_of_associated (hm i) (hm j) ((hi i).associated_of_dvd (hi j) h)

/-- Step 2. The remainder theorem, for any factorisation of a polynomial `f`. -/
theorem second (hm : ∀ i, (q i).Monic) (hi : ∀ i, Irreducible (q i)) (hq : Function.Injective q)
    {f : E[X]} (hf : f = ∏ i, q i ^ e i) :
    ∃ φ : (E[X] ⧸ Ideal.span {f}) ≃ₐ[E] ∀ i, E[X] ⧸ Ideal.span {q i ^ e i},
      ∀ h i, φ (Ideal.Quotient.mk _ h) i = Ideal.Quotient.mk _ h := by
  obtain ⟨-, φ, hφ⟩ := Rings.SeveralRemainders.productCRT
    (fun i => Ideal.span {q i ^ e i}) fun i j hij => by
      change _ ⊔ _ = ⊤
      rw [← Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_span_singleton_iff]
      exact coprime hm hi hq hij
  have hI : Ideal.span {f} = ∏ i, Ideal.span {q i ^ e i} := by
    rw [Ideal.prod_span_singleton, hf]
  refine ⟨AlgEquiv.ofCommutes ((Ideal.quotEquivOfEq hI).trans φ) fun c => ?_, fun h i => ?_⟩
  · funext i
    exact hφ (C c) i
  · exact hφ h i

end Factors

/-- A factorisation as in the statement exists. -/
theorem exists_factors {f : E[X]} (hf : f.Monic) : ∃ (r : ℕ) (q : Fin r → E[X]) (e : Fin r → ℕ),
    (∀ i, (q i).Monic) ∧ (∀ i, Irreducible (q i)) ∧ Function.Injective q ∧ (∀ i, 1 ≤ e i) ∧
      f = ∏ i, q i ^ e i := by
  classical
  let s := UniqueFactorizationMonoid.normalizedFactors f
  let ε := s.toFinset.equivFin.symm
  have mem (i) : (ε i : E[X]) ∈ s := Multiset.mem_toFinset.1 (ε i).2
  have irr (i) : Irreducible (ε i : E[X]) :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor _ (mem i)
  refine ⟨_, fun i => ε i, fun i => s.count (ε i : E[X]), fun i => ?_, irr,
    Subtype.val_injective.comp ε.injective, fun i => Multiset.one_le_count_iff_mem.2 (mem i), ?_⟩
  · change (ε i : E[X]).Monic
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor _ (mem i)]
    exact monic_normalize (irr i).ne_zero
  · rw [ε.prod_comp (fun x => (x : E[X]) ^ s.count (x : E[X])),
      Finset.prod_coe_sort s.toFinset (fun x => x ^ s.count x), ← Finset.prod_multiset_count,
      UniqueFactorizationMonoid.prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

/-! ### Step 3 -/

/-- The quotient by an irreducible polynomial is a field. -/
theorem quotient_field {f : E[X]} (hf : Irreducible f) : IsField (E[X] ⧸ Ideal.span {f}) :=
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1
    (PrincipalIdealRing.isMaximal_of_irreducible hf)

/-- Two factors of smaller degree give two classes with the product `0`. -/
theorem quotient_not_field {f : E[X]} (hf : f.Monic) (h1 : ¬ IsUnit f) (h : ¬ Irreducible f) :
    ¬ IsField (E[X] ⧸ Ideal.span {f}) := by
  intro hF
  rw [hf.irreducible_iff_natDegree' ] at h
  push Not at h
  obtain ⟨g, k, hg, hk, hgk, hd⟩ := h (fun e => h1 (e ▸ isUnit_one))
  rw [Finset.mem_Ioc] at hd
  have hsum : f.natDegree = g.natDegree + k.natDegree := by rw [← hgk, hg.natDegree_mul hk]
  have class_ne {p : E[X]} (hp : p.Monic) (hlt : p.natDegree < f.natDegree) :
      Ideal.Quotient.mk (Ideal.span {f}) p ≠ 0 := fun h0 => by
    rw [Ideal.Quotient.eq_zero_iff_dvd] at h0
    exact absurd (natDegree_le_of_dvd h0 hp.ne_zero) (not_le.2 hlt)
  have h0 : Ideal.Quotient.mk (Ideal.span {f}) g * Ideal.Quotient.mk (Ideal.span {f}) k = 0 := by
    rw [← map_mul, hgk, Ideal.Quotient.eq_zero_iff_dvd]
  let := hF.toField
  rcases mul_eq_zero.1 h0 with h | h
  · exact class_ne hg (by omega) h
  · exact class_ne hk (by omega) h

include ha htop in
/-- Step 3. -/
theorem field_iff : IsField (E ⊗[K] L) ↔ Irreducible (up K E a) := by
  constructor
  · intro h
    by_contra hn
    exact quotient_not_field (up_monic ha) (up_not_unit ha) hn
      ((first E ha htop).toMulEquiv.isField h)
  · exact fun h => (first E ha htop).symm.toMulEquiv.isField (quotient_field h)

/-! ### Step 4 -/

/-- In a product of fields a power is `0` only for the element `0`. -/
theorem reduced {A : Type*} [CommRing A] (h : IsProductOfFields A) {x : A} {k : ℕ}
    (hx : x ^ k = 0) : x = 0 := by
  obtain ⟨κ, F, _, ⟨ψ⟩⟩ := h
  apply ψ.injective
  rw [map_zero]
  funext i
  have : (ψ x i) ^ k = 0 := by rw [← Pi.pow_apply, ← map_pow, hx, map_zero]; rfl
  by_contra h0
  exact pow_ne_zero k h0 this

section Exponents
variable {r : ℕ} {q : Fin r → E[X]} {e : Fin r → ℕ}
  (hm : ∀ i, (q i).Monic) (hi : ∀ i, Irreducible (q i)) (hq : Function.Injective q)
  (he : ∀ i, 1 ≤ e i) (hf : up K E a = ∏ i, q i ^ e i)

include ha htop hm hi hq hf in
/-- Step 4. If all exponents are `1`, the factors are fields. -/
theorem product_of_simple (h1 : ∀ i, e i = 1) : IsProductOfFields.{_, u} (E ⊗[K] L) := by
  obtain ⟨φ, -⟩ := second hm hi hq hf
  refine ⟨Fin r, fun i => E[X] ⧸ Ideal.span {q i ^ e i}, fun i => IsField.toField ?_,
    ⟨((first E ha htop).symm.trans φ).toRingEquiv⟩⟩
  exact quotient_field (by rw [h1 i, pow_one]; exact hi i)

include ha htop hm hi he hf in
/-- Step 4. If `e_j > 1`, the class of `m_1 ⋯ m_r` is not `0`, but a power of it is. -/
theorem simple_of_product (h : IsProductOfFields (E ⊗[K] L)) (j) : e j = 1 := by
  by_contra hj
  have hj : 2 ≤ e j := by have := he j; omega
  let N := ∑ i, e i
  have hpow : value K E a (∏ i, q i) ^ N = 0 := by
    rw [← map_pow, value_eq_zero ha htop, hf, ← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
      pow_dvd_pow _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hdvd := (value_eq_zero ha htop _).1 (reduced h hpow)
  rw [hf] at hdvd
  have hle := natDegree_le_of_dvd hdvd (monic_prod_of_monic _ _ fun i _ => hm i).ne_zero
  rw [natDegree_prod_of_monic _ _ fun i _ => (hm i).pow _,
    natDegree_prod_of_monic _ _ fun i _ => hm i] at hle
  refine absurd hle (not_le.2 (Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩))
  · rw [natDegree_pow]
    exact Nat.le_mul_of_pos_left _ (he i)
  · rw [natDegree_pow]
    have := (hi j).natDegree_pos
    nlinarith

include hi he hf in
/-- Step 4. If `m_j²` divided `m`, a root of `m_j` in an extension would be a multiple root. -/
theorem simple_of_separable (hs : IsSeparable K a) (j) : e j = 1 := by
  by_contra hj
  have hj : 2 ≤ e j := by have := he j; omega
  have : Fact (Irreducible (q j)) := ⟨hi j⟩
  let Ω := AdjoinRoot (q j)
  let β : Ω := AdjoinRoot.root (q j)
  have hβ : X - C β ∣ (q j).map (algebraMap E Ω) := by
    rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
    exact AdjoinRoot.eval₂_root (q j)
  have h2 : q j ^ 2 ∣ up K E a :=
    hf ▸ (pow_dvd_pow _ hj).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have h3 : (X - C β) ^ 2 ∣ (up K E a).map (algebraMap E Ω) := by
    refine (pow_dvd_pow_of_dvd hβ 2).trans ?_
    rw [← Polynomial.map_pow]
    exact Polynomial.map_dvd _ h2
  have hsep : ((up K E a).map (algebraMap E Ω)).Separable := (Separable.map hs).map
  have h4 := (le_rootMultiplicity_iff hsep.ne_zero).2 h3
  have := rootMultiplicity_le_one_of_separable hsep β
  omega

end Exponents

/-! ### Step 5 -/

include ha htop in
/-- Step 5. Different factors of degree `1` give factors `E`. -/
theorem split_of_roots (s : Finset E) (hs : up K E a = ∏ b ∈ s, (X - C b)) :
    ∃ n, Nonempty (E ⊗[K] L ≃ₐ[E] (Fin n → E)) := by
  obtain ⟨φ, -⟩ := second (q := fun b : s => X - C (b : E)) (e := fun _ => 1)
    (fun b => monic_X_sub_C _) (fun b => irreducible_X_sub_C _)
    (fun b c h => Subtype.ext (by simpa using h))
    (f := up K E a) (by simp only [pow_one]; rw [hs, ← Finset.prod_coe_sort])
  have one (b : s) : (E[X] ⧸ Ideal.span {(X - C (b : E)) ^ 1}) ≃ₐ[E] E :=
    (Ideal.quotientEquivAlgOfEq E (by rw [pow_one])).trans (quotientSpanXSubCAlgEquiv (b : E))
  exact ⟨s.card, ⟨(((first E ha htop).symm.trans φ).trans (AlgEquiv.piCongrRight one)).trans
    (AlgEquiv.piCongrLeft' E (fun _ => E) s.equivFin)⟩⟩

include ha htop in
/-- Step 5. Conversely the coordinates of `ψ(1 ⊗ a)` are `n` different roots of `m`. -/
theorem roots_of_split {n : ℕ} (ψ : E ⊗[K] L ≃ₐ[E] (Fin n → E)) :
    ∃ s : Finset E, up K E a = ∏ b ∈ s, (X - C b) := by
  classical
  have hn : n = (minpoly K a).natDegree := by
    have := ψ.toLinearEquiv.finrank_eq
    rw [finrank_eq_card_basis (tensorPowers E ha htop)] at this
    simpa using this.symm
  let b : Fin n → E := ψ (1 ⊗ₜ a)
  have hval (h : E[X]) (i : Fin n) : ψ (value K E a h) i = h.eval (b i) := by
    have h1 := (aeval_algHom_apply ((Pi.evalAlgHom E (fun _ : Fin n => E) i).comp
      (ψ : E ⊗[K] L →ₐ[E] (Fin n → E))) (1 ⊗ₜ a) h).symm
    rw [coe_aeval_eq_eval] at h1
    exact h1
  have hroot (i) : (up K E a).eval (b i) = 0 := by rw [← hval, value_up, map_zero]; rfl
  have hinj : Function.Injective b := by
    intro i j hij
    by_contra hne
    obtain ⟨y, hy⟩ := ψ.surjective (Pi.single i 1)
    obtain ⟨h, rfl⟩ := value_surjective ha htop y
    have h1 : ψ (value K E a h) i = ψ (value K E a h) j := by rw [hval, hval, hij]
    rw [hy, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h1
    exact one_ne_zero h1
  have hdvd : ∏ i, (X - C (b i)) ∣ up K E a :=
    Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hinj).set_pairwise _)
      fun i _ => dvd_iff_isRoot.2 (hroot i)
  have hmon : (∏ i, (X - C (b i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  refine ⟨Finset.univ.image b, ?_⟩
  rw [Finset.prod_image hinj.injOn]
  refine (eq_of_monic_of_dvd_of_natDegree_le hmon (up_monic ha) hdvd ?_)
  rw [natDegree_map, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp [hn]

/-! ### Two forms for examples -/

/-- The subfield `K(a)` of a larger field is an extension generated by `a`. -/
theorem gen_top (K : Type*) {M : Type*} [Field K] [Field M] [Algebra K M] (a : M) :
    K⟮AdjoinSimple.gen K a⟯ = ⊤ := by
  apply IntermediateField.map_injective K⟮a⟯.val
  rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  rfl

include ha htop in
/-- Two different irreducible factors. -/
theorem two_factors {f g : E[X]} (hf : f.Monic) (hg : g.Monic) (hf' : Irreducible f)
    (hg' : Irreducible g) (hfg : f ≠ g) (h : up K E a = f * g) :
    ∃ ψ : E ⊗[K] L ≃ₐ[E] (E[X] ⧸ Ideal.span {f}) × (E[X] ⧸ Ideal.span {g}),
      ψ (1 ⊗ₜ a) = (Ideal.Quotient.mk _ X, Ideal.Quotient.mk _ X) := by
  obtain ⟨φ, hφ⟩ := second (q := ![f, g]) (e := fun _ => 1)
    (by simp [Fin.forall_fin_two, hf, hg]) (by simp [Fin.forall_fin_two, hf', hg'])
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all) (f := up K E a) (by simp [h])
  let two := AlgEquiv.ofCommutes (R := E)
    (RingEquiv.piFinTwo fun i => E[X] ⧸ Ideal.span {(![f, g] i) ^ 1}) fun _ => rfl
  let c0 := Ideal.quotientEquivAlgOfEq E
    (show Ideal.span {(![f, g] 0) ^ 1} = Ideal.span {f} by simp)
  let c1 := Ideal.quotientEquivAlgOfEq E
    (show Ideal.span {(![f, g] 1) ^ 1} = Ideal.span {g} by simp)
  refine ⟨((first E ha htop).symm.trans φ).trans (two.trans (AlgEquiv.prodCongr c0 c1)), ?_⟩
  have h1 : (first E ha htop).symm (1 ⊗ₜ a) = Ideal.Quotient.mk _ X := by
    rw [AlgEquiv.symm_apply_eq, first_mk, value, aeval_X]
  have h2 : φ ((first E ha htop).symm (1 ⊗ₜ a)) = fun i => Ideal.Quotient.mk _ X := by
    rw [h1]
    exact funext (hφ X)
  change (c0 (φ ((first E ha htop).symm (1 ⊗ₜ a)) 0),
    c1 (φ ((first E ha htop).symm (1 ⊗ₜ a)) 1)) = _
  rw [h2]
  rfl

end

/-- `fld.symmetry.base-change.proof`. The rings `E ⊗ K(a)`, `E[X]/(m)` and `∏ E[X]/(m_i^{e_i})` are
isomorphic over `E`, with `1 ⊗ a` corresponding to the class of `X`, and the criteria (a), (b), (c)
hold. The factorisation in the second part is an arbitrary one into powers of different monic
irreducible polynomials, and the first part says that there is one. -/
theorem base_change.{u} {K : Type*} {E : Type u} {L : Type*} [Field K] [Field E]
    [Field L] [Algebra K E] [Algebra K L]
    (a : L) (ha : IsAlgebraic K a) (htop : K⟮a⟯ = ⊤) :
    -- the factorisation exists
    (∃ (r : ℕ) (q : Fin r → E[X]) (e : Fin r → ℕ), (∀ i, (q i).Monic) ∧
      (∀ i, Irreducible (q i)) ∧ Function.Injective q ∧ (∀ i, 1 ≤ e i) ∧
      (minpoly K a).map (algebraMap K E) = ∏ i, q i ^ e i) ∧
    -- the first isomorphism
    (∃ φ : E ⊗[K] L ≃ₐ[E] E[X] ⧸ Ideal.span {(minpoly K a).map (algebraMap K E)},
      φ (1 ⊗ₜ a) = Ideal.Quotient.mk _ X) ∧
    -- (a)
    (IsField (E ⊗[K] L) ↔ Irreducible ((minpoly K a).map (algebraMap K E))) ∧
    (∀ (r : ℕ) (q : Fin r → E[X]) (e : Fin r → ℕ), (∀ i, (q i).Monic) →
      (∀ i, Irreducible (q i)) → Function.Injective q → (∀ i, 1 ≤ e i) →
      (minpoly K a).map (algebraMap K E) = ∏ i, q i ^ e i →
      -- the second isomorphism
      (∃ φ : (E[X] ⧸ Ideal.span {(minpoly K a).map (algebraMap K E)}) ≃ₐ[E]
          ∀ i, E[X] ⧸ Ideal.span {q i ^ e i},
        ∀ h i, φ (Ideal.Quotient.mk _ h) i = Ideal.Quotient.mk _ h) ∧
      -- (b)
      (IsProductOfFields.{_, u} (E ⊗[K] L) ↔ ∀ i, e i = 1) ∧
      (IsSeparable K a → ∀ i, e i = 1)) ∧
    -- (c)
    ((∃ n, Nonempty (E ⊗[K] L ≃ₐ[E] (Fin n → E))) ↔
      ∃ s : Finset E, (minpoly K a).map (algebraMap K E) = ∏ b ∈ s, (X - C b)) := by
  refine ⟨exists_factors (up_monic ha), ⟨(first E ha htop).symm, ?_⟩, field_iff ha htop,
    fun r q e hm hi hq he hf => ⟨second hm hi hq hf, ⟨simple_of_product ha htop hm hi he hf,
      product_of_simple ha htop hm hi hq hf⟩, simple_of_separable hi he hf⟩,
    ⟨fun ⟨_, ⟨ψ⟩⟩ => roots_of_split ha htop ψ, fun ⟨s, hs⟩ => split_of_roots ha htop s hs⟩⟩
  rw [AlgEquiv.symm_apply_eq, first_mk, value, aeval_X]

end Arche.Lessons.First.W7Symmetry.BaseChange
