import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-! Derivations of a field `L` over a subfield `M` that contains all `p`-th powers. -/

open Polynomial Module

namespace Arche.Lessons.MissingAlgebra.Descent.Derivations

/-- The subfield `M` contains `L^p`. -/
def Powers (M L : Type*) [Field M] [Field L] [Algebra M L] (p : ℕ) : Prop :=
  ∀ x : L, ∃ m : M, algebraMap M L m = x ^ p

/-- The products `x₁^{k₁} ⋯ x_n^{k_n}` with `0 ≤ k_i < p` are a basis of `L` over `M`. -/
def Gen (M : Type*) {L : Type*} [Field M] [Field L] [Algebra M L] (p : ℕ) {n : ℕ} (x : Fin n → L) :
    Prop :=
  ∃ b : Basis (Fin n → Fin p) M L, ∀ k, b k = ∏ i, x i ^ (k i : ℕ)

section Steps
variable {M L : Type*} [Field M] [Field L] [Algebra M L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- Step 1: `X^p - x^p` is the minimal polynomial of an element outside `M`. -/
theorem minimal {x : L} {m : M} (hm : algebraMap M L m = x ^ p) (hx : x ∉ Set.range (algebraMap M L)) :
    minpoly M x = X ^ p - C m := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hroot : aeval x (X ^ p - C m) = 0 := by simp [hm]
  have hmonic : (X ^ p - C m).Monic := monic_X_pow_sub_C m hp0
  have hint : IsIntegral M x := ⟨_, hmonic, by simpa [aeval_def] using hroot⟩
  have hdvd := minpoly.dvd M x hroot
  -- Over `L` this polynomial is `(X - x)^p`.
  have hmap : (X ^ p - C m).map (algebraMap M L) = (X - C x) ^ p := by
    rw [sub_pow_char, ← C_pow, ← hm]; simp
  have hd2 : (minpoly M x).map (algebraMap M L) ∣ (X - C x) ^ p := hmap ▸ Polynomial.map_dvd _ hdvd
  obtain ⟨k, hk, hass⟩ := (dvd_prime_pow (prime_X_sub_C x) p).1 hd2
  have heq : (minpoly M x).map (algebraMap M L) = (X - C x) ^ k :=
    eq_of_monic_of_associated ((minpoly.monic hint).map _) ((monic_X_sub_C x).pow k) hass
  have hdeg : (minpoly M x).natDegree = k := by
    rw [← natDegree_map (algebraMap M L), heq, natDegree_pow, natDegree_X_sub_C, mul_one]
  have hk1 : 1 ≤ k := hdeg ▸ minpoly.natDegree_pos hint
  -- The coefficient at `X^{k-1}` is `-k x`.
  have hc : algebraMap M L ((minpoly M x).coeff (k - 1)) = -x * k := by
    rw [← coeff_map, heq, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, Nat.sub_sub_self hk1, pow_one,
      Nat.choose_symm hk1, Nat.choose_one_right]
  have hkp : k = p := by
    by_contra hne
    have hlt : k < p := lt_of_le_of_ne hk hne
    have hk0 : (k : L) ≠ 0 := fun h0 =>
      Nat.not_dvd_of_pos_of_lt hk1 hlt ((CharP.cast_eq_zero_iff L p k).1 h0)
    refine hx ⟨-(minpoly M x).coeff (k - 1) / k, ?_⟩
    rw [map_div₀, map_neg, hc, map_natCast]
    field_simp
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic hdvd (by
    rw [hdeg, hkp, natDegree_X_pow_sub_C])).symm ▸ rfl

omit hp [CharP L p] in
/-- Step 2: a basis of `L` over `F` by products, and the powers of `x` as a basis of `F` over `M`. -/
theorem combine {F : Type*} [Field F] [Algebra M F] [Algebra F L] [IsScalarTower M F L] {x : F}
    (b : Basis (Fin p) M F) (hb : ∀ k, b k = x ^ (k : ℕ)) {n : ℕ} {y : Fin n → L} (hy : Gen F p y) :
    Gen M p (Fin.cons (algebraMap F L x) y : Fin (n + 1) → L) := by
  obtain ⟨c, hc⟩ := hy
  refine ⟨(b.smulTower c).reindex (Fin.consEquiv fun _ => Fin p), fun k => ?_⟩
  rw [Basis.reindex_apply, Basis.smulTower_apply, hb, hc, Fin.prod_univ_succ, Algebra.smul_def,
    map_pow]
  rfl

/-- The powers of `x ∉ M` are a basis of `M(x)`. -/
theorem power_basis (h : Powers M L p) {x : L} (hx : x ∉ Set.range (algebraMap M L)) :
    ∃ b : Basis (Fin p) M (IntermediateField.adjoin M {x}),
      ∀ k, b k = IntermediateField.AdjoinSimple.gen M x ^ (k : ℕ) := by
  obtain ⟨m, hm⟩ := h x
  have hmin := minimal hm hx
  have hint : IsIntegral M x := ⟨_, monic_X_pow_sub_C m hp.out.ne_zero, by simp [hm]⟩
  let B := IntermediateField.adjoin.powerBasis hint
  have hd : B.dim = p := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin, natDegree_X_pow_sub_C]
  exact ⟨B.basis.reindex (finCongr hd), fun k => by simp [B]⟩

omit hp [CharP L p] in
theorem Powers.up (h : Powers M L p) (F : IntermediateField M L) : Powers F L p := fun x => by
  obtain ⟨m, hm⟩ := h x
  exact ⟨algebraMap M F m, by rw [← hm]; rfl⟩

omit hp [CharP L p] in
theorem gen_empty (hs : Function.Surjective (algebraMap M L)) : Gen M p (Fin.elim0 : Fin 0 → L) := by
  let e : M ≃ₗ[M] L := LinearEquiv.ofBijective (Algebra.linearMap M L)
    ⟨(algebraMap M L).injective, hs⟩
  refine ⟨((Basis.singleton (Fin 0 → Fin p) M).map e), fun k => ?_⟩
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Basis.map_apply, Basis.singleton_apply]
  exact map_one (algebraMap M L)

end Steps

/-- Step 2 in one universe: choose generators one after another. -/
theorem generators_aux {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p] (d : ℕ) :
    ∀ (M : Subfield L), Powers M L p → FiniteDimensional M L → finrank M L = d →
      ∃ n, ∃ x : Fin n → L, Gen M p x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro M h hf hd
    by_cases hs : Function.Surjective (algebraMap M L)
    · exact ⟨0, _, gen_empty hs⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ Set.range (algebraMap M L) := by
        by_contra hc
        push Not at hc
        exact hs hc
      obtain ⟨b, hb⟩ := power_basis h hx
      let F := IntermediateField.adjoin M {x}
      have hmul := finrank_mul_finrank M F L
      have hF : finrank M F = p := by rw [finrank_eq_card_basis b, Fintype.card_fin]
      have hpos : 0 < finrank F L := finrank_pos
      have h2 := (Fact.out : p.Prime).two_le
      obtain ⟨n, y, hy⟩ := ih (finrank F L) (by nlinarith) F.toSubfield (h.up F)
        (inferInstanceAs (FiniteDimensional F L)) rfl
      exact ⟨n + 1, _, combine (F := F) b hb hy⟩

section Main
variable {M L : Type*} [Field M] [Field L] [Algebra M L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- Step 2: generators can be chosen beginning with any element outside `M`. -/
theorem generators_from [FiniteDimensional M L] (h : Powers M L p) {x : L}
    (hx : x ∉ Set.range (algebraMap M L)) :
    ∃ n, ∃ y : Fin n → L, Gen M p (Fin.cons x y : Fin (n + 1) → L) := by
  obtain ⟨b, hb⟩ := power_basis h hx
  let F := IntermediateField.adjoin M {x}
  obtain ⟨n, y, hy⟩ := generators_aux (finrank F L) F.toSubfield (h.up F)
    (inferInstanceAs (FiniteDimensional F L)) rfl
  exact ⟨n, y, combine (F := F) b hb hy⟩

/-- Step 2, part (a). -/
theorem generators [FiniteDimensional M L] (h : Powers M L p) :
    ∃ n, finrank M L = p ^ n ∧ ∃ x : Fin n → L, Gen M p x := by
  have key : ∃ n, ∃ x : Fin n → L, Gen M p x := by
    by_cases hs : Function.Surjective (algebraMap M L)
    · exact ⟨0, _, gen_empty hs⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ Set.range (algebraMap M L) := by
        by_contra hc
        push Not at hc
        exact hs hc
      obtain ⟨n, y, hy⟩ := generators_from h hx
      exact ⟨_, _, hy⟩
  obtain ⟨n, x, b, hb⟩ := key
  exact ⟨n, by simp [finrank_eq_card_basis b], x, b, hb⟩

section Values
variable {n : ℕ} {x : Fin n → L}

omit hp [CharP L p] in
theorem value_surjective (hx : Gen M p x) :
    Function.Surjective (MvPolynomial.aeval x : MvPolynomial (Fin n) M →ₐ[M] L) := by
  obtain ⟨b, hb⟩ := hx
  intro l
  refine ⟨∑ k, b.repr l k • ∏ i, MvPolynomial.X i ^ (k i : ℕ), ?_⟩
  conv_rhs => rw [← b.sum_repr l]
  simp [hb]

/-- The ideal of the equations `X_i^p = x_i^p`. -/
noncomputable def relations (m : Fin n → M) (p : ℕ) : Ideal (MvPolynomial (Fin n) M) :=
  Ideal.span (Set.range fun i => MvPolynomial.X i ^ p - MvPolynomial.C (m i))

/-- Step 3: modulo the relations every polynomial is a combination of the `p^n` reduced products. -/
theorem reduce (m : Fin n → M) (g : MvPolynomial (Fin n) M) :
    ∃ c : (Fin n → Fin p) → M,
      g - ∑ k, c k • ∏ i, MvPolynomial.X i ^ (k i : ℕ) ∈ relations m p := by
  classical
  have hpos : 0 < p := hp.out.pos
  induction g using MvPolynomial.induction_on' with
  | monomial e a =>
    let k₀ : Fin n → Fin p := fun i => ⟨e i % p, Nat.mod_lt _ hpos⟩
    refine ⟨Pi.single k₀ (a * ∏ i, m i ^ (e i / p)), ?_⟩
    have hs : ∑ k, (Pi.single k₀ (a * ∏ i, m i ^ (e i / p)) : (Fin n → Fin p) → M) k •
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) M) ^ (k i : ℕ) =
        MvPolynomial.C (a * ∏ i, m i ^ (e i / p)) * ∏ i, MvPolynomial.X i ^ (e i % p) := by
      rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same,
        MvPolynomial.smul_eq_C_mul]
    rw [hs, ← Ideal.Quotient.eq, MvPolynomial.monomial_eq]
    have hX : ∀ i, Ideal.Quotient.mk (relations m p) (MvPolynomial.X i) ^ p =
        Ideal.Quotient.mk (relations m p) (MvPolynomial.C (m i)) := fun i => by
      rw [← map_pow]
      exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [map_mul, map_prod, map_pow, mul_assoc]
    rw [← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hX, ← pow_mul, ← pow_add, Nat.div_add_mod]
  | add f g hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hg
    refine ⟨c + d, ?_⟩
    have := Ideal.add_mem _ hc hd
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    convert this using 1
    ring

omit [CharP L p] in
/-- Step 3: `L` is the polynomial ring modulo the relations. -/
theorem kernel (hx : Gen M p x) {m : Fin n → M} (hm : ∀ i, algebraMap M L (m i) = x i ^ p)
    {g : MvPolynomial (Fin n) M} (hg : MvPolynomial.aeval x g = 0) : g ∈ relations m p := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨c, hc⟩ := reduce (p := p) m g
  have hker : ∀ f ∈ relations m p, MvPolynomial.aeval x f = 0 := by
    have : relations m p ≤ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) M →ₐ[M] L).toRingHom := by
      rw [relations, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker, hm]
    exact fun f hf => this hf
  have h0 : ∑ k, c k • b k = 0 := by
    have := hker _ hc
    rw [map_sub, hg, zero_sub, neg_eq_zero] at this
    simpa [hb] using this
  have hc0 : ∀ k, c k = 0 := Fintype.linearIndependent_iff.1 b.linearIndependent c h0
  simpa [hc0] using hc

/-- Step 3: the map `g ↦ ∑ y_i ∂g/∂X_i (x)`. -/
noncomputable def gradient (x y : Fin n → L) : MvPolynomial (Fin n) M →ₗ[M] L :=
  ∑ i, (LinearMap.mulLeft M (y i)) ∘ₗ (MvPolynomial.aeval x).toLinearMap ∘ₗ
    (MvPolynomial.pderiv i).toLinearMap

omit hp [CharP L p] in
theorem gradient_apply (x y : Fin n → L) (g : MvPolynomial (Fin n) M) :
    gradient x y g = ∑ i, y i * MvPolynomial.aeval x (MvPolynomial.pderiv i g) := by
  simp [gradient]

omit hp [CharP L p] in
theorem gradient_mul (x y : Fin n → L) (f g : MvPolynomial (Fin n) M) :
    gradient x y (f * g) =
      MvPolynomial.aeval x f * gradient x y g + MvPolynomial.aeval x g * gradient x y f := by
  simp only [gradient_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  ring

omit hp in
theorem gradient_relations {m : Fin n → M} (hm : ∀ i, algebraMap M L (m i) = x i ^ p)
    (y : Fin n → L) {g : MvPolynomial (Fin n) M} (hg : g ∈ relations m p) :
    MvPolynomial.aeval x g = 0 ∧ gradient x y g = 0 := by
  classical
  refine Submodule.span_induction (p := fun g _ => MvPolynomial.aeval x g = 0 ∧ gradient x y g = 0)
    ?_ ⟨map_zero _, map_zero _⟩ (fun f g _ _ hf hg => ?_) (fun a g _ hg => ?_) hg
  · rintro _ ⟨i, rfl⟩
    refine ⟨by simp [hm], ?_⟩
    rw [gradient_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Derivation.leibniz_pow]
  · exact ⟨by rw [map_add, hf.1, hg.1, add_zero], by rw [map_add, hf.2, hg.2, add_zero]⟩
  · rw [smul_eq_mul, map_mul, gradient_mul, hg.1, hg.2]
    simp

omit hp [CharP L p] in
theorem adjoin_top (hx : Gen M p x) : Algebra.adjoin M (Set.range x) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  exact value_surjective hx

/-- Step 3, part (b): the values on the generators can be prescribed. -/
theorem prescribe (h : Powers M L p) (hx : Gen M p x) (y : Fin n → L) :
    ∃! D : Derivation M L L, ∀ i, D (x i) = y i := by
  choose m hm using fun i => h (x i)
  let φ : MvPolynomial (Fin n) M →ₗ[M] L := (MvPolynomial.aeval x).toLinearMap
  have hφ : Function.Surjective φ := value_surjective hx
  have hk : φ.ker ≤ (gradient x y).ker := fun g hg =>
    (gradient_relations hm y (kernel hx hm hg)).2
  let D₀ : L →ₗ[M] L := (φ.ker.liftQ (gradient x y) hk) ∘ₗ
    (φ.quotKerEquivOfSurjective hφ).symm.toLinearMap
  have hD : ∀ g, D₀ (MvPolynomial.aeval x g) = gradient x y g := fun g => by
    have : (φ.quotKerEquivOfSurjective hφ).symm (φ g) = φ.ker.mkQ g := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change (φ.ker.liftQ (gradient x y) hk) ((φ.quotKerEquivOfSurjective hφ).symm (φ g)) = _
    rw [this]; rfl
  let D : Derivation M L L := Derivation.mk' D₀ fun a b => by
    obtain ⟨f, rfl⟩ := value_surjective hx a
    obtain ⟨g, rfl⟩ := value_surjective hx b
    rw [← map_mul, hD, hD, hD, gradient_mul]; rfl
  refine ⟨D, fun i => ?_, fun E hE => ?_⟩
  · classical
    have := hD (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, gradient_apply] at this
    refine this.trans ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [MvPolynomial.pderiv_X_of_ne hj.symm])
      (by simp)]
    simp
  · refine Derivation.ext_of_adjoin_eq_top _ (adjoin_top hx) ?_
    rintro _ ⟨i, rfl⟩
    rw [hE]
    classical
    have := hD (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, gradient_apply] at this
    refine (this.trans ?_).symm
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [MvPolynomial.pderiv_X_of_ne hj.symm])
      (by simp)]
    simp

/-- The values on the generators, as an isomorphism of spaces over `L`. -/
noncomputable def values (h : Powers M L p) (hx : Gen M p x) : Derivation M L L ≃ₗ[L] (Fin n → L) :=
  LinearEquiv.ofBijective
    { toFun := fun D i => D (x i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun _ E hDE => (prescribe h hx fun i => E (x i)).unique (fun i => congrFun hDE i) fun _ => rfl,
      fun y => (prescribe h hx y).exists.imp fun _ hD => funext hD⟩

/-- Step 3: the dimension of the space of derivations. -/
theorem dimension (h : Powers M L p) (hx : Gen M p x) : finrank L (Derivation M L L) = n := by
  rw [(values h hx).finrank_eq, finrank_fin_fun]

end Values

/-- Step 4, part (c): the common zeros of all derivations are the elements of `M`. -/
theorem zeros [FiniteDimensional M L] (h : Powers M L p) (x : L) :
    (∀ D : Derivation M L L, D x = 0) ↔ x ∈ Set.range (algebraMap M L) := by
  constructor
  · intro hD
    by_contra hx
    obtain ⟨n, y, hy⟩ := generators_from h hx
    obtain ⟨_, hD1, -⟩ := prescribe h hy (Fin.cons 1 0)
    exact one_ne_zero ((hD1 0).symm.trans (hD _))
  · rintro ⟨m, rfl⟩ D
    exact D.map_algebraMap m

/-- `fld.inseparable.derivations.proof`. (a) The degree and a basis of products, (b) prescribed
values and the dimension, (c) the common zeros. -/
theorem derivations [FiniteDimensional M L] (h : Powers M L p) :
    (∃ n, finrank M L = p ^ n ∧ ∃ x : Fin n → L, Gen M p x) ∧
    (∀ {n : ℕ} {x : Fin n → L}, Gen M p x →
      (∀ y : Fin n → L, ∃! D : Derivation M L L, ∀ i, D (x i) = y i) ∧
      finrank L (Derivation M L L) = n) ∧
    ∀ x : L, x ∈ Set.range (algebraMap M L) ↔ ∀ D : Derivation M L L, D x = 0 :=
  ⟨generators h, fun hx => ⟨prescribe h hx, dimension h hx⟩, fun x => (zeros h x).symm⟩

end Main
end Arche.Lessons.MissingAlgebra.Descent.Derivations
