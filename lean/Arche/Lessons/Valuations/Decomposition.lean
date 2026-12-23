import Arche.Lessons.Valuations.DecompositionTransitive
import Arche.Lessons.Galois.Primitive

/-! The decomposition group of a prime ideal and the Galois group of its residue field. -/

namespace Arche.Lessons.Valuations.Decomposition
open Module Polynomial
open scoped nonZeroDivisors

variable (R K : Type*) {L : Type*} (S : Type*) [CommRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [CommRing S] [Algebra R S] [Algebra S L]
  [IsScalarTower R S L] [IsIntegralClosure S R L] [FiniteDimensional K L]

variable (L) in
/-- The decomposition group `D = {σ ∈ G : σ(Q) = Q}`. -/
noncomputable def decomposition (Q : Ideal S) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | image R K S σ Q = Q}
  mul_mem' {σ τ} hσ hτ := by
    rw [Set.mem_ofPred_eq] at *; rw [image_mul, hτ, hσ]
  one_mem' := image_one R K S Q
  inv_mem' {σ} hσ := by
    rw [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hσ]
    rw [← image_mul, inv_mul_cancel, image_one]

lemma mem_decomposition (Q : Ideal S) (σ : L ≃ₐ[K] L) :
    σ ∈ decomposition R K L S Q ↔ image R K S σ Q = Q := Iff.rfl

/-- Step 2. `|G| = |D| g`, as `G` permutes the `g` prime ideals above `P` transitively. -/
lemma card_decomposition {ι : Type*} [Fintype ι] (Q : ι → Ideal S) (inj : Function.Injective Q)
    (trans : ∀ i j, ∃ σ : L ≃ₐ[K] L, image R K S σ (Q i) = Q j)
    (perm : ∀ (σ : L ≃ₐ[K] L) i, ∃ j, image R K S σ (Q i) = Q j) (i : ι) :
    Fintype.card ι * Nat.card (decomposition R K L S (Q i)) = Nat.card (L ≃ₐ[K] L) := by
  let _ : MulAction (L ≃ₐ[K] L) (Ideal S) :=
    { smul := fun σ I => image R K S σ I
      one_smul := image_one R K S
      mul_smul := image_mul R K S }
  have stab : MulAction.stabilizer (L ≃ₐ[K] L) (Q i) = decomposition R K L S (Q i) :=
    Subgroup.ext fun σ => Iff.rfl
  have orb : MulAction.orbit (L ≃ₐ[K] L) (Q i) = Set.range Q := by
    ext I
    constructor
    · rintro ⟨σ, rfl⟩
      obtain ⟨j, hj⟩ := perm σ i
      exact ⟨j, hj.symm⟩
    · rintro ⟨j, rfl⟩; exact trans i j
  have := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (L ≃ₐ[K] L) (Q i))
  rwa [Nat.card_prod, stab, orb, Nat.card_congr (Equiv.ofInjective Q inj).symm,
    Nat.card_eq_fintype_card] at this

section residue
variable [IsDedekindDomain R] [IsGalois K L]

/-- Step 2. `∏ (X - σ(β))` has its coefficients in `R`. -/
lemma poly (β : S) : ∃ F : R[X], F.map (algebraMap R S) =
    ∏ σ : L ≃ₐ[K] L, (X - C (act R K S σ β)) := by
  refine (mem_lifts (f := algebraMap R S) _).mp ((lifts_iff_coeff_lifts _).mpr fun n => ?_)
  refine fixed_mem R K (L := L) S _ fun τ => ?_
  have : (∏ σ : L ≃ₐ[K] L, (X - C (act R K S σ β))).map (act R K S τ : S →+* S) =
      ∏ σ : L ≃ₐ[K] L, (X - C (act R K S σ β)) := by
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    rw [Polynomial.map_sub, map_X, map_C, Equiv.coe_mulLeft, act_mul]; rfl
  exact (coeff_map (act R K S τ : S →+* S) n).symm.trans (congrArg (fun F : S[X] => F.coeff n) this)

variable {k l : Type*} [Field k] [Field l] [Algebra k l] (p : R →+* k) (q : S →+* l)
  (hq : Function.Surjective q) (compat : ∀ r, algebraMap k l (p r) = q (algebraMap R S r))

include compat in
/-- Step 2. Modulo `Q` the polynomial has its coefficients in `k`. -/
lemma residue_poly (β : S) : ∃ F : k[X], F.map (algebraMap k l) =
    ∏ σ : L ≃ₐ[K] L, (X - C (q (act R K S σ β))) := by
  obtain ⟨F, hF⟩ := poly R K (L := L) S β
  refine ⟨F.map p, ?_⟩
  have : (algebraMap k l).comp p = q.comp (algebraMap R S) := RingHom.ext compat
  rw [Polynomial.map_map, this, ← Polynomial.map_map, hF, Polynomial.map_prod]
  simp

omit [IsDedekindDomain R] [IsGalois K L] in
lemma prod_ne_zero (β : S) : ∏ σ : L ≃ₐ[K] L, (X - C (q (act R K S σ β))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

variable (L) in
include K L compat hq in
/-- Step 2. The minimal polynomials over `k` of the elements of `l` have all their roots in `l`, so
`l` is a Galois extension of `k`. -/
lemma residue_galois [Algebra.IsSeparable k l] : IsGalois k l := by
  refine isGalois_iff.mpr ⟨inferInstance, normal_iff.mpr fun b => ?_⟩
  obtain ⟨β, rfl⟩ := hq b
  refine ⟨Algebra.IsSeparable.isIntegral k _, ?_⟩
  obtain ⟨F, hF⟩ := residue_poly R K (L := L) S p q compat β
  have root : aeval (q β) F = 0 := by
    rw [aeval_def, ← eval_map, hF, eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    rw [act_one]; simp
  refine Splits.of_dvd (g := F.map (algebraMap k l)) ?_ (hF ▸ prod_ne_zero R K S q β)
    (Polynomial.map_dvd _ (minpoly.dvd k _ root))
  rw [hF]
  exact Splits.prod fun σ _ => Splits.X_sub_C _

include compat hq in
/-- Step 2. Each `τ ∈ Gal(l/k)` is induced by some `σ ∈ D`. -/
lemma residue_surjective [FiniteDimensional k l] [Algebra.IsSeparable k l] (Q : Ideal S)
    (hQ : Q.IsMaximal) (ker : ∀ s, q s = 0 ↔ s ∈ Q)
    (φ : decomposition R K L S Q →* (l ≃ₐ[k] l)) (hφ : ∀ σ s, φ σ (q s) = q (act R K S σ.1 s)) :
    Function.Surjective φ := by
  classical
  intro τ
  -- A primitive element `a ≠ 0`.
  obtain ⟨a, a0, ha⟩ : ∃ a : l, a ≠ 0 ∧ IntermediateField.adjoin k {a} = ⊤ := by
    obtain ⟨a, ha⟩ := Galois.Primitive.exceptions k l Set.univ (IntermediateField.adjoin_univ k l)
      fun x _ => Algebra.IsSeparable.isSeparable k x
    by_cases h : a = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [IntermediateField.adjoin_one, ← ha, h, IntermediateField.adjoin_zero]
    · exact ⟨a, h, ha⟩
  obtain ⟨a₁, ha₁⟩ := hq a
  -- The element `α` of the Chinese remainder theorem.
  obtain ⟨α, hα, away⟩ : ∃ α : S, q α = a ∧
      ∀ σ ∉ decomposition R K L S Q, α ∈ image R K S σ Q := by
    let s := Finset.univ.filter fun σ : L ≃ₐ[K] L => σ ∉ decomposition R K L S Q
    have co : IsCoprime Q (∏ σ ∈ s, image R K S σ Q) := IsCoprime.prod_right fun σ hσ =>
      Ideal.isCoprime_iff_sup_eq.mpr (hQ.coprime_of_ne (image_maximal R K S σ Q hQ)
        fun h => (Finset.mem_filter.mp hσ).2 h.symm)
    obtain ⟨x, hx, y, hy, e⟩ := Ideal.isCoprime_iff_exists.mp co
    refine ⟨y * a₁, ?_, fun σ hσ => ?_⟩
    · rw [map_mul, ha₁, eq_sub_of_add_eq' e, map_sub, map_one, (ker x).mpr hx, sub_zero, one_mul]
    · have le : ∏ σ ∈ s, image R K S σ Q ≤ image R K S σ Q := Ideal.le_of_dvd
        (Finset.dvd_prod_of_mem (fun σ : L ≃ₐ[K] L => image R K S σ Q)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩))
      exact Ideal.mul_mem_right _ _ (le hy)
  -- `σ(α) ∈ Q` for `σ ∉ D`.
  have vanish (σ : L ≃ₐ[K] L) (hσ : σ ∉ decomposition R K L S Q) : q (act R K S σ α) = 0 := by
    have := away σ⁻¹ fun h => hσ (inv_mem_iff.mp h)
    rw [← act_inv R K S σ⁻¹ α, inv_inv, act_mem] at this
    exact (ker _).mpr this
  -- `τ(a)` is a root of the polynomial of `α`, and it is not `0`.
  obtain ⟨F, hF⟩ := residue_poly R K (L := L) S p q compat α
  have root : aeval a F = 0 := by
    rw [aeval_def, ← eval_map, hF, eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    rw [act_one, hα]; simp
  have root' : ∏ σ : L ≃ₐ[K] L, (τ a - q (act R K S σ α)) = 0 := by
    have : aeval (τ a) F = 0 := by
      rw [← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, root, map_zero]
    rw [aeval_def, ← eval_map, hF, eval_prod] at this
    simpa using this
  obtain ⟨σ, -, hσ⟩ := Finset.prod_eq_zero_iff.mp root'
  have hσ := sub_eq_zero.mp hσ
  have σD : σ ∈ decomposition R K L S Q := by
    by_contra h
    rw [vanish σ h] at hσ
    exact a0 (τ.map_eq_zero_iff.mp hσ)
  refine ⟨⟨σ, σD⟩, ?_⟩
  -- The automorphism induced by `σ` and `τ` agree at `a`, so they agree on `l = k(a)`.
  have fix : (τ⁻¹ * φ ⟨σ, σD⟩) a = a := by
    rw [AlgEquiv.mul_apply, ← hα, hφ, ← hσ, hα]
    exact τ.symm_apply_apply a
  have all : IntermediateField.adjoin k {a} ≤
      IntermediateField.fixedField (Subgroup.zpowers (τ⁻¹ * φ ⟨σ, σD⟩)) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    intro g hg
    have le : Subgroup.zpowers (τ⁻¹ * φ ⟨σ, σD⟩) ≤ MulAction.stabilizer (l ≃ₐ[k] l) a :=
      (Subgroup.zpowers_le).mpr fix
    exact le hg
  rw [ha] at all
  have one : τ⁻¹ * φ ⟨σ, σD⟩ = 1 := AlgEquiv.ext fun x =>
    (IntermediateField.mem_fixedField_iff _ x).mp (all trivial) _ (Subgroup.mem_zpowers _)
  exact (inv_mul_eq_one.mp one).symm

end residue

attribute [local instance] Ideal.Quotient.field

/-- `ring.valuations.galois.proof`, parts (a) and (b). The setting is that of
`ring.valuations.extension`: `S` is the integral closure of `R` in `L`, and `PS = ∏ Q_i ^ (e_i)` with
different prime ideals `Q_i` and `e_i ≠ 0`. The group `G` acts on `S` by restriction (`act`), and
`image σ Q` is the ideal `σ(Q)`. The map `φ` from the decomposition group to the Galois group of the
residue field sends `σ` to the map of the classes of `σ`; its kernel is the inertia group. -/
theorem galois (R K L S : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L] [CommRing S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L]
    (P : Ideal R) (hP : P ≠ ⊥) (prime : P.IsPrime) {ι : Type*} [Fintype ι] (Q : ι → Ideal S)
    (e : ι → ℕ) (hQ : ∀ i, (Q i).IsPrime) (inj : Function.Injective Q) (he : ∀ i, e i ≠ 0)
    (prod : P.map (algebraMap R S) = ∏ i, Q i ^ e i) :
    ∃ (_ : P.IsMaximal) (_ : ∀ i, (Q i).IsMaximal) (_ : ∀ i, (Q i).LiesOver P),
      ((∀ (σ : L ≃ₐ[K] L) i, ∃ j, image R K S σ (Q i) = Q j) ∧
        (∀ i j, ∃ σ : L ≃ₐ[K] L, image R K S σ (Q i) = Q j) ∧
        ∃ e₀ f₀ : ℕ, (∀ i, e i = e₀ ∧ finrank (R ⧸ P) (S ⧸ Q i) = f₀) ∧
          finrank K L = e₀ * f₀ * Fintype.card ι) ∧
      ∀ i, Algebra.IsSeparable (R ⧸ P) (S ⧸ Q i) →
        Nat.card (decomposition R K L S (Q i)) = e i * finrank (R ⧸ P) (S ⧸ Q i) ∧
        IsGalois (R ⧸ P) (S ⧸ Q i) ∧
        ∃ φ : decomposition R K L S (Q i) →* ((S ⧸ Q i) ≃ₐ[R ⧸ P] (S ⧸ Q i)),
          (∀ σ s, φ σ (Ideal.Quotient.mk (Q i) s) = Ideal.Quotient.mk (Q i) (act R K S σ.1 s)) ∧
          Function.Surjective φ ∧ Nat.card φ.ker = e i := by
  obtain ⟨⟨fin, ded, -⟩, ext⟩ := Extension.extension R K L S
  obtain ⟨above, ne, lies, sum⟩ := ext P hP prime Q e hQ inj he prod
  have max : P.IsMaximal := prime.isMaximal hP
  have injR : Function.Injective (algebraMap R S) := by
    have h : Function.Injective (algebraMap R L) := by
      rw [IsScalarTower.algebraMap_eq R K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
    rw [IsScalarTower.algebraMap_eq R S L, RingHom.coe_comp] at h
    exact h.of_comp
  have Q0 (i) : Q i ≠ ⊥ := fun h => hP (by
    rw [← ((above _).mp ⟨i, rfl⟩).2, h, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp injR)
  have Qmax (i) : (Q i).IsMaximal := (hQ i).isMaximal (Q0 i)
  -- Step 1.
  have perm (σ : L ≃ₐ[K] L) (i) : ∃ j, image R K S σ (Q i) = Q j := by
    obtain ⟨j, hj⟩ := (above (image R K S σ (Q i))).mpr
      ⟨(image_maximal R K S σ _ (Qmax i)).isPrime, by
        ext r
        rw [Ideal.mem_comap, ← (act R K S σ).commutes r, act_mem, ← Ideal.mem_comap,
          ((above _).mp ⟨i, rfl⟩).2]⟩
    exact ⟨j, hj.symm⟩
  have trans (i j) : ∃ σ : L ≃ₐ[K] L, image R K S σ (Q i) = Q j :=
    transitive R K S P (Q i) (Q j) (Qmax i) (Qmax j) ((above _).mp ⟨i, rfl⟩).2
      ((above _).mp ⟨j, rfl⟩).2
  have ee (i j) : e i = e j :=
    let ⟨σ, h⟩ := trans i j
    exponents R K S P Q e hQ Q0 inj prod σ i j h
  have ff (i j) : finrank (R ⧸ P) (S ⧸ Q i) = finrank (R ⧸ P) (S ⧸ Q j) :=
    let ⟨σ, h⟩ := trans i j
    degrees R K S P (Q i) (Q j) σ h
  have n (i) : finrank K L = e i * finrank (R ⧸ P) (S ⧸ Q i) * Fintype.card ι := by
    rw [← sum, Finset.sum_congr rfl fun j _ => by rw [ee j i, ff j i], Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm]
  refine ⟨max, Qmax, lies, ⟨perm, trans, ?_⟩, fun i sep => ?_⟩
  · obtain ⟨i⟩ := ne
    exact ⟨e i, finrank (R ⧸ P) (S ⧸ Q i), fun j => ⟨ee j i, ff j i⟩, n i⟩
  -- Step 2.
  have card : Nat.card (decomposition R K L S (Q i)) = e i * finrank (R ⧸ P) (S ⧸ Q i) := by
    have h := card_decomposition R K S Q inj trans perm i
    rw [IsGalois.card_aut_eq_finrank, n i, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos h
  have surj : Function.Surjective (Ideal.Quotient.mk (Q i)) := Ideal.Quotient.mk_surjective
  have gal : IsGalois (R ⧸ P) (S ⧸ Q i) :=
    residue_galois R K L S (Ideal.Quotient.mk P) (Ideal.Quotient.mk (Q i)) surj fun _ => rfl
  let φ : decomposition R K L S (Q i) →* ((S ⧸ Q i) ≃ₐ[R ⧸ P] (S ⧸ Q i)) := MonoidHom.mk'
    (fun σ => Ideal.Quotient.algEquivOfEqMap P (act R K S σ.1) σ.2.symm) fun σ τ => by
      ext x
      obtain ⟨s, rfl⟩ := surj x
      exact congrArg (Ideal.Quotient.mk (Q i)) (act_mul R K S σ.1 τ.1 s)
  have hφ (σ s) : φ σ (Ideal.Quotient.mk (Q i) s) = Ideal.Quotient.mk (Q i) (act R K S σ.1 s) := rfl
  have fin' : FiniteDimensional (R ⧸ P) (S ⧸ Q i) := inferInstance
  have φs : Function.Surjective φ := residue_surjective R K S (Ideal.Quotient.mk P)
    (Ideal.Quotient.mk (Q i)) surj (fun _ => rfl) (Q i) (Qmax i)
    (fun _ => Ideal.Quotient.eq_zero_iff_mem) φ hφ
  refine ⟨card, gal, φ, hφ, φs, ?_⟩
  have h := φ.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ φs).toEquiv,
    IsGalois.card_aut_eq_finrank, card, mul_comm] at h
  exact (Nat.eq_of_mul_eq_mul_left finrank_pos h).symm

end Arche.Lessons.Valuations.Decomposition
