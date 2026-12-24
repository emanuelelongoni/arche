import Arche.Lessons.Transcendental.Degree
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A bijection of bases extends to closed fields (`fld.transcendental.closed-extension.proof`)

A pair `(E, φ)` of the proof is an element of Mathlib's order `IntermediateField.Lifts K L M`:
a field `K ⊆ E ⊆ L` with a homomorphism `E → M` over `K`, where `K` acts on `M` through `σ`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Transcendental.ClosedExtension

open IntermediateField Polynomial Arche.Lessons.Transcendental.Basis

universe u u' v w

section
variable {K : Type u} {L : Type v} {M : Type w} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M]

/-- Step 1. A matching of independent sets gives a homomorphism on `K(B)`: both `K(B)` and its
image are fields of rational functions. -/
theorem start {B : Set L} (hB : AlgebraicIndependent K ((↑) : B → L)) {y : B → M}
    (hy : AlgebraicIndependent K y) :
    ∃ φ : adjoin K B →ₐ[K] M, ∀ b : B, φ ⟨b, subset_adjoin K B b.2⟩ = y b := by
  have hr : adjoin K B = adjoin K (Set.range ((↑) : B → L)) := by rw [Subtype.range_coe]
  let ψ := IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial B K))
    (algebraicIndependent_iff_injective_aeval.mp hy)
  refine ⟨(ψ.comp hB.reprField).comp (equivOfEq hr).toAlgHom, fun b => ?_⟩
  have h : hB.reprField (equivOfEq hr ⟨b, subset_adjoin K B b.2⟩) =
      algebraMap (MvPolynomial B K) _ (MvPolynomial.X b) := by
    apply hB.aevalEquivField.injective
    refine (hB.aevalEquivField.apply_symm_apply _).trans (Subtype.ext ?_)
    rw [hB.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
    rfl
  change ψ (hB.reprField (equivOfEq hr ⟨b, subset_adjoin K B b.2⟩)) = y b
  rw [h]
  simp [ψ]

/-- Step 2. Zorn's lemma gives a largest pair above a given one. -/
theorem exists_maximal (x : Lifts K L M) : ∃ m : Lifts K L M, x ≤ m ∧ IsMax m :=
  zorn_le_nonempty_Ici₀ x (fun c _ hc _ _ => Lifts.exists_upper_bound c hc) x le_rfl

/-- Step 3. If `y` is algebraic over `E` and `M` is closed, the pair `(E, φ)` extends to
`E(y)`: send `y` to a root of the transported minimal polynomial. -/
theorem extend [IsAlgClosed M] (x : Lifts K L M) {y : L} (hy : IsAlgebraic x.carrier y) :
    ∃ x' : Lifts K L M, x ≤ x' ∧ y ∈ x'.carrier := by
  let f := minpoly x.carrier y
  let φ : x.carrier →+* M := x.emb.toRingHom
  have hint : IsIntegral x.carrier y := hy.isIntegral
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eval₂_eq_zero φ f (minpoly.degree_pos hint).ne'
  -- `g(y) ↦ g^φ(z)`
  let e := adjoinRootEquivAdjoin x.carrier hint
  let ψ : x.carrier⟮y⟯ →+* M := (AdjoinRoot.lift φ z hz).comp e.symm.toRingEquiv.toRingHom
  have hψ : ∀ a : x.carrier, ψ (algebraMap x.carrier x.carrier⟮y⟯ a) = x.emb a := by
    intro a
    change AdjoinRoot.lift φ z hz (e.symm (algebraMap _ _ a)) = _
    rw [e.symm.commutes]
    exact AdjoinRoot.lift_of hz
  let E' : IntermediateField K L := x.carrier⟮y⟯.restrictScalars K
  let ψ' : E' →ₐ[K] M := { ψ with
    commutes' := fun k => (hψ (algebraMap K x.carrier k)).trans (x.emb.commutes k) }
  refine ⟨⟨E', ψ'⟩, Lifts.le_iff.mpr ⟨fun a ha => ?_, AlgHom.ext fun a => hψ a⟩, ?_⟩
  · exact IntermediateField.algebraMap_mem x.carrier⟮y⟯ ⟨a, ha⟩
  · exact mem_adjoin_simple_self x.carrier y

/-- Steps 2 and 3. A homomorphism on a field over which `L` is algebraic extends to `L`. -/
theorem extend_all [IsAlgClosed M] {F : IntermediateField K L} (hF : ∀ y : L, IsAlgebraic F y)
    (φ₀ : F →ₐ[K] M) : ∃ τ : L →ₐ[K] M, ∀ a : F, τ a = φ₀ a := by
  obtain ⟨m, hm, hmax⟩ := exists_maximal (⟨F, φ₀⟩ : Lifts K L M)
  obtain ⟨hle, hemb⟩ := Lifts.le_iff.mp hm
  have htop : ∀ y : L, y ∈ m.carrier := by
    intro y
    have hy : IsAlgebraic m.carrier y := Degree.isAlgebraic_through (K := K)
      (E := m.carrier) (R := F)
      (fun r => isAlgebraic_algebraMap (⟨r, hle r.2⟩ : m.carrier)) (hF y)
    obtain ⟨m', hm', hym'⟩ := extend m hy
    exact (Lifts.le_iff.mp (hmax hm')).1 hym'
  refine ⟨m.emb.comp ((IntermediateField.inclusion (E := ⊤) fun y _ => htop y).comp
    topEquiv.symm.toAlgHom), fun a => ?_⟩
  exact DFunLike.congr_fun hemb a

/-- Step 4. An algebraic element over an algebraically closed field lies in this field. -/
theorem mem_of_isAlgebraic {R : IntermediateField K M} [IsAlgClosed R] {m : M}
    (hm : IsAlgebraic R m) : m ∈ R := by
  have hd := IsAlgClosed.degree_eq_one_of_irreducible R (minpoly.irreducible hm.isIntegral)
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one R m hd
  exact hr ▸ r.2

end

/-- Step 4. A field that is isomorphic to an algebraically closed field is algebraically closed. -/
theorem isAlgClosed_of_equiv {R : Type v} {S : Type w} [Field R] [Field S] [IsAlgClosed R]
    (e : R ≃+* S) : IsAlgClosed S := by
  refine IsAlgClosed.of_exists_root S fun p _ hp => ?_
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_eval₂_eq_zero e.symm.toRingHom p hp.degree_pos.ne'
  refine ⟨e r, e.symm.injective ?_⟩
  rw [map_zero, ← hr, ← Polynomial.eval₂_id]
  change e.symm.toRingHom _ = _
  rw [Polynomial.hom_eval₂]
  simp

/-- `fld.transcendental.closed-extension.proof`. An isomorphism `σ : K → K'` and a bijection
`β : B → C` of transcendence bases extend to an isomorphism of the algebraically closed fields
`L ⊇ K` and `M ⊇ K'`. -/
theorem closed_extension {K : Type u} {K' : Type u'} {L : Type v} {M : Type w}
    [Field K] [Field K'] [Field L] [Field M] [Algebra K L] [Algebra K' M]
    [IsAlgClosed L] [IsAlgClosed M] {B : Set L} {C : Set M}
    (hB : IsTranscendenceBasis K ((↑) : B → L)) (hC : IsTranscendenceBasis K' ((↑) : C → M))
    (σ : K ≃+* K') (β : B ≃ C) :
    ∃ τ : L ≃+* M, (∀ a : K, τ (algebraMap K L a) = algebraMap K' M (σ a)) ∧
      ∀ b : B, τ b = β b := by
  obtain ⟨hBi, hBa⟩ := isBasis_iff.mp hB
  obtain ⟨hCi, hCa⟩ := isBasis_iff.mp hC
  -- `K` acts on `M` through `σ`
  let : Algebra K M := ((algebraMap K' M).comp σ.toRingHom).toAlgebra
  have hσ : ∀ a : K, algebraMap K M a = algebraMap K' M (σ a) := fun _ => rfl
  have hy : AlgebraicIndependent K (fun b : B => (β b : M)) := by
    refine algebraicIndependent_iff.mpr fun p hp => ?_
    have h := algebraicIndependent_iff.mp (hCi.comp β β.injective)
      (MvPolynomial.map σ.toRingHom p) (by
        rw [← hp, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
        rfl)
    exact (map_eq_zero_iff _ (MvPolynomial.map_injective _ σ.injective)).mp h
  obtain ⟨φ₀, hφ₀⟩ := start hBi hy
  obtain ⟨τ, hτ⟩ := extend_all hBa φ₀
  have hτb : ∀ b : B, τ b = β b := fun b => (hτ ⟨b, subset_adjoin K B b.2⟩).trans (hφ₀ b)
  -- Step 4
  have hsurj : Function.Surjective τ := by
    intro m
    have : IsAlgClosed τ.fieldRange :=
      isAlgClosed_of_equiv (AlgEquiv.ofInjectiveField τ).toRingEquiv
    have hsub : ∀ c ∈ adjoin K' C, c ∈ τ.fieldRange := by
      intro c hc
      induction hc using adjoin_induction with
      | mem c hc => exact ⟨β.symm ⟨c, hc⟩, by simp [hτb]⟩
      | algebraMap k => exact ⟨algebraMap K L (σ.symm k), by simp [hσ]⟩
      | add a b _ _ ha hb => exact add_mem ha hb
      | inv a _ ha => exact inv_mem ha
      | mul a b _ _ ha hb => exact mul_mem ha hb
    exact mem_of_isAlgebraic (Degree.isAlgebraic_through τ.fieldRange (R := adjoin K' C)
      (fun r => isAlgebraic_algebraMap (⟨r, hsub r r.2⟩ : τ.fieldRange)) (hCa m))
  exact ⟨RingEquiv.ofBijective τ ⟨τ.toRingHom.injective, hsurj⟩, fun a => τ.commutes a, hτb⟩

/-- The case of empty bases: two algebraic closures of `K` are isomorphic over `K`. -/
theorem algebraic_closures {K : Type u} {L : Type v} {M : Type w} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [IsAlgClosed L] [IsAlgClosed M]
    (hL : ∀ x : L, IsAlgebraic K x) (hM : ∀ x : M, IsAlgebraic K x) :
    Nonempty (L ≃ₐ[K] M) := by
  have h : ∀ {N : Type _} [Field N] [Algebra K N], (∀ x : N, IsAlgebraic K x) →
      IsTranscendenceBasis K ((↑) : ↥(∅ : Set N) → N) := fun h =>
    isBasis_iff.mpr ⟨algebraicIndependent_empty, fun x => (h x).tower_top _⟩
  have h' : IsTranscendenceBasis K ((↑) : ↥(∅ : Set M) → M) :=
    isBasis_iff.mpr ⟨algebraicIndependent_empty, fun x => (hM x).tower_top _⟩
  obtain ⟨τ, hτ, -⟩ := closed_extension (h hL) h' (RingEquiv.refl K) (Equiv.equivOfIsEmpty _ _)
  exact ⟨AlgEquiv.ofCommutes τ hτ⟩

end Arche.Lessons.Transcendental.ClosedExtension
