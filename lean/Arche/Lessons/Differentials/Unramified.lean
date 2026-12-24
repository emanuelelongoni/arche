import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Arche.Lessons.Differentials.UnramifiedTrace
import Arche.Lessons.Differentials.UnramifiedPrime

/-!
# The different of a simple extension

The certificate of `ring.differentials.unramified.proof`. Steps 1, 2 and the determinant of step 4
are in `UnramifiedTrace.lean`, step 5 is in `UnramifiedPrime.lean`.
-/

namespace Arche.Lessons.Differentials.Unramified
open Polynomial IntermediateField Module UnramifiedTrace UnramifiedPrime
open scoped KaehlerDifferential

/-! ### Step 3: one variable and one equation -/

section Step3
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {f : A[X]} {θ : B}

/-- `dθ` generates the differentials. -/
lemma span_D (hsur : Function.Surjective (aeval θ : A[X] →ₐ[A] B)) :
    Submodule.span B {KaehlerDifferential.D A B θ} = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  obtain ⟨g, rfl⟩ := hsur b
  exact Submodule.mem_span_singleton.mpr ⟨_, (Derivation.map_aeval _ g θ).symm⟩

/-- `b dθ = 0` exactly for the multiples of `f'(θ)`: the map `g ↦ g'(θ)` is defined on `B` as a
derivation to `B/(f'(θ))`. -/
lemma smul_D_eq_zero (hsur : Function.Surjective (aeval θ : A[X] →ₐ[A] B))
    (hker : ∀ g : A[X], aeval θ g = 0 ↔ f ∣ g) (b : B) :
    b • KaehlerDifferential.D A B θ = 0 ↔ b ∈ Ideal.span {aeval θ (derivative f)} := by
  let J := Ideal.span {aeval θ (derivative f)}
  constructor
  · intro h
    let T : A[X] →ₗ[A] B ⧸ J := (Ideal.Quotient.mkₐ A J).toLinearMap.comp
      ((aeval θ : A[X] →ₐ[A] B).toLinearMap.comp derivative)
    have hT (g : A[X]) : T g = Ideal.Quotient.mk J (aeval θ (derivative g)) := rfl
    have smul (x y : B) : x • Ideal.Quotient.mk J y = Ideal.Quotient.mk J (x * y) := rfl
    obtain ⟨D, hD⟩ := Separable.descend (aeval θ : A[X] →ₐ[A] B) hsur T
      (fun p q => by
        rw [hT, hT, hT, derivative_mul, smul, smul, ← map_add, map_add, map_mul, map_mul]
        congr 1; ring)
      (fun p hp => by
        obtain ⟨r, rfl⟩ := (hker p).mp hp
        rw [hT, derivative_mul, map_add, map_mul, map_mul, (hker f).mpr dvd_rfl, zero_mul,
          add_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have h1 : D θ = Ideal.Quotient.mk J 1 := by simpa [hT] using hD X
    have h2 := congrArg D.liftKaehlerDifferential h
    rw [map_smul, D.liftKaehlerDifferential_comp_D, map_zero, h1, smul, mul_one] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  · intro h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp h
    rw [mul_smul, ← Derivation.map_aeval, (hker f).mpr dvd_rfl, map_zero, smul_zero]

/-- `Ω ≅ B/(f'(θ))`. -/
lemma exists_equiv (hsur : Function.Surjective (aeval θ : A[X] →ₐ[A] B))
    (hker : ∀ g : A[X], aeval θ g = 0 ↔ f ∣ g) :
    ∃ e : (B ⧸ Ideal.span {aeval θ (derivative f)}) ≃ₗ[B] Ω[B⁄A],
      ∀ b, e (Ideal.Quotient.mk _ b) = b • KaehlerDifferential.D A B θ := by
  let u := LinearMap.toSpanSingleton B (Ω[B⁄A]) (KaehlerDifferential.D A B θ)
  have hk : LinearMap.ker u = Ideal.span {aeval θ (derivative f)} := by
    ext b; exact smul_D_eq_zero hsur hker b
  have hr : Function.Surjective u := by
    rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton]; exact span_D hsur
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (u.quotKerEquivOfSurjective hr), fun b => rfl⟩

end Step3

/-! ### The ring `B = A[θ]` -/

section Ring
variable {A K L : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] {f : A[X]} {θ : L}

/-- The element `θ` of `A[θ]`. -/
def gen (A : Type*) [CommRing A] [Algebra A L] (θ : L) : Algebra.adjoin A {θ} :=
  ⟨θ, Algebra.subset_adjoin rfl⟩

omit [IsDomain A] in
lemma coe_aeval (g : A[X]) : ((aeval (gen A θ) g : Algebra.adjoin A {θ}) : L) = aeval θ g :=
  (aeval_algHom_apply (Algebra.adjoin A {θ}).val (gen A θ) g).symm

omit [IsDomain A] in
lemma gen_surjective :
    Function.Surjective (aeval (gen A θ) : A[X] →ₐ[A] Algebra.adjoin A {θ}) := by
  rintro ⟨b, hb⟩
  have hb' := hb
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb'
  obtain ⟨g, hg⟩ := hb'
  exact ⟨g, Subtype.ext ((coe_aeval g).trans hg)⟩

omit [IsDomain A] in
/-- `B = A[x]/(f)`. -/
lemma gen_ker (S : Setting K f θ) (g : A[X]) : aeval (gen A θ) g = 0 ↔ f ∣ g := by
  rw [← Subtype.coe_inj, coe_aeval, ZeroMemClass.coe_zero,
    ← map_dvd_map _ (IsFractionRing.injective A K) S.monic, ← S.minpoly_eq, minpoly.dvd_iff,
    aeval_map_algebraMap]

omit [IsDomain A] in
/-- The powers of `θ` are a basis of `B` over `A`. -/
lemma exists_basis_ring (S : Setting K f θ) :
    ∃ b : Basis (Fin f.natDegree) A (Algebra.adjoin A {θ}), ∀ i, (b i : L) = θ ^ (i : ℕ) := by
  obtain ⟨bK, hbK⟩ := S.exists_basis
  let v : Fin f.natDegree → Algebra.adjoin A {θ} := fun i => gen A θ ^ (i : ℕ)
  have hv (i) : (v i : L) = θ ^ (i : ℕ) := rfl
  have li : LinearIndependent A v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : ∑ j, algebraMap A K (c j) • bK j = 0 := by
      have := congrArg (Algebra.adjoin A {θ}).val hc
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hbK, algebraMap_smul]; rfl
    have h2 := Fintype.linearIndependent_iff.mp bK.linearIndependent _ h1 i
    exact (map_eq_zero_iff _ (IsFractionRing.injective A K)).mp h2
  refine ⟨Basis.mk li ?_, fun i => by rw [Basis.mk_apply, hv]⟩
  rintro ⟨z, hz⟩ -
  obtain ⟨c, hc⟩ := (S.mem_iff z).mp hz
  have : (⟨z, hz⟩ : Algebra.adjoin A {θ}) = ∑ i, c i • v i := by
    refine Subtype.ext ?_
    change z = (Algebra.adjoin A {θ}).val _
    rw [map_sum, hc]
    exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [IsDomain A] in
/-- The norm of an element of `B` can be computed with the basis of `B` over `A`. -/
lemma norm_coe (S : Setting K f θ) (x : Algebra.adjoin A {θ}) :
    algebraMap A K (Algebra.norm A x) = Algebra.norm K (x : L) := by
  obtain ⟨bK, hbK⟩ := S.exists_basis
  obtain ⟨b, hb⟩ := exists_basis_ring S
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det bK, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  have h1 : (x : L) * bK j = ∑ i, algebraMap A K (b.repr (x * b j) i) • bK i := by
    have := congrArg (Algebra.adjoin A {θ}).val (b.sum_repr (x * b j))
    rw [map_sum] at this
    rw [hbK, ← hb j]
    refine Eq.trans this.symm (Finset.sum_congr rfl fun i _ => ?_)
    rw [hbK, algebraMap_smul, ← hb i]; rfl
  rw [h1, bK.repr_sum_self]

end Ring

/-- Step 4 for `A = ℤ`: the number of the differentials. -/
theorem card_differentials {K L : Type*} [Field K] [IsFractionRing ℤ K] [Field L] [Algebra K L]
    {f : ℤ[X]} {θ : L} (S : Setting K f θ) :
    ∃ m : ℤ, (m : K) = (Matrix.of fun i j : Fin f.natDegree =>
        Algebra.trace K L (θ ^ ((i : ℕ) + j))).det ∧
      Finite (Ω[Algebra.adjoin ℤ {θ}⁄ℤ]) ∧ Nat.card (Ω[Algebra.adjoin ℤ {θ}⁄ℤ]) = m.natAbs := by
  obtain ⟨b, hb⟩ := exists_basis_ring S
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  let r := aeval (gen ℤ θ) (derivative f)
  obtain ⟨e, -⟩ := exists_equiv (gen_surjective (A := ℤ) (θ := θ)) (gen_ker S)
  have hn : (Algebra.norm ℤ r : K) = Algebra.norm K (aeval θ (derivative f)) := by
    have := norm_coe S r
    rwa [coe_aeval] at this
  have hne : Algebra.norm ℤ r ≠ 0 := by
    have : FiniteDimensional K L := by
      obtain ⟨bK, -⟩ := S.exists_basis
      exact Module.Finite.of_basis bK
    intro h0
    rw [h0, Int.cast_zero] at hn
    exact S.deriv_ne (Algebra.norm_eq_zero_iff.mp hn.symm)
  have hr : r ≠ 0 := fun h => hne (by rw [h, Algebra.norm_zero])
  -- `f'(θ)B` is the image of `B` under a matrix with the determinant `N(f'(θ))`
  have hcard : Nat.card (Ω[Algebra.adjoin ℤ {θ}⁄ℤ]) = (Algebra.norm ℤ r).natAbs := by
    let N : Submodule ℤ (Algebra.adjoin ℤ {θ}) := (Ideal.span {r}).restrictScalars ℤ
    let u : Algebra.adjoin ℤ {θ} ≃ₗ[ℤ] N :=
      (LinearEquiv.toSpanNonzeroSingleton (Algebra.adjoin ℤ {θ}) (Algebra.adjoin ℤ {θ}) r
        hr).restrictScalars ℤ
    have h1 := Submodule.natAbs_det_equiv N u
    have h2 : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (u : Algebra.adjoin ℤ {θ} →+ N) =
        Algebra.lmul ℤ (Algebra.adjoin ℤ {θ}) r := by
      ext x
      exact congrArg Subtype.val (mul_comm x r)
    rw [h2, ← Algebra.norm_apply] at h1
    rw [h1]
    exact (Nat.card_congr e.toEquiv).symm
  refine ⟨(-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * Algebra.norm ℤ r, ?_, ?_, ?_⟩
  · rw [S.discriminant, ← hn]; push_cast; rfl
  · exact Nat.finite_of_card_ne_zero (by rw [hcard]; exact Int.natAbs_ne_zero.mpr hne)
  · rw [hcard, Int.natAbs_mul, Int.natAbs_pow]; simp

/-- ring.differentials.unramified.proof -/
theorem certificate.{u, v, w, x} :
    (∀ (A : Type u) (K : Type v) (L : Type w) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
      [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
      (f : A[X]) (θ : L), f.Monic → Irreducible (f.map (algebraMap A K)) →
      (f.map (algebraMap A K)).Separable → aeval θ f = 0 → K⟮θ⟯ = ⊤ →
      letI B := Algebra.adjoin A {θ}
      letI dual : Set L := {z | ∀ b ∈ B, ∃ a : A, algebraMap A K a = Algebra.trace K L (z * b)}
      -- (a)
      (dual = {z | ∃ b ∈ B, z = 1 / aeval θ (derivative f) * b}) ∧
      ({z : L | ∀ y ∈ dual, z * y ∈ B} = {z | ∃ b ∈ B, z = aeval θ (derivative f) * b}) ∧
      -- (b)
      (Submodule.span B {KaehlerDifferential.D A B (gen A θ)} = ⊤) ∧
      (∀ b : B, b • KaehlerDifferential.D A B (gen A θ) = 0 ↔
        b ∈ Ideal.span {aeval (gen A θ) (derivative f)}) ∧
      Nonempty (Ω[B⁄A] ≃ₗ[B] (B ⧸ Ideal.span {aeval (gen A θ) (derivative f)})) ∧
      -- (c)
      ((Matrix.of fun i j : Fin f.natDegree => Algebra.trace K L (θ ^ ((i : ℕ) + j))).det =
        (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * Algebra.norm K (aeval θ (derivative f))) ∧
      -- (d)
      (∀ (Q : Ideal B) [Q.IsPrime] (k : Type x) [Field k]
        [Algebra (A ⧸ Q.comap (algebraMap A B)) k]
        [IsFractionRing (A ⧸ Q.comap (algebraMap A B)) k],
        aeval (gen A θ) (derivative f) ∉ Q ↔
          IsField (Fib A Q) ∧
            letI := (scalars A Q k).toAlgebra
            ∀ z : Fib A Q, IsSeparable k z)) ∧
    -- (c) for the integers
    (∀ (K : Type v) (L : Type w) [Field K] [IsFractionRing ℤ K] [Field L] [Algebra K L]
      (f : ℤ[X]) (θ : L), f.Monic → Irreducible (f.map (algebraMap ℤ K)) →
      (f.map (algebraMap ℤ K)).Separable → aeval θ f = 0 → K⟮θ⟯ = ⊤ →
      ∃ m : ℤ, (m : K) = (Matrix.of fun i j : Fin f.natDegree =>
          Algebra.trace K L (θ ^ ((i : ℕ) + j))).det ∧
        Finite (Ω[Algebra.adjoin ℤ {θ}⁄ℤ]) ∧
        Nat.card (Ω[Algebra.adjoin ℤ {θ}⁄ℤ]) = m.natAbs) := by
  refine ⟨?_, fun K L _ _ _ _ f θ h1 h2 h3 h4 h5 => card_differentials ⟨h1, h2, h3, h4, h5⟩⟩
  intro A K L _ _ _ _ _ _ _ _ _ f θ h1 h2 h3 h4 h5
  have S : Setting K f θ := ⟨h1, h2, h3, h4, h5⟩
  have hs := gen_surjective (A := A) (θ := θ)
  obtain ⟨e, -⟩ := exists_equiv hs (gen_ker S)
  exact ⟨Set.ext S.dual_iff, Set.ext S.different_iff, span_D hs, smul_D_eq_zero hs (gen_ker S),
    ⟨e.symm⟩, S.discriminant, fun Q _ k _ _ _ => step5 h1 hs (gen_ker S) Q k⟩

end Arche.Lessons.Differentials.Unramified
