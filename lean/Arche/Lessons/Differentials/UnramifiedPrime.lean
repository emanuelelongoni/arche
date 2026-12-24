import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Arche.Lessons.Differentials.Separable

/-!
# The fibre of a simple extension at a prime ideal

Step 5 of `ring.differentials.unramified.proof`. Here `B = A[x]/(f)` with a monic `f`, given by
the class `θ` of `x`, `Q` is a prime ideal of `B` over `𝔭`, and `k` is the field of fractions
of `A/𝔭`.
-/

namespace Arche.Lessons.Differentials.UnramifiedPrime
open Polynomial

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The ring `B_Q/𝔭B_Q`. -/
abbrev Fib (A : Type*) [CommRing A] [Algebra A B] (Q : Ideal B) [Q.IsPrime] : Type _ :=
  Localization.AtPrime Q ⧸
    (Q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime Q))

variable (A) in
/-- `A/𝔭 → B_Q/𝔭B_Q`. -/
noncomputable def base (Q : Ideal B) [Q.IsPrime] : A ⧸ Q.comap (algebraMap A B) →+* Fib A Q :=
  Ideal.quotientMap _ (algebraMap A (Localization.AtPrime Q)) Ideal.le_comap_map

lemma base_unit (Q : Ideal B) [Q.IsPrime] (y : nonZeroDivisors (A ⧸ Q.comap (algebraMap A B))) :
    IsUnit (base A Q y) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y : A ⧸ Q.comap (algebraMap A B))
  have h : a ∉ Q.comap (algebraMap A B) := fun h =>
    nonZeroDivisors.ne_zero y.2 (ha ▸ Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [← ha]
  have hu : IsUnit (algebraMap A (Localization.AtPrime Q) a) := by
    rw [IsScalarTower.algebraMap_apply A B]
    exact IsLocalization.map_units (M := Q.primeCompl) _ ⟨_, h⟩
  exact hu.map (Ideal.Quotient.mk _)

variable (A) in
/-- The map `k → B_Q/𝔭B_Q`: the elements of `A` outside `𝔭` are invertible in `B_Q`. -/
noncomputable def scalars (Q : Ideal B) [Q.IsPrime] (k : Type*) [Field k]
    [Algebra (A ⧸ Q.comap (algebraMap A B)) k] [IsFractionRing (A ⧸ Q.comap (algebraMap A B)) k] :
    k →+* Fib A Q :=
  IsLocalization.lift (base_unit Q)

variable (A) in
/-- `A → k`. -/
noncomputable abbrev red (Q : Ideal B) [Q.IsPrime] (k : Type*) [Field k]
    [Algebra (A ⧸ Q.comap (algebraMap A B)) k] : A →+* k :=
  (algebraMap (A ⧸ Q.comap (algebraMap A B)) k).comp (Ideal.Quotient.mk _)

variable (A) in
/-- `B → B_Q/𝔭B_Q`. -/
noncomputable abbrev toFib (Q : Ideal B) [Q.IsPrime] : B →+* Fib A Q :=
  (Ideal.Quotient.mk _).comp (algebraMap B (Localization.AtPrime Q))

lemma scalars_red (Q : Ideal B) [Q.IsPrime] (k : Type*) [Field k]
    [Algebra (A ⧸ Q.comap (algebraMap A B)) k] [IsFractionRing (A ⧸ Q.comap (algebraMap A B)) k] (a : A) :
    scalars A Q k (red A Q k a) = toFib A Q (algebraMap A B a) := by
  rw [RingHom.comp_apply, scalars, IsLocalization.lift_eq, RingHom.comp_apply,
    ← IsScalarTower.algebraMap_apply]
  rfl

/-- The local ring of the fibre: `B_Q/𝔭B_Q ≅ k[x]/(q ^ e)`, where `q` is the monic irreducible
divisor of the image of `f` that belongs to `Q`, and `e` its multiplicity. -/
theorem structure_fibre {f : A[X]} {θ : B} (hf : f.Monic)
    (hsur : Function.Surjective (aeval θ : A[X] →ₐ[A] B))
    (hker : ∀ g : A[X], aeval θ g = 0 ↔ f ∣ g) (Q : Ideal B) [Q.IsPrime]
    (k : Type*) [Field k]
    [Algebra (A ⧸ Q.comap (algebraMap A B)) k] [IsFractionRing (A ⧸ Q.comap (algebraMap A B)) k] :
    ∃ (q h : k[X]) (e : ℕ), q.Monic ∧ Irreducible q ∧ 1 ≤ e ∧ ¬ q ∣ h ∧
      f.map (red A Q k) = q ^ e * h ∧
      (∀ g : A[X], aeval θ g ∈ Q ↔ q ∣ g.map (red A Q k)) ∧
      ∃ E : (k[X] ⧸ Ideal.span {q ^ e}) ≃+* Fib A Q,
        ∀ c, E (Ideal.Quotient.mk _ (C c)) = scalars A Q k c := by
  classical
  let bar : A[X] →+* k[X] := mapRingHom (red A Q k)
  let φ : k[X] →+* Fib A Q := eval₂RingHom (scalars A Q k) (toFib A Q θ)
  have hφ (g : A[X]) : φ (bar g) = toFib A Q (aeval θ g) := by
    have : φ.comp bar = (toFib A Q).comp (aeval θ : A[X] →ₐ[A] B).toRingHom := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp only [RingHom.comp_apply, bar, φ, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        exact scalars_red Q k a
      · simp [bar, φ]
    exact congrArg (fun u : A[X] →+* Fib A Q => u g) this
  -- the residue field of `B_Q`
  let ρ : Fib A Q →+* IsLocalRing.ResidueField (Localization.AtPrime Q) :=
    Ideal.Quotient.lift _ (IsLocalRing.residue _) (by
    intro x hx
    rw [IsLocalRing.residue_eq_zero_iff]
    refine Ideal.map_le_iff_le_comap.mpr (fun a ha => ?_) hx
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A B]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).mpr ha)
  have hρu (u : Fib A Q) (hu : ρ u ≠ 0) : IsUnit u := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
    have : IsUnit b := by
      by_contra hb
      exact hu ((IsLocalRing.residue_eq_zero_iff b).mpr ((IsLocalRing.mem_maximalIdeal b).mpr hb))
    exact this.map _
  have hρQ (b : B) : ρ (toFib A Q b) = 0 ↔ b ∈ Q := by
    change IsLocalRing.residue _ (algebraMap B _ b) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _
  -- the polynomial `q`
  let ψ := ρ.comp φ
  have hfm : (bar f).Monic := hf.map _
  have hφf : φ (bar f) = 0 := by rw [hφ, (hker f).mpr dvd_rfl, map_zero]
  have hfk : bar f ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker, RingHom.comp_apply, hφf, map_zero]
  have hk0 : RingHom.ker ψ ≠ ⊥ := fun h => hfm.ne_zero (by rw [h] at hfk; exact hfk)
  let q₀ := Submodule.IsPrincipal.generator (RingHom.ker ψ)
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hq₀ : Prime q₀ :=
    Submodule.IsPrincipal.prime_generator_of_isPrime _ hk0
  let q := normalize q₀
  have hqm : q.Monic := monic_normalize hq₀.ne_zero
  have hqi : Irreducible q := (associated_normalize q₀).irreducible hq₀.irreducible
  have hqψ (g : k[X]) : ψ g = 0 ↔ q ∣ g := by
    rw [normalize_dvd_iff, ← RingHom.mem_ker]
    exact Submodule.IsPrincipal.mem_iff_generator_dvd _
  have hQ (g : A[X]) : aeval θ g ∈ Q ↔ q ∣ bar g := by
    rw [← hqψ, RingHom.comp_apply, hφ, hρQ]
  have hfin : FiniteMultiplicity q (bar f) :=
    finiteMultiplicity_of_degree_pos_of_monic hqi.degree_pos hqm hfm.ne_zero
  obtain ⟨h, hh, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  let e := multiplicity q (bar f)
  have he : 1 ≤ e := by
    by_contra! h0
    have h1 : e = 0 := by omega
    change bar f = q ^ e * h at hh
    rw [h1, pow_zero, one_mul] at hh
    exact hnd (hh ▸ (hqψ _).mp hfk)
  -- in the local ring `h` is invertible
  have hqe : φ (q ^ e) = 0 := by
    have hu : IsUnit (φ h) := hρu _ fun h0 => hnd ((hqψ h).mp h0)
    have := hφf
    rw [hh, map_mul] at this
    exact hu.mul_left_eq_zero.mp this
  let I := Ideal.span {q ^ e}
  let α : k[X] ⧸ I →+* Fib A Q := Ideal.Quotient.lift I φ fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, hqe, zero_mul]
  -- the map in the other direction
  let β₀ : B →+* k[X] ⧸ I := RingHom.liftOfSurjective (aeval θ : A[X] →ₐ[A] B).toRingHom hsur
    ⟨(Ideal.Quotient.mk I).comp bar, fun g hg => by
      obtain ⟨y, rfl⟩ := (hker g).mp hg
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton, map_mul]
      exact Dvd.dvd.mul_right ⟨h, hh⟩ _⟩
  have hβ₀ (g : A[X]) : β₀ (aeval θ g) = Ideal.Quotient.mk I (bar g) :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ g
  have hβu (y : Q.primeCompl) : IsUnit (β₀ y) := by
    obtain ⟨g, hg⟩ := hsur y
    rw [← hg, hβ₀]
    have hng : ¬ q ∣ bar g := fun hd => y.2 (hg ▸ (hQ g).mpr hd)
    obtain ⟨a, b, hab⟩ : IsCoprime (q ^ e) (bar g) := (hqi.coprime_iff_not_dvd.mpr hng).pow_left
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I b) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-a, by rw [← hab]; ring⟩
  let β₁ : Localization.AtPrime Q →+* k[X] ⧸ I := IsLocalization.lift (M := Q.primeCompl) hβu
  have hβ₁ (b : B) : β₁ (algebraMap B _ b) = β₀ b := IsLocalization.lift_eq hβu b
  let β : Fib A Q →+* k[X] ⧸ I := Ideal.Quotient.lift _ β₁ (by
    intro x hx
    rw [← RingHom.mem_ker]
    refine Ideal.map_le_iff_le_comap.mpr (fun a ha => ?_) hx
    rw [Ideal.mem_comap, RingHom.mem_ker, IsScalarTower.algebraMap_apply A B, hβ₁,
      ← aeval_C θ a, hβ₀]
    have : red A Q k a = 0 := by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    simp only [bar, coe_mapRingHom, map_C, this, map_zero])
  have hβ (g : A[X]) : β (toFib A Q (aeval θ g)) = Ideal.Quotient.mk I (bar g) :=
    (hβ₁ _).trans (hβ₀ g)
  have h1 : β.comp α = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext' ?_ ?_)
    · refine IsLocalization.ringHom_ext (nonZeroDivisors (A ⧸ Q.comap (algebraMap A B)))
        (Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_))
      change β (φ (C (red A Q k a))) = Ideal.Quotient.mk I (C (red A Q k a))
      have : (C (red A Q k a) : k[X]) = bar (C a) := by simp [bar]
      rw [this, hφ, hβ]
    · change β (φ X) = Ideal.Quotient.mk I X
      have : (X : k[X]) = bar X := by simp [bar]
      rw [this, hφ, hβ]
  have h2 : α.comp β = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext Q.primeCompl
      (RingHom.ext fun b => ?_))
    obtain ⟨g, rfl⟩ := hsur b
    change α (β (toFib A Q (aeval θ g))) = toFib A Q (aeval θ g)
    rw [hβ]
    exact hφ g
  refine ⟨q, h, e, hqm, hqi, he, hnd, hh, hQ, RingEquiv.ofRingHom α β h2 h1, fun c => ?_⟩
  change φ (C c) = _
  simp [φ]

/-- `k[x]/(q ^ e)` is a field exactly if `e = 1`. -/
lemma field_iff {k : Type*} [Field k] {q : k[X]} (hq : Irreducible q) (e : ℕ) :
    IsField (k[X] ⧸ Ideal.span {q ^ e}) ↔ e = 1 := by
  rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  constructor
  · intro hm
    by_cases h0 : e = 0
    · subst h0
      exact absurd (by simp : Ideal.span {q ^ 0} = ⊤) hm.ne_top
    · have hp := (Ideal.span_singleton_prime (pow_ne_zero e hq.ne_zero)).mp hm.isPrime
      by_contra h1
      exact not_irreducible_pow h1 hp.irreducible
  · rintro rfl
    rw [pow_one]
    exact PrincipalIdealRing.isMaximal_of_irreducible hq

/-- If `q` is separable, there are no differentials, and all elements of `k[x]/(q)` are
separable; if not, the class of `x` is not separable. -/
lemma separable_iff {k : Type*} [Field k] {q : k[X]} (hq : Irreducible q) (hm : q.Monic) :
    (∀ z : AdjoinRoot q, IsSeparable k z) ↔ q.Separable := by
  have : Fact (Irreducible q) := ⟨hq⟩
  have hmin : minpoly k (AdjoinRoot.root q) = q :=
    (minpoly.eq_of_irreducible_of_monic hq (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hm).symm
  constructor
  · intro h
    have := h (AdjoinRoot.root q)
    rwa [IsSeparable, hmin] at this
  · intro h
    have hroot : IsSeparable k (AdjoinRoot.root q) := by rwa [IsSeparable, hmin]
    have hsub : Subsingleton (Ω[AdjoinRoot q⁄k]) := by
      have hD : KaehlerDifferential.D k (AdjoinRoot q) = 0 :=
        Derivation.ext_of_adjoin_eq_top {AdjoinRoot.root q} AdjoinRoot.adjoinRoot_eq_top
          (by rintro _ rfl; simpa using Separable.derivation_zero _ hroot)
      rw [← Submodule.subsingleton_iff (AdjoinRoot q), ← subsingleton_iff_bot_eq_top,
        ← KaehlerDifferential.span_range_derivation, eq_comm, Submodule.span_eq_bot]
      rintro _ ⟨b, rfl⟩
      rw [hD]; rfl
    refine ((Separable.certificate k (AdjoinRoot q) ⟨{AdjoinRoot.root q}, ?_⟩).mp hsub).2
    rw [Finset.coe_singleton, eq_top_iff]
    intro z _
    have hz : z ∈ Algebra.adjoin k {AdjoinRoot.root q} := by
      rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
    exact IntermediateField.algebra_adjoin_le_adjoin k _ hz

/-- Step 5. -/
theorem step5 {f : A[X]} {θ : B} (hf : f.Monic)
    (hsur : Function.Surjective (aeval θ : A[X] →ₐ[A] B))
    (hker : ∀ g : A[X], aeval θ g = 0 ↔ f ∣ g) (Q : Ideal B) [Q.IsPrime]
    (k : Type*) [Field k]
    [Algebra (A ⧸ Q.comap (algebraMap A B)) k] [IsFractionRing (A ⧸ Q.comap (algebraMap A B)) k] :
    aeval θ (derivative f) ∉ Q ↔
      IsField (Fib A Q) ∧
        letI := (scalars A Q k).toAlgebra
        ∀ z : Fib A Q, IsSeparable (k) z := by
  obtain ⟨q, h, e, hm, hq, he, hnd, hf', hQ, E, hE⟩ := structure_fibre hf hsur hker Q k
  let : Algebra (k) (Fib A Q) := (scalars A Q k).toAlgebra
  let E' : (k[X] ⧸ Ideal.span {q ^ e}) ≃ₐ[k] Fib A Q :=
    AlgEquiv.ofCommutes E hE
  have hfield : IsField (Fib A Q) ↔ e = 1 :=
    ⟨fun h => (field_iff hq e).mp (E.toMulEquiv.isField h),
      fun h => E.symm.toMulEquiv.isField ((field_iff hq e).mpr h)⟩
  have hder : (derivative f).map (red A Q k) =
      C (e : k) * q ^ (e - 1) * derivative q * h + q ^ e * derivative h := by
    rw [← derivative_map, hf', derivative_mul, derivative_pow]
  have hprime := hq.prime
  rw [hQ, hder, hfield]
  by_cases h1 : e = 1
  · have hsep : (∀ z : Fib A Q, IsSeparable (k) z) ↔ q.Separable := by
      rw [← separable_iff hq hm]
      subst h1
      have hI : Ideal.span {q ^ 1} = Ideal.span {q} := by rw [pow_one]
      let E₂ : AdjoinRoot q ≃ₐ[k] Fib A Q :=
        (Ideal.quotientEquivAlgOfEq (k) hI).symm.trans E'
      have hE₂ (z : AdjoinRoot q) : minpoly (k) (E₂ z) = minpoly (k) z :=
        minpoly.algEquiv_eq E₂ z
      constructor
      · intro hz z
        have := hz (E₂ z)
        rwa [IsSeparable, hE₂] at this
      · intro hz z
        obtain ⟨y, rfl⟩ := E₂.surjective z
        rw [IsSeparable, hE₂]; exact hz y
    rw [hsep, separable_iff_derivative_ne_zero hq, h1]
    have hdeg : q ∣ derivative q ↔ derivative q = 0 := by
      refine ⟨fun hd => ?_, fun h0 => h0 ▸ dvd_zero _⟩
      by_contra h0
      exact not_lt_of_ge (degree_le_of_dvd hd h0) (degree_derivative_lt hq.ne_zero)
    have : q ∣ C ((1 : ℕ) : k) * q ^ (1 - 1) * derivative q * h + q ^ 1 * derivative h ↔
        derivative q = 0 := by
      rw [dvd_add_left (by rw [pow_one]; exact dvd_mul_right _ _), ← hdeg]
      simp only [Nat.cast_one, map_one, Nat.sub_self, pow_zero, one_mul]
      exact ⟨fun hd => (hprime.dvd_or_dvd hd).resolve_right hnd, fun hd => hd.mul_right _⟩
    rw [this]
    simp
  · refine iff_of_false (fun hn => hn ?_) fun hn => h1 hn.1
    refine dvd_add ?_ ((dvd_pow_self q (by omega)).mul_right _)
    exact (((dvd_pow_self q (by omega)).mul_left _).mul_right _).mul_right _

end Arche.Lessons.Differentials.UnramifiedPrime
