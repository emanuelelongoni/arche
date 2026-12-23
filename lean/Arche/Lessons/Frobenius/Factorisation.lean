import Arche.Lessons.Frobenius.Shared
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Reading the prime ideals above `p` off a polynomial modulo `p` -/

namespace Arche.Lessons.Frobenius.Factorisation

open NumberField Polynomial
open Arche.Lessons.Frobenius.Shared

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]

/-- The index of `ℤ[θ]` in the ring of integers (`0` if it is infinite). -/
noncomputable def index (θ : 𝓞 K) : ℕ :=
  (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index

/-- The homomorphism `𝔽_p[x] → 𝓞 K / p` with `x ↦ θ`. -/
noncomputable def Ψ (p : ℕ) [Fact p.Prime] (θ : 𝓞 K) : (ZMod p)[X] →ₐ[ZMod p] Red K p :=
  aeval (Ideal.Quotient.mk _ θ)

lemma Ψ_map (θ : 𝓞 K) (h : ℤ[X]) :
    Ψ p θ (h.map (Int.castRingHom (ZMod p))) = Ideal.Quotient.mk _ (aeval θ h) := by
  rw [Ψ, aeval_def, eval₂_map, aeval_def, hom_eval₂]
  congr 1; exact RingHom.ext_int _ _

lemma absNorm_eq (I : Ideal (𝓞 K)) : Ideal.absNorm I = Nat.card (𝓞 K ⧸ I) := by
  have : Infinite (𝓞 K) := Infinite.of_injective ((↑) : ℤ → 𝓞 K) Int.cast_injective
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

omit [NumberField K] in
lemma index_smul (θ z : 𝓞 K) : ∃ h : ℤ[X], aeval θ h = (index θ : 𝓞 K) * z := by
  have := AddSubgroup.nsmul_index_mem (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup z
  have : (index θ : 𝓞 K) * z ∈ Algebra.adjoin ℤ {θ} := by rw [← nsmul_eq_mul]; exact this
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this

/-- The degree of the minimal polynomial. -/
lemma degree (θ : 𝓞 K) (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤) :
    (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mp hθ,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe,
    (minpoly.monic θ.isIntegral_coe).natDegree_map]
  congr 1
  exact (minpoly.algebraMap_eq RingOfIntegers.coe_injective θ).symm

omit hp in
lemma card_red : Nat.card (Red K p) = p ^ Module.finrank ℚ K := by
  rw [← absNorm_eq, Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

lemma card_poly {g : (ZMod p)[X]} (hg : g.Monic) :
    Nat.card ((ZMod p)[X] ⧸ Ideal.span {g}) = p ^ g.natDegree := by
  let b := AdjoinRoot.powerBasis' hg
  have := b.finite
  have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot g)
  rw [Nat.card_zmod, b.finrank, AdjoinRoot.powerBasis'_dim] at this
  exact this

/-- Step 1. `𝓞 K / p` is the quotient of `𝔽_p[x]` by the reduction of the minimal polynomial. -/
theorem step1 (θ : 𝓞 K) (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤) (hi : ¬ p ∣ index θ) :
    Function.Surjective (Ψ p θ) ∧ ∀ h, Ψ p θ h = 0 ↔
      (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) ∣ h := by
  set f := minpoly ℤ θ
  have f1 : f.Monic := minpoly.monic θ.isIntegral
  -- if `p z` is in `ℤ[θ]`, so is `z`
  have order (z : 𝓞 K) (h : ℤ[X]) (e : aeval θ h = p * z) : ∃ k : ℤ[X], aeval θ k = z := by
    obtain ⟨k, hk⟩ := index_smul θ z
    obtain ⟨u, v, uv⟩ := ((Nat.isCoprime_iff_coprime (m := p) (n := index θ)).mpr
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hi))
    refine ⟨C u * h + C v * k, ?_⟩
    have uv := congrArg (Int.cast : ℤ → 𝓞 K) uv
    push_cast at uv
    rw [map_add, map_mul, map_mul, aeval_C, aeval_C, e, hk]
    simp only [eq_intCast]
    linear_combination z * uv
  -- the kernel
  have ker (h) : Ψ p θ h = 0 ↔ f.map (Int.castRingHom (ZMod p)) ∣ h := by
    constructor
    · intro h0
      obtain ⟨h, rfl⟩ := map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) h
      rw [Ψ_map, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      obtain ⟨z, hz⟩ := h0
      obtain ⟨k, hk⟩ := order z h hz
      have d : f ∣ h - C (p : ℤ) * k := by
        refine minpoly.isIntegrallyClosed_dvd θ.isIntegral ?_
        rw [map_sub, map_mul, aeval_C, hz, hk]; simp
      have := Polynomial.map_dvd (Int.castRingHom (ZMod p)) d
      simpa using this
    · rintro ⟨u, rfl⟩
      rw [map_mul, Ψ_map, minpoly.aeval, map_zero, zero_mul]
  refine ⟨?_, ker⟩
  -- the numbers of elements
  let I := Ideal.span {f.map (Int.castRingHom (ZMod p))}
  let j : (ZMod p)[X] ⧸ I →+* Red K p := Ideal.Quotient.lift I (Ψ p θ).toRingHom fun a ha =>
    (ker a).mpr (Ideal.mem_span_singleton.mp ha)
  have inj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((ker a).mp ha))
  have card : Nat.card ((ZMod p)[X] ⧸ I) = Nat.card (Red K p) := by
    rw [card_poly (f1.map _), f1.natDegree_map, degree θ hθ, card_red]
  have bij := (Nat.bijective_iff_injective_and_card j).mpr ⟨inj, card⟩
  intro y
  obtain ⟨a, rfl⟩ := bij.2 y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨a, rfl⟩

/-- nt.frobenius.factorisation.proof. The factors of the minimal polynomial `f` of `θ` modulo `p`
are the elements `g` of `s`, with the exponents `e g`, and `F g` is a polynomial over `ℤ` that
reduces to `g`. -/
theorem factorisation (θ : 𝓞 K) (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤)
    (hi : ¬ p ∣ index θ) (s : Finset (ZMod p)[X]) (hs : ∀ g ∈ s, g.Monic ∧ Irreducible g)
    (e : (ZMod p)[X] → ℕ) (he : ∀ g ∈ s, 0 < e g)
    (hf : (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) = ∏ g ∈ s, g ^ e g)
    (F : (ZMod p)[X] → ℤ[X]) (hF : ∀ g ∈ s, (F g).map (Int.castRingHom (ZMod p)) = g) :
    let Q := fun g => Ideal.span {(p : 𝓞 K), aeval θ (F g)}
    Ideal.span {(p : 𝓞 K)} = ∏ g ∈ s, Q g ^ e g ∧
    (∀ g ∈ s, (Q g).IsPrime ∧ Nat.card (𝓞 K ⧸ Q g) = p ^ g.natDegree) ∧
    Set.InjOn Q s ∧
    ∀ P : Ideal (𝓞 K), P.IsPrime → ((p : 𝓞 K) ∈ P ↔ ∃ g ∈ s, P = Q g) := by
  intro Q
  obtain ⟨sur, ker⟩ := step1 θ hθ hi
  let mk : 𝓞 K →+* Red K p := Ideal.Quotient.mk _
  have pQ (g) : (p : 𝓞 K) ∈ Q g := Ideal.subset_span (by simp)
  have red (g) (hg : g ∈ s) : mk (aeval θ (F g)) = Ψ p θ g := by
    conv_rhs => rw [← hF g hg, Ψ_map]
  -- Step 2. `Q g` consists of the elements whose class is divisible by `g(θ)`
  have mem (g) (hg : g ∈ s) (x : 𝓞 K) : x ∈ Q g ↔ Ψ p θ g ∣ mk x := by
    rw [Ideal.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      have : mk (p : 𝓞 K) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [map_add, map_mul, map_mul, this, mul_zero, zero_add, red g hg]
      exact dvd_mul_left _ _
    · rintro ⟨c, hc⟩
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← red g hg] at hc
      have : x - aeval θ (F g) * c ∈ Ideal.span {(p : 𝓞 K)} :=
        Ideal.Quotient.eq.mp (hc.trans (map_mul mk _ _).symm)
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp this
      exact ⟨a, c, by linear_combination -ha⟩
  have memΨ (g) (hg : g ∈ s) (h : (ZMod p)[X]) (x : 𝓞 K) (hx : mk x = Ψ p θ h) :
      x ∈ Q g ↔ g ∣ h := by
    rw [mem g hg, hx]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨c, rfl⟩ := sur c
      have : Ψ p θ (h - g * c) = 0 := by rw [map_sub, map_mul, hc, sub_self]
      have d : g ∣ h - g * c := by
        refine dvd_trans ?_ ((ker _).mp this)
        rw [hf]
        exact (dvd_pow_self g (he g hg).ne').trans (Finset.dvd_prod_of_mem (fun g => g ^ e g) hg)
      exact (dvd_sub_left (dvd_mul_right g c)).mp d
    · exact fun d => map_dvd _ d
  -- the quotients
  have quot (g) (hg : g ∈ s) : Nonempty ((ZMod p)[X] ⧸ Ideal.span {g} ≃+* 𝓞 K ⧸ Q g) := by
    have le : Ideal.span {(p : 𝓞 K)} ≤ Q g := by
      rw [Ideal.span_singleton_le_iff_mem]; exact pQ g
    let π : (ZMod p)[X] →+* 𝓞 K ⧸ Q g := (Ideal.Quotient.factor le).comp (Ψ p θ).toRingHom
    have πsur : Function.Surjective π := (Ideal.Quotient.factor_surjective le).comp sur
    have πker : RingHom.ker π = Ideal.span {g} := by
      ext h
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (Ψ p θ h)
      rw [Ideal.mem_span_singleton, ← memΨ g hg h x hx, RingHom.mem_ker,
        ← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.factor le (Ψ p θ h) = 0 ↔ _
      rw [← hx, Ideal.Quotient.factor_mk]
    exact ⟨(Ideal.quotEquivOfEq πker.symm).trans (RingHom.quotientKerEquivOfSurjective πsur)⟩
  have prime (g) (hg : g ∈ s) : (Q g).IsPrime := by
    obtain ⟨φ⟩ := quot g hg
    have : (Ideal.span {g}).IsPrime :=
      (Ideal.span_singleton_prime (hs g hg).1.ne_zero).mpr (hs g hg).2.prime
    have := φ.symm.injective.isDomain φ.symm.toRingHom
    exact (Ideal.Quotient.isDomain_iff_prime _).mp this
  have card (g) (hg : g ∈ s) : Nat.card (𝓞 K ⧸ Q g) = p ^ g.natDegree := by
    obtain ⟨φ⟩ := quot g hg
    rw [← Nat.card_congr φ.toEquiv, card_poly (hs g hg).1]
  have inj : Set.InjOn Q s := by
    intro g hg h hh eq
    have : aeval θ (F h) ∈ Q g := by rw [eq]; exact Ideal.subset_span (by simp)
    have := (memΨ g hg h _ (red h hh)).mp this
    exact eq_of_monic_of_associated (hs g hg).1 (hs h hh).1
      ((hs g hg).2.associated_of_dvd (hs h hh).2 this)
  -- the class of the product of the `g(θ) ^ e g` is zero
  have zero : ∏ g ∈ s, Ψ p θ g ^ e g = 0 := by
    rw [← (ker _).mpr dvd_rfl, hf, map_prod]
    exact Finset.prod_congr rfl fun g _ => (map_pow _ _ _).symm
  refine ⟨?_, fun g hg => ⟨prime g hg, card g hg⟩, inj, fun P hP => ⟨fun h => ?_, ?_⟩⟩
  · -- Step 3
    have le : ∏ g ∈ s, Q g ^ e g ≤ Ideal.span {(p : 𝓞 K)} := by
      have kerm : RingHom.ker mk = Ideal.span {(p : 𝓞 K)} := Ideal.mk_ker
      rw [← kerm, ← Ideal.map_eq_bot_iff_le_ker, ← Ideal.mapHom_apply, map_prod]
      have (g) (hg : g ∈ s) : Ideal.mapHom mk (Q g ^ e g) = Ideal.span {Ψ p θ g ^ e g} := by
        rw [map_pow, Ideal.mapHom_apply, Ideal.map_span, Set.image_pair, red g hg,
          ← Ideal.span_singleton_pow]
        congr 1
        have : mk (p : 𝓞 K) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        rw [this, Ideal.span_insert_zero]
      rw [Finset.prod_congr rfl this, Ideal.prod_span_singleton, zero, Ideal.span_singleton_eq_bot]
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr le
    -- the norms
    have n1 : Ideal.absNorm (∏ g ∈ s, Q g ^ e g) = p ^ Module.finrank ℚ K := by
      rw [map_prod, ← degree θ hθ,
        ← (minpoly.monic θ.isIntegral).natDegree_map (Int.castRingHom (ZMod p)), hf,
        natDegree_prod_of_monic _ _ fun g hg => (hs g hg).1.pow _, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun g hg => ?_
      have : Ideal.absNorm (Q g) = p ^ g.natDegree := (absNorm_eq _).trans (card g hg)
      rw [map_pow, this, (hs g hg).1.natDegree_pow, ← pow_mul, mul_comm]
    have n2 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K :=
      (absNorm_eq _).trans card_red
    have nJ : Ideal.absNorm J = 1 := by
      have := congrArg Ideal.absNorm hJ
      rw [map_mul, n1, n2] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) (by rw [← this, mul_one])
    rw [hJ, Ideal.absNorm_eq_one_iff.mp nJ, Ideal.mul_top]
  · -- Step 2, each prime ideal that contains `p` is one of them
    have : ∏ g ∈ s, aeval θ (F g) ^ e g ∈ P := by
      have : mk (∏ g ∈ s, aeval θ (F g) ^ e g) = 0 := by
        rw [map_prod, ← zero]
        exact Finset.prod_congr rfl fun g hg => by rw [map_pow, red g hg]
      exact ((Ideal.span_singleton_le_iff_mem _).mpr h) (Ideal.Quotient.eq_zero_iff_mem.mp this)
    obtain ⟨g, hg, h'⟩ := hP.prod_mem_iff.mp this
    have le : Q g ≤ P := Ideal.span_le.mpr (by
      rintro x (rfl | rfl)
      · exact h
      · exact hP.mem_of_pow_mem _ h')
    have ne : Q g ≠ ⊥ := fun e => by
      have := pQ g
      rw [e, Ideal.mem_bot] at this
      exact hp.out.ne_zero (by exact_mod_cast this)
    exact ⟨g, hg, (((prime g hg).isMaximal ne).eq_of_le hP.ne_top le).symm⟩
  · rintro ⟨g, -, rfl⟩
    exact pQ g

end Arche.Lessons.Frobenius.Factorisation
