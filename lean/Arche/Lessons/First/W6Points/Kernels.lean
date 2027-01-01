import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic

/-!
# Prime ideals are what maps to fields send to zero

Certificates for `ring.points.kernels.proof` and `ring.points.false-pullback.witness`.  From Mathlib
come the facts the prose cites: when a quotient is a domain or a field, that a domain lies in its
field of fractions, and that a ring map descends to a quotient.  Mathlib's theorems on kernels of
maps to domains and fields, and on inverse images of prime and maximal ideals, are not used.
-/

namespace Arche.Lessons.First.W6Points.Kernels

universe u v w

section Proof

variable {R : Type u} [CommRing R]

/-- Step 1. The kernel of a homomorphism to a field is a prime ideal. -/
theorem kernel_prime {K : Type v} [Field K] (f : R →+* K) : (RingHom.ker f).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : R) ∈ RingHom.ker f := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · rw [RingHom.mem_ker, map_mul] at hab
    exact mul_eq_zero.1 hab

/-- Step 2. A prime ideal is the kernel of the composite `R → R/P → K`, where `K` is the field of
fractions of `R/P`. -/
theorem prime_kernel (P : Ideal R) (hP : P.IsPrime) :
    ∃ (K : Type u) (_ : Field K) (f : R →+* K), RingHom.ker f = P := by
  have : IsDomain (R ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).2 hP
  refine ⟨FractionRing (R ⧸ P), inferInstance,
    (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P), ?_⟩
  ext a
  rw [RingHom.mem_ker, RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))),
    Ideal.Quotient.eq_zero_iff_mem]

/-- Step 3, first half. A maximal ideal is the kernel of the surjective map to the quotient. -/
theorem maximal_kernel (M : Ideal R) (hM : M.IsMaximal) :
    ∃ (K : Type u) (_ : Field K) (f : R →+* K), Function.Surjective f ∧ RingHom.ker f = M := by
  let F : Field (R ⧸ M) := ((Ideal.Quotient.maximal_ideal_iff_isField_quotient M).1 hM).toField
  refine ⟨R ⧸ M, F, Ideal.Quotient.mk M, Ideal.Quotient.mk_surjective, ?_⟩
  ext a
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The map `R/M → K` of Step 3 is bijective. -/
theorem descend {K : Type v} [Field K] (f : R →+* K) (hf : Function.Surjective f) :
    ∃ e : (R ⧸ RingHom.ker f) ≃+* K, ∀ a, e (Ideal.Quotient.mk _ a) = f a := by
  let φ : (R ⧸ RingHom.ker f) →+* K := Ideal.Quotient.lift (RingHom.ker f) f fun _ h => h
  have hφ : ∀ a, φ (Ideal.Quotient.mk _ a) = f a := fun a => Ideal.Quotient.lift_mk _ _ _
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hφ] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  have surj : Function.Surjective φ := fun k => by
    obtain ⟨a, rfl⟩ := hf k
    exact ⟨_, hφ a⟩
  exact ⟨RingEquiv.ofBijective φ ⟨inj, surj⟩, hφ⟩

/-- Step 3, second half. The kernel of a surjective homomorphism to a field is maximal. -/
theorem kernel_maximal {K : Type v} [Field K] (f : R →+* K) (hf : Function.Surjective f) :
    (RingHom.ker f).IsMaximal := by
  obtain ⟨e, -⟩ := descend f hf
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).2
    (e.toMulEquiv.isField (Field.toIsField K))

/-- `R` is a domain exactly if the zero ideal is prime. -/
theorem domain_iff : IsDomain R ↔ (⊥ : Ideal R).IsPrime := by
  constructor
  · intro _
    refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
    · have h1 : (1 : R) ∈ (⊥ : Ideal R) := h ▸ Submodule.mem_top
      exact one_ne_zero (Ideal.mem_bot.1 h1)
    · simpa only [Ideal.mem_bot, mul_eq_zero] using hab
  · intro h
    have : Nontrivial R := ⟨1, 0, fun h1 => h.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_bot.2 h1))⟩
    have : NoZeroDivisors R := ⟨fun {a b} hab => h.mem_or_mem (Ideal.mem_bot.2 hab)⟩
    exact NoZeroDivisors.to_isDomain R

/-- Step 4. A domain is, up to isomorphism, a subring of a field, and conversely. -/
theorem domain_subring : IsDomain R ↔
    ∃ (K : Type u) (_ : Field K) (S : Subring K), Nonempty (R ≃+* S) := by
  rw [domain_iff]
  constructor
  · intro h
    obtain ⟨K, F, f, hf⟩ := prime_kernel ⊥ h
    have inj : Function.Injective f := (RingHom.injective_iff_ker_eq_bot f).2 hf
    exact ⟨K, F, f.range, ⟨RingEquiv.ofBijective f.rangeRestrict
      ⟨fun a b hab => inj (congrArg Subtype.val hab), f.rangeRestrict_surjective⟩⟩⟩
  · rintro ⟨K, F, S, ⟨e⟩⟩
    have hk : RingHom.ker (S.subtype.comp e.toRingHom) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).1 (Subtype.val_injective.comp e.injective)
    exact hk ▸ kernel_prime (S.subtype.comp e.toRingHom)

/-- Step 5. For two surjective homomorphisms the rule `θ(f(a)) = g(a)` defines an isomorphism exactly if the kernels are equal. -/
theorem same_kernel {K : Type v} {L : Type w} [Field K] [Field L] (f : R →+* K) (g : R →+* L)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    RingHom.ker f = RingHom.ker g ↔ ∃ θ : K ≃+* L, ∀ a, g a = θ (f a) := by
  constructor
  · intro h
    have key : ∀ a b, f a = f b ↔ g a = g b := fun a b => by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, h, RingHom.mem_ker, map_sub, sub_eq_zero]
    let t : K → L := fun k => g (Function.surjInv hf k)
    have ht : ∀ a, t (f a) = g a := fun a => (key _ _).1 (Function.surjInv_eq hf (f a))
    let θ : K →+* L :=
      { toFun := t
        map_one' := by rw [← map_one f, ht, map_one]
        map_zero' := by rw [← map_zero f, ht, map_zero]
        map_add' := fun x y => by
          obtain ⟨a, rfl⟩ := hf x
          obtain ⟨b, rfl⟩ := hf y
          rw [← map_add, ht, ht, ht, map_add]
        map_mul' := fun x y => by
          obtain ⟨a, rfl⟩ := hf x
          obtain ⟨b, rfl⟩ := hf y
          rw [← map_mul, ht, ht, ht, map_mul] }
    have inj : Function.Injective θ := fun x y hxy => by
      obtain ⟨a, rfl⟩ := hf x
      obtain ⟨b, rfl⟩ := hf y
      exact (key a b).2 ((ht a).symm.trans (hxy.trans (ht b)))
    have surj : Function.Surjective θ := fun l => by
      obtain ⟨a, rfl⟩ := hg l
      exact ⟨f a, ht a⟩
    exact ⟨RingEquiv.ofBijective θ ⟨inj, surj⟩, fun a => (ht a).symm⟩
  · rintro ⟨θ, h⟩
    ext a
    rw [RingHom.mem_ker, RingHom.mem_ker, h, map_eq_zero_iff θ θ.injective]

end Proof

/-- `ring.points.kernels.proof`. Parts (a), (b), (c) and (d). -/
theorem kernels (R : Type u) [CommRing R] :
    (∀ I : Ideal R, I.IsPrime ↔ ∃ (K : Type u) (_ : Field K) (f : R →+* K), RingHom.ker f = I) ∧
    (∀ I : Ideal R, I.IsMaximal ↔ ∃ (K : Type u) (_ : Field K) (f : R →+* K),
      Function.Surjective f ∧ RingHom.ker f = I) ∧
    (IsDomain R ↔ ∃ (K : Type u) (_ : Field K) (S : Subring K), Nonempty (R ≃+* S)) ∧
    ∀ (K : Type v) (L : Type w) [Field K] [Field L] (f : R →+* K) (g : R →+* L),
      Function.Surjective f → Function.Surjective g →
        (RingHom.ker f = RingHom.ker g ↔ ∃ θ : K ≃+* L, ∀ a, g a = θ (f a)) := by
  refine ⟨fun I => ⟨prime_kernel I, ?_⟩, fun I => ⟨maximal_kernel I, ?_⟩, domain_subring,
    fun K L _ _ f g hf hg => same_kernel f g hf hg⟩
  · rintro ⟨K, _, f, rfl⟩
    exact kernel_prime f
  · rintro ⟨K, _, f, hf, rfl⟩
    exact kernel_maximal f hf

section FalsePullback

/-- The refuted claim: inverse images of maximal ideals are maximal. -/
def Claim : Prop :=
  ∀ (R T : Type) [CommRing R] [CommRing T] (f : R →+* T) (M : Ideal T),
    M.IsMaximal → (M.comap f).IsMaximal

/-- The only ideals of the rational numbers are `{0}` and `ℚ`. -/
theorem ideals_rat (I : Ideal ℚ) : I = ⊥ ∨ I = ⊤ := by
  by_cases h : ∃ x ∈ I, x ≠ 0
  · obtain ⟨x, hx, h0⟩ := h
    right
    rw [Ideal.eq_top_iff_one, ← inv_mul_cancel₀ h0]
    exact I.mul_mem_left _ hx
  · left
    push Not at h
    exact (Submodule.eq_bot_iff I).2 h

theorem bot_maximal : (⊥ : Ideal ℚ).IsMaximal := by
  refine ⟨⟨fun h => ?_, fun J hJ => (ideals_rat J).resolve_left hJ.ne'⟩⟩
  have h1 : (1 : ℚ) ∈ (⊥ : Ideal ℚ) := h ▸ Submodule.mem_top
  exact one_ne_zero (Ideal.mem_bot.1 h1)

theorem comap_bot : (⊥ : Ideal ℚ).comap (Int.castRingHom ℚ) = ⊥ := by
  ext n
  simp [Ideal.mem_comap]

/-- The zero ideal is contained in the proper ideal of the even numbers. -/
theorem below_even : (⊥ : Ideal ℤ) < Ideal.span {2} ∧ Ideal.span {(2 : ℤ)} ≠ ⊤ := by
  constructor
  · rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
    norm_num
  · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    norm_num

theorem not_maximal : ¬ (⊥ : Ideal ℤ).IsMaximal := fun h =>
  below_even.2 (h.1.2 _ below_even.1)

theorem not_claim : ¬ Claim := fun H =>
  not_maximal (comap_bot ▸ H ℤ ℚ (Int.castRingHom ℚ) ⊥ bot_maximal)

/-- If `M` is the kernel of `g : T → K`, then `g ∘ f : R → K` has the kernel `f⁻¹(M)`, since `g (f a) = 0` means
`f a ∈ M`. -/
theorem ker_comp {R : Type u} {T : Type v} {K : Type w} [CommRing R] [CommRing T] [Field K]
    (f : R →+* T) (g : T →+* K) : RingHom.ker (g.comp f) = (RingHom.ker g).comap f := rfl

/-- The inverse image of a prime ideal is prime: compose with a map to a field. -/
theorem pull_prime {R : Type u} {T : Type v} [CommRing R] [CommRing T] (f : R →+* T) (P : Ideal T)
    (hP : P.IsPrime) : (P.comap f).IsPrime := by
  obtain ⟨K, _, g, rfl⟩ := prime_kernel P hP
  rw [← ker_comp]
  exact kernel_prime _

/-- If `f` is surjective, then so is the composite with a surjective map to a field. -/
theorem pull_maximal {R : Type u} {T : Type v} [CommRing R] [CommRing T] (f : R →+* T)
    (hf : Function.Surjective f) (M : Ideal T) (hM : M.IsMaximal) : (M.comap f).IsMaximal := by
  obtain ⟨K, _, g, hg, rfl⟩ := maximal_kernel M hM
  rw [← ker_comp]
  exact kernel_maximal _ (hg.comp hf)

/-- `ring.points.false-pullback.witness`. The inclusion of `ℤ` in `ℚ` and the failure of the claim;
the kernel of the composite, and that here it is the inclusion, which is not surjective; inverse
images of prime ideals, and of maximal ideals under a surjective homomorphism. -/
theorem false_pullback :
    ((∀ I : Ideal ℚ, I = ⊥ ∨ I = ⊤) ∧ (⊥ : Ideal ℚ).IsMaximal ∧
      (⊥ : Ideal ℚ).comap (Int.castRingHom ℚ) = ⊥ ∧
      ((⊥ : Ideal ℤ) < Ideal.span {2} ∧ Ideal.span {(2 : ℤ)} ≠ ⊤) ∧
      ¬ (⊥ : Ideal ℤ).IsMaximal ∧ ¬ Claim) ∧
    ((∀ (R : Type u) (T : Type v) [CommRing R] [CommRing T] (f : R →+* T) (M : Ideal T),
        M.IsMaximal → ∃ (K : Type v) (_ : Field K) (g : T →+* K), Function.Surjective g ∧
          RingHom.ker g = M ∧ RingHom.ker (g.comp f) = M.comap f) ∧
      Function.Surjective (RingHom.id ℚ) ∧ RingHom.ker (RingHom.id ℚ) = ⊥ ∧
      (RingHom.id ℚ).comp (Int.castRingHom ℚ) = Int.castRingHom ℚ ∧
      ¬ Function.Surjective (Int.castRingHom ℚ)) ∧
    (∀ (R : Type u) (T : Type v) [CommRing R] [CommRing T] (f : R →+* T) (P : Ideal T),
      P.IsPrime → (P.comap f).IsPrime) ∧
    ∀ (R : Type u) (T : Type v) [CommRing R] [CommRing T] (f : R →+* T),
      Function.Surjective f → ∀ M : Ideal T, M.IsMaximal → (M.comap f).IsMaximal := by
  refine ⟨⟨ideals_rat, bot_maximal, comap_bot, below_even, not_maximal, not_claim⟩,
    ⟨?_, Function.surjective_id, ?_, RingHom.id_comp _, ?_⟩,
    fun R T _ _ f P hP => pull_prime f P hP, fun R T _ _ f hf M hM => pull_maximal f hf M hM⟩
  · intro R T _ _ f M hM
    obtain ⟨K, F, g, hg, hk⟩ := maximal_kernel M hM
    exact ⟨K, F, g, hg, hk, by rw [ker_comp, hk]⟩
  · ext x
    simp [RingHom.mem_ker]
  · intro h
    obtain ⟨n, hn⟩ := h (1 / 2)
    have h2 : ((2 * n : ℤ) : ℚ) = (1 : ℤ) := by
      push_cast
      rw [eq_intCast] at hn
      rw [hn]; norm_num
    have := Int.cast_injective (α := ℚ) h2
    omega

end FalsePullback

end Arche.Lessons.First.W6Points.Kernels
