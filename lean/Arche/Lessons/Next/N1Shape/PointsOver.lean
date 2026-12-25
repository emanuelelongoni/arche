import Arche.Lessons.Next.N1Shape.Fibre
import Arche.Lessons.Next.N1Shape.Integers
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-!
# How many points over each number?

Certificate for `x.ring.spec.points-over.solution`.  Part (a) uses the certified `ring.spec.fibre`,
part (b) the certified example `ring.spec.eg-integers`, part (c) part (d) of `ring.spec.map`.
-/

open PrimeSpectrum Polynomial

namespace Arche.Lessons.Next.N1Shape.PointsOver

/-! ### Part (a) -/

/-- `k[X]/(6X)`. -/
noncomputable abbrev Q6 (k : Type) [CommRing k] : Type := k[X] ⧸ Ideal.span {(C 6 * X : k[X])}

/-- The ring `S = ℤ[X]/(6X)`. -/
noncomputable abbrev S : Type := Q6 ℤ

/-- The map `ℤ → S`. -/
noncomputable abbrev φ : ℤ →+* S := Int.castRingHom S

/-- Step 1: if `6` is not `0` in the field `k`, then `k[X]/(6X) = k[X]/(X)`, and this is `k`. -/
theorem quotient_field (k : Type) [Field k] (h : (6 : k) ≠ 0) : Nonempty (Q6 k ≃+* k) := by
  have e : Ideal.span {(C 6 * X : k[X])} = RingHom.ker (constantCoeff : k[X] →+* k) := by
    rw [ker_constantCoeff]
    exact Ideal.span_singleton_mul_left_unit (isUnit_C.2 h.isUnit) _
  exact ⟨(Ideal.quotEquivOfEq e).trans
    (RingHom.quotientKerEquivOfSurjective constantCoeff_surjective)⟩

/-- Step 1: `ℤ[X]/(p)` is `𝔽_p[X]`. -/
noncomputable def reduce (p : ℕ) :
    ℤ[X] ⧸ (Ideal.span {(p : ℤ)}).map (C : ℤ →+* ℤ[X]) ≃+* (ZMod p)[X] :=
  (Ideal.quotEquivOfEq (by rw [ker_mapRingHom, ZMod.ker_intCastRingHom])).trans
  (RingHom.quotientKerEquivOfSurjective (f := mapRingHom (Int.castRingHom (ZMod p)))
    (map_surjective _ (ZMod.ringHom_surjective _)))

theorem reduce_mk (p : ℕ) (f : ℤ[X]) :
    reduce p (Ideal.Quotient.mk _ f) = f.map (Int.castRingHom (ZMod p)) := rfl

/-- The image of a principal ideal under `T → T/J ≃ B`. -/
theorem map_span_quotient {T B : Type} [CommRing T] [CommRing B] (J : Ideal T) (g : T ⧸ J ≃+* B)
    (f : T) : ((Ideal.span {f}).map (Ideal.Quotient.mk J)).map (g : T ⧸ J →+* B) =
      Ideal.span {g (Ideal.Quotient.mk J f)} := by
  rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
  rfl

/-- Step 1: `S/pS` is `𝔽_p[X]/(6X)`. -/
theorem modulo (p : ℕ) :
    Nonempty (S ⧸ (Ideal.span {(p : ℤ)}).map φ ≃+* Q6 (ZMod p)) := by
  have h : (Ideal.span {(p : ℤ)}).map φ = ((Ideal.span {(p : ℤ)}).map (C : ℤ →+* ℤ[X])).map
      (Ideal.Quotient.mk (Ideal.span {(C 6 * X : ℤ[X])})) := by
    rw [Ideal.map_map]
    congr 1
  refine ⟨(Ideal.quotEquivOfEq h).trans ((DoubleQuot.quotQuotEquivComm _ _).trans
    (Ideal.quotientEquiv _ _ (reduce p) ?_))⟩
  refine Eq.trans ?_ (map_span_quotient _ (reduce p) _).symm
  rw [reduce_mk]
  rw [Polynomial.map_mul, map_C, map_X, map_ofNat (Int.castRingHom (ZMod p)) 6]

theorem maximal {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible

/-- Step 1: by part (b) of `ring.spec.fibre` the points over `p` are those of `𝔽_p[X]/(6X)`. -/
theorem points_prime {p : ℕ} (hp : p.Prime) :
    Nonempty ({Q : PrimeSpectrum S | Q.asIdeal.comap φ = Ideal.span {(p : ℤ)}} ≃
      PrimeSpectrum (Q6 (ZMod p))) := by
  obtain ⟨-, e, -⟩ := Fibre.spec_fibre.2.1 ℤ S φ (Ideal.span {(p : ℤ)}) (maximal hp)
  obtain ⟨g⟩ := modulo p
  exact ⟨e.symm.toEquiv.trans (comapEquiv g).toEquiv⟩

/-- Step 1: the ring over `(0)` is `ℚ[X]/(6X)`, and this is `ℚ`. -/
theorem fractions_zero : Nonempty (Fibre.Fractions φ ⊥ ⧸ Fibre.extended φ ⊥ ≃+* Q6 ℚ) := by
  -- the map `f ↦ f(0)` from `S` to `ℚ`
  let ev : S →+* ℚ := Ideal.Quotient.lift _ (eval₂RingHom (Int.castRingHom ℚ) 0) (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
    simp)
  have evφ : ∀ n : ℤ, ev (φ n) = n := fun n => by simp
  have hu : ∀ y : Fibre.denominators φ ⊥, IsUnit (ev y) := by
    rintro ⟨_, r, hr, rfl⟩
    have hr0 : r ≠ 0 := fun h => hr (h ▸ Ideal.zero_mem _)
    exact ((evφ r).symm ▸ (Int.cast_ne_zero.2 hr0 : (r : ℚ) ≠ 0)).isUnit
  let ψ : Fibre.Fractions φ ⊥ →+* ℚ := IsLocalization.lift hu
  have hψ : ∀ a, ψ (algebraMap S _ a) = ev a := IsLocalization.lift_eq hu
  have unit : ∀ r : ℤ, r ≠ 0 → IsUnit (algebraMap S (Fibre.Fractions φ ⊥) (φ r)) := fun r hr =>
    IsLocalization.map_units _ (⟨φ r, r, fun h => hr (Ideal.mem_bot.1 h), rfl⟩ :
      Fibre.denominators φ ⊥)
  -- `X` is `0` among the fractions, since `6X = 0`
  have hX : algebraMap S (Fibre.Fractions φ ⊥) (Ideal.Quotient.mk _ X) = 0 := by
    refine (unit 6 (by norm_num)).mul_right_eq_zero.1 ?_
    rw [← map_mul, show φ 6 * Ideal.Quotient.mk _ X = 0 from
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  have bij : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_zero ψ).2 fun x hx => ?_, fun q => ?_⟩
    · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Fibre.denominators φ ⊥) x
      have h : ev a = 0 := by
        rw [← hψ, ← IsLocalization.mk'_spec (Fibre.Fractions φ ⊥) a s, map_mul, hx, zero_mul]
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      have h0 : f.coeff 0 = 0 := by
        have : ((f.coeff 0 : ℤ) : ℚ) = 0 := by
          rw [← h]; simp [ev, eval₂_at_zero]
        exact_mod_cast this
      obtain ⟨g, rfl⟩ := X_dvd_iff.2 h0
      rw [IsLocalization.mk'_eq_iff_eq_mul, zero_mul, map_mul, map_mul, hX, zero_mul]
    · have hd : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      obtain ⟨v, hv⟩ := unit _ hd
      refine ⟨algebraMap S _ (φ q.num) * (v⁻¹ : (Fibre.Fractions φ ⊥)ˣ), ?_⟩
      have h1 : ψ (v⁻¹ : (Fibre.Fractions φ ⊥)ˣ) * q.den = 1 := by
        have : ψ v = q.den := by rw [hv, hψ, evφ]; norm_cast
        rw [← this, ← map_mul, Units.inv_mul, map_one]
      have hq0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
      rw [map_mul, hψ, evφ, eq_div_of_mul_eq hq0 h1, mul_one_div, Rat.num_div_den]
  obtain ⟨g⟩ := quotient_field ℚ (by norm_num)
  have h0 : Fibre.extended φ ⊥ = ⊥ := Ideal.map_bot
  exact ⟨((Ideal.quotEquivOfEq h0).trans (RingEquiv.quotientBot _)).trans
    ((RingEquiv.ofBijective ψ bij).trans g.symm)⟩

/-- Step 1: by part (a) of `ring.spec.fibre` the points over `(0)` are those of `ℚ[X]/(6X)`. -/
theorem points_zero : Nonempty ({Q : PrimeSpectrum S | Q.asIdeal.comap φ = ⊥} ≃
    PrimeSpectrum (Q6 ℚ)) := by
  obtain ⟨e, -⟩ := Fibre.spec_fibre.1 ℤ S φ ⊥
  obtain ⟨g⟩ := fractions_zero
  exact ⟨e.symm.toEquiv.trans (comapEquiv g).toEquiv⟩

/-- A ring that is a field has one prime ideal. -/
theorem one_point {A k : Type} [CommRing A] [Field k] (g : A ≃+* k) :
    Nat.card (PrimeSpectrum A) = 1 := by
  rw [Nat.card_congr (comapEquiv g).toEquiv]
  exact Nat.card_unique

/-- Step 2: `𝔽_p[X]` has the different prime ideals `(0)`, `(X)` and `(X - 1)`. -/
theorem three_points (k : Type) [Field k] : ∃ P₀ P₁ P₂ : PrimeSpectrum k[X],
    P₀.asIdeal = ⊥ ∧ P₁.asIdeal = Ideal.span {X} ∧ P₂.asIdeal = Ideal.span {X - C 1} ∧
      P₀ ≠ P₁ ∧ P₀ ≠ P₂ ∧ P₁ ≠ P₂ := by
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨_, (Ideal.span_singleton_prime X_ne_zero).2 prime_X⟩,
    ⟨_, (Ideal.span_singleton_prime (X_sub_C_ne_zero 1)).2 (prime_X_sub_C 1)⟩, rfl, rfl, rfl,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact X_ne_zero (Ideal.span_singleton_eq_bot.1 (congrArg asIdeal h).symm)
  · exact X_sub_C_ne_zero (1 : k) (Ideal.span_singleton_eq_bot.1 (congrArg asIdeal h).symm)
  · have h' : Ideal.span {(X : k[X])} = Ideal.span {X - C (1 : k)} := congrArg asIdeal h
    have hX : (X : k[X]) ∈ Ideal.span {X - C (1 : k)} := h' ▸ Ideal.mem_span_singleton_self X
    have := dvd_iff_isRoot.1 (Ideal.mem_span_singleton.1 hX)
    simp at this

/-- Step 2: if `6 = 0` in `k`, then `k[X]/(6X)` is `k[X]`. -/
theorem quotient_zero (k : Type) [Field k] (h : (6 : k) = 0) : Nonempty (Q6 k ≃+* k[X]) := by
  have e : Ideal.span {(C 6 * X : k[X])} = ⊥ := by simp [h]
  exact ⟨(Ideal.quotEquivOfEq e).trans (RingEquiv.quotientBot _)⟩

/-- Step 2, for `p = 2` and `p = 3`: there are at least three points over `p`. -/
theorem many {p : ℕ} (hp : p.Prime) (h6 : p ∣ 6) : ∃ Q₀ Q₁ Q₂ : PrimeSpectrum S,
    Q₀.asIdeal.comap φ = Ideal.span {(p : ℤ)} ∧ Q₁.asIdeal.comap φ = Ideal.span {(p : ℤ)} ∧
      Q₂.asIdeal.comap φ = Ideal.span {(p : ℤ)} ∧ Q₀ ≠ Q₁ ∧ Q₀ ≠ Q₂ ∧ Q₁ ≠ Q₂ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := points_prime hp
  obtain ⟨g⟩ := quotient_zero (ZMod p) (by exact_mod_cast (ZMod.natCast_eq_zero_iff 6 p).2 h6)
  obtain ⟨P₀, P₁, P₂, -, -, -, h01, h02, h12⟩ := three_points (ZMod p)
  let u := (e.trans (comapEquiv g).toEquiv).symm
  have inj : Function.Injective fun P => (u P : PrimeSpectrum S) :=
    Subtype.val_injective.comp u.injective
  exact ⟨u P₀, u P₁, u P₂, (u P₀).2, (u P₁).2, (u P₂).2, inj.ne h01, inj.ne h02, inj.ne h12⟩

/-- Step 1, for the other primes. -/
theorem single {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    Nat.card {Q : PrimeSpectrum S | Q.asIdeal.comap φ = Ideal.span {(p : ℤ)}} = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h6 : ¬p ∣ 2 * 3 := fun h => (hp.dvd_mul.1 h).elim
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h))
    (fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h))
  obtain ⟨e⟩ := points_prime hp
  obtain ⟨g⟩ := quotient_field (ZMod p) fun h => h6 ((ZMod.natCast_eq_zero_iff 6 p).1
    (by exact_mod_cast h))
  rw [Nat.card_congr e, one_point g]

theorem single_zero : Nat.card {Q : PrimeSpectrum S | Q.asIdeal.comap φ = ⊥} = 1 := by
  obtain ⟨e⟩ := points_zero
  obtain ⟨g⟩ := quotient_field ℚ (by norm_num)
  rw [Nat.card_congr e, one_point g]

/-! ### Part (b) -/

/-- The ring `R` of the rational numbers with a denominator prime to `5`. -/
abbrev R : Subring ℚ := Integers.S

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem den_ne (r : R) : (((r : ℚ).den : ℕ) : ZMod 5) ≠ 0 := fun h =>
  r.2 ((ZMod.natCast_eq_zero_iff _ 5).1 h)

/-- The remainder modulo `5` of `a/b` is `a` times the inverse of `b`. -/
def remainder : R →+* ZMod 5 where
  toFun r := ((r : ℚ).num : ZMod 5) / ((r : ℚ).den : ZMod 5)
  map_one' := by simp
  map_zero' := by simp
  map_add' r s := by
    simpa only [Rat.cast_def, Subring.coe_add] using
      Rat.cast_add_of_ne_zero (α := ZMod 5) (den_ne r) (den_ne s)
  map_mul' r s := by
    simpa only [Rat.cast_def, Subring.coe_mul] using
      Rat.cast_mul_of_ne_zero (α := ZMod 5) (den_ne r) (den_ne s)

/-- The map `φ` of part (b). -/
def pair : R →+* ℚ × ZMod 5 := R.subtype.prod remainder

/-- The point `0 × ℤ/5`. -/
def A : PrimeSpectrum (ℚ × ZMod 5) := ⟨RingHom.ker (RingHom.fst ℚ (ZMod 5)), RingHom.ker_isPrime _⟩

/-- The point `ℚ × 0`. -/
def B : PrimeSpectrum (ℚ × ZMod 5) := ⟨RingHom.ker (RingHom.snd ℚ (ZMod 5)), RingHom.ker_isPrime _⟩

/-- Step 3: these are all points. -/
theorem two (Q : PrimeSpectrum (ℚ × ZMod 5)) : Q = A ∨ Q = B :=
  (Fibre.primes_product Q).imp (fun h => PrimeSpectrum.ext h) fun h => PrimeSpectrum.ext h

/-- Step 3: the inverse image of `0 × ℤ/5` is `(0)`. -/
theorem pull_A : comap pair A = Integers.Q₀ := by
  ext r
  show (r : ℚ) = 0 ↔ r ∈ (⊥ : Ideal R)
  rw [Ideal.mem_bot]
  exact_mod_cast Iff.rfl

/-- Step 3: the inverse image of `ℚ × 0` is `(5)`. -/
theorem pull_B : comap pair B = Integers.Q₅ := by
  refine (Integers.two_points _).resolve_left fun h => ?_
  have h5 : (5 : R) ∈ (comap pair B).asIdeal := by
    show remainder 5 = 0
    rw [map_ofNat]
    rfl
  exact Integers.five_ne_zero (Ideal.mem_bot.1 (h ▸ h5 : (5 : R) ∈ Integers.Q₀.asIdeal))

/-- Step 3. -/
theorem bijective : Function.Bijective (comap pair) := by
  constructor
  · intro Q Q' h
    rcases two Q with rfl | rfl <;> rcases two Q' with rfl | rfl
    · rfl
    · exact absurd (by rw [← pull_A, ← pull_B, h]) Integers.Q_ne
    · exact absurd (by rw [← pull_A, ← pull_B, h]) Integers.Q_ne
    · rfl
  · intro P
    rcases Integers.two_points P with rfl | rfl
    · exact ⟨A, pull_A⟩
    · exact ⟨B, pull_B⟩

/-- Step 4: both points of the space of `ℚ × ℤ/5` are closed. -/
theorem closed (Q : PrimeSpectrum (ℚ × ZMod 5)) : IsClosed {Q} := by
  rw [isClosed_singleton_iff_isMaximal]
  rcases two Q with rfl | rfl
  · exact RingHom.ker_isMaximal_of_surjective _ Prod.fst_surjective
  · exact RingHom.ker_isMaximal_of_surjective _ Prod.snd_surjective

/-- Step 4: a homeomorphism would make the point `(0)` closed. -/
theorem not_homeomorph : ¬IsHomeomorph (comap pair) := fun h => Integers.not_closed_Q₀ (by
  have := h.isClosedMap _ (closed A)
  rwa [Set.image_singleton, pull_A] at this)

/-! ### Part (c) -/

/-- Step 5. -/
theorem dense_iff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (∀ U : Set (PrimeSpectrum R), IsOpen U → U.Nonempty → ∃ Q, comap φ Q ∈ U) ↔
      ∀ a ∈ RingHom.ker φ, IsNilpotent a := by
  have h1 : (∀ U : Set (PrimeSpectrum R), IsOpen U → U.Nonempty → ∃ Q, comap φ Q ∈ U) ↔
      closure (Set.range (comap φ)) = Set.univ := by
    rw [← dense_iff_closure_eq, dense_iff_inter_open]
    refine forall₃_congr fun U _ _ => ?_
    exact ⟨fun ⟨Q, h⟩ => ⟨_, h, Q, rfl⟩, fun ⟨_, h, Q, e⟩ => ⟨Q, e ▸ h⟩⟩
  rw [h1, Map.closure_part, Set.eq_univ_iff_forall]
  constructor
  · intro h a ha
    exact nilpotent_iff_mem_prime.2 fun J hJ => h ⟨J, hJ⟩ ha
  · intro h P a ha
    exact nilpotent_iff_mem_prime.1 (h a ha) P.asIdeal P.isPrime

/-- `x.ring.spec.points-over.solution`, parts (a), (b) and (c). -/
theorem points_over :
    -- (a)
    (Nat.card {Q : PrimeSpectrum S | Q.asIdeal.comap (Int.castRingHom S) = ⊥} = 1 ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 →
        Nat.card {Q : PrimeSpectrum S |
          Q.asIdeal.comap (Int.castRingHom S) = Ideal.span {(p : ℤ)}} = 1) ∧
      ∀ p : ℕ, p = 2 ∨ p = 3 →
        Nonempty ({Q : PrimeSpectrum S | Q.asIdeal.comap (Int.castRingHom S) = Ideal.span {(p : ℤ)}} ≃
          PrimeSpectrum (ZMod p)[X]) ∧
        ∃ Q₀ Q₁ Q₂ : PrimeSpectrum S, Q₀.asIdeal.comap (Int.castRingHom S) = Ideal.span {(p : ℤ)} ∧
          Q₁.asIdeal.comap (Int.castRingHom S) = Ideal.span {(p : ℤ)} ∧
          Q₂.asIdeal.comap (Int.castRingHom S) = Ideal.span {(p : ℤ)} ∧
          Q₀ ≠ Q₁ ∧ Q₀ ≠ Q₂ ∧ Q₁ ≠ Q₂) ∧
    -- (b)
    ((∀ q : ℚ, q ∈ R ↔ ¬5 ∣ q.den) ∧
      (∀ r : R, pair r = ((r : ℚ), ((r : ℚ).num : ZMod 5) / ((r : ℚ).den : ZMod 5))) ∧
      Function.Bijective (comap pair) ∧ ¬IsHomeomorph (comap pair)) ∧
    -- (c)
    ∀ (R S : Type*) [CommRing R] [CommRing S] (φ : R →+* S),
      (∀ U : Set (PrimeSpectrum R), IsOpen U → U.Nonempty → (U ∩ Set.range (comap φ)).Nonempty) ↔
        ∀ a ∈ RingHom.ker φ, IsNilpotent a := by
  refine ⟨⟨single_zero, fun p => single, fun p h => ?_⟩,
    ⟨fun _ => Iff.rfl, fun _ => rfl, bijective, not_homeomorph⟩, fun R S _ _ φ => ?_⟩
  · have hp : p.Prime := by rcases h with rfl | rfl <;> norm_num
    have h6 : p ∣ 6 := by rcases h with rfl | rfl <;> norm_num
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨e⟩ := points_prime hp
    obtain ⟨g⟩ := quotient_zero (ZMod p) (by exact_mod_cast (ZMod.natCast_eq_zero_iff 6 p).2 h6)
    exact ⟨⟨e.trans (comapEquiv g).toEquiv⟩, many hp h6⟩
  · rw [← dense_iff]
    refine forall₃_congr fun U _ _ => ?_
    exact ⟨fun ⟨_, h, Q, e⟩ => ⟨Q, e ▸ h⟩, fun ⟨Q, h⟩ => ⟨_, h, Q, rfl⟩⟩

end Arche.Lessons.Next.N1Shape.PointsOver
