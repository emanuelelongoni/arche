import Arche.Lessons.Next.N1Circle.CircleRings
import Arche.Lessons.Next.N1Circle.Nagata
import Arche.Lessons.Next.N1Circle.SphereDegree
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Circle and sphere behave in opposite ways

The proof of `ring.circle.sphere`: steps 4 and 5, and the theorem. Step 1 is in `CircleRings.lean`,
steps 2 and 3 are in `SphereDegree.lean`.
-/

namespace Arche.Lessons.Next.N1Circle.Sphere

open MvPolynomial (X)
open SphereDegree (S mk)

noncomputable section

/-- Step 4. If `R` has unique factorisation and `0 ∉ M`, then `M⁻¹R` has unique factorisation: a
prime ideal `Q ≠ 0` of `M⁻¹R` contains a prime element `p` of `R`, which stays prime. -/
theorem fractions_unique {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (M : Submonoid R) (h0 : (0 : R) ∉ M) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] : IsDomain S ∧ UniqueFactorizationMonoid S := by
  have hM := le_nonZeroDivisors_of_noZeroDivisors h0
  have dom : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hM
  have inj : Function.Injective (algebraMap R S) := IsLocalization.injective S hM
  refine ⟨dom, (Kaplansky.kaplansky S).mpr fun Q hQ Q0 => ?_⟩
  -- `Q ∩ R` is a prime ideal and not `0`
  have hq : (Q.comap (algebraMap R S)).IsPrime := hQ.comap _
  have q0 : Q.comap (algebraMap R S) ≠ ⊥ := by
    intro e
    obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Q0
    obtain ⟨a, m, rfl⟩ := IsLocalization.exists_mk'_eq M y
    have ha : a ∈ Q.comap (algebraMap R S) := by
      rw [Ideal.mem_comap, ← IsLocalization.mk'_spec S a m]
      exact Q.mul_mem_right _ hy
    rw [e, Ideal.mem_bot] at ha
    exact y0 (by rw [ha, IsLocalization.mk'_zero])
  obtain ⟨p, hpQ, hp⟩ := (Kaplansky.kaplansky R).mp inferInstance _ hq q0
  have nu : ¬ IsUnit (algebraMap R S p) := fun hu => hQ.ne_top (Q.eq_top_of_isUnit_mem hpQ hu)
  refine ⟨algebraMap R S p, hpQ, (map_ne_zero_iff _ inj).mpr hp.ne_zero, nu, fun x y hxy => ?_⟩
  obtain ⟨a, m, rfl⟩ := IsLocalization.exists_mk'_eq M x
  obtain ⟨b, n, rfl⟩ := IsLocalization.exists_mk'_eq M y
  obtain ⟨z, hz⟩ := hxy
  obtain ⟨c, l, rfl⟩ := IsLocalization.exists_mk'_eq M z
  have ha := IsLocalization.mk'_spec S a m
  have hb := IsLocalization.mk'_spec S b n
  have hc := IsLocalization.mk'_spec S c l
  -- `k a b = p c'`
  have e : (l : R) * (a * b) = p * (c * (m * n)) := by
    apply inj
    simp only [map_mul]
    rw [← ha, ← hb, ← hc]
    linear_combination (algebraMap R S l * algebraMap R S m * algebraMap R S n) * hz
  have hl : ¬ p ∣ l := fun h => nu (isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.map_units S l))
  have up {r : R} {k : M} (h : p ∣ r) : algebraMap R S p ∣ IsLocalization.mk' S r k := by
    obtain ⟨d, rfl⟩ := h
    exact ⟨IsLocalization.mk' S d k, IsLocalization.mul_mk'_eq_mk'_of_mul p d k |>.symm⟩
  exact (hp.dvd_or_dvd ((hp.dvd_or_dvd ⟨_, e⟩).resolve_left hl)).imp up up

/-! ## Step 5: the real sphere -/

/-- The element `w = 1 - z` of `S_ℝ`. -/
def w : S ℝ := 1 - mk (X 2)

theorem w_eq : w = mk (SphereDegree.linear 1 0 0 (-1)) := by
  simp [w, SphereDegree.linear, sub_eq_add_neg]

theorem w_ne : w ≠ 0 := by
  rw [w_eq]
  exact SphereDegree.linear_ne (by simp)

/-- The polynomial `x² + y²` over `ℝ`. -/
def cone : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2

/-- `x² + y²` is irreducible over `ℝ`, because `x² + y² = (x + l)(x - l)` with `l = b y` would give
`b² = -1`. -/
theorem cone_prime : Prime cone := by
  refine Irreducible.prime ?_
  let e := MvPolynomial.finSuccEquiv ℝ 1
  rw [← MulEquiv.irreducible_iff e]
  have he : e cone = Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2) := by
    have h1 : e (X 1) = Polynomial.C (X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
    rw [cone, map_add, map_pow, map_pow, h1, map_pow,
      show e (X 0) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero]
  rw [he]
  have hd : (Polynomial.X ^ 2 +
      Polynomial.C (X 0 ^ 2 : MvPolynomial (Fin 1) ℝ)).natDegree = 2 :=
    Polynomial.natDegree_X_pow_add_C
  rw [(Polynomial.monic_X_pow_add_C _ two_ne_zero).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hd]) (by rw [hd]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun l hl => ?_
  have h := (Polynomial.mem_roots'.mp hl).2
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at h
  -- at `y = 1` this says `l(1)² = -1`
  have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℝ)) h
  simp only [map_add, map_pow, MvPolynomial.eval_X, map_zero] at h1
  nlinarith [sq_nonneg (MvPolynomial.eval (fun _ => (1 : ℝ)) l)]

/-- The ring `ℝ[x,y]/(x² + y²)`. -/
abbrev Cone := MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {cone}

instance : IsDomain Cone :=
  have := (Ideal.span_singleton_prime cone_prime.ne_zero).mpr cone_prime
  Ideal.Quotient.isDomain _

/-- Put `z = 1` in a polynomial. -/
def putOne : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![X 0, X 1, 1]

theorem putOne_h : putOne (SphereDegree.h ℝ - 1) = cone := by
  simp [putOne, SphereDegree.h, cone]

/-- The map `S_ℝ → ℝ[x,y]/(x² + y²)` with `z ↦ 1`. -/
def toCone : S ℝ →+* Cone :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (Ideal.span {cone})).comp putOne.toRingHom) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change Ideal.Quotient.mk _ (putOne _) = 0
    rw [map_mul, putOne_h, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul])

theorem toCone_mk (F : MvPolynomial (Fin 3) ℝ) :
    toCone (mk F) = Ideal.Quotient.mk (Ideal.span {cone}) (putOne F) := rfl

/-- The inclusion `ℝ[x,y] → S_ℝ`. -/
def flat : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] S ℝ := MvPolynomial.aeval ![mk (X 0), mk (X 1)]

/-- Modulo `w` one may put `z = 1`. -/
theorem w_dvd_sub (F : MvPolynomial (Fin 3) ℝ) : w ∣ mk F - flat (putOne F) := by
  let q := Ideal.Quotient.mk (Ideal.span {w})
  have hz : q (mk (X 2)) = 1 := by
    rw [← map_one q, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
    exact ⟨-1, by rw [w]; ring⟩
  have e : q.comp mk = (q.comp flat.toRingHom).comp putOne.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · change q (mk (MvPolynomial.C c)) = q (flat (putOne (algebraMap ℝ _ c)))
      rw [AlgHom.commutes, AlgHom.commutes]
      rfl
    · change q (mk (X i)) = q (flat (putOne (X i)))
      fin_cases i
      · simp [putOne, flat]
      · simp [putOne, flat]
      · simpa [putOne, flat] using hz
  have := congrArg (fun g : MvPolynomial (Fin 3) ℝ →+* _ => g F) e
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mp this)

/-- Step 5. `S_ℝ/(w)` is `ℝ[x,y]/(x² + y²)`: the multiples of `w` are the kernel. -/
theorem w_dvd_iff (f : S ℝ) : w ∣ f ↔ toCone f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    have : toCone w = 0 := by
      rw [w, map_sub, map_one, toCone_mk]
      simp [putOne]
    rw [map_mul, this, zero_mul]
  · intro h
    obtain ⟨F, rfl⟩ := SphereDegree.mk_surj f
    rw [toCone_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    obtain ⟨G, hG⟩ := h
    have hc : w ∣ flat cone := by
      refine ⟨1 + mk (X 2), ?_⟩
      simp only [flat, cone, map_add, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, w]
      linear_combination SphereDegree.sphere_eq (K := ℝ)
    have h1 := w_dvd_sub F
    rw [hG, map_mul] at h1
    simpa using dvd_add h1 (hc.mul_right (flat G))

theorem toCone_surjective : Function.Surjective toCone := by
  refine Ideal.Quotient.lift_surjective_of_surjective _ _
    (Ideal.Quotient.mk_surjective.comp fun F => ?_)
  refine ⟨MvPolynomial.aeval ![X 0, X 1] F, ?_⟩
  change (putOne.comp (MvPolynomial.aeval ![X 0, X 1])) F = AlgHom.id ℝ _ F
  congr 1
  ext i
  fin_cases i <;> simp [putOne]

/-- Step 5. The ring `S_ℝ/(w)` is `ℝ[x,y]/(x² + y²)`. -/
def coneIso : (S ℝ ⧸ Ideal.span {w}) ≃+* Cone :=
  (Ideal.quotEquivOfEq (by
    ext f
    rw [Ideal.mem_span_singleton, w_dvd_iff, RingHom.mem_ker])).trans
    (RingHom.quotientKerEquivOfSurjective toCone_surjective)

/-- Step 5. So `w` is prime, because the quotient is an integral domain. -/
theorem w_prime : Prime w := by
  have : IsDomain (S ℝ ⧸ Ideal.span {w}) := coneIso.toMulEquiv.isDomain _
  exact (Ideal.span_singleton_prime w_ne).mp ((Ideal.Quotient.isDomain_iff_prime _).mp this)

/-- The polynomial `1 + X² + Y²`. -/
def den : MvPolynomial (Fin 2) ℝ := 1 + X 0 ^ 2 + X 1 ^ 2

theorem den_ne : den ≠ 0 := by
  intro e
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℝ)) e
  simp [den] at this

/-- The ring `B` of all fractions `F(X,Y)/(1 + X² + Y²)ᵏ`. -/
abbrev B := Localization.Away den

/-- The ring `S_ℝ[1/w]`. -/
abbrev Sw := Localization.Away w

/-- `1/(1 + X² + Y²)` in `B`. -/
def r : B := IsLocalization.Away.invSelf den

/-- The elements `X`, `Y` of `B`. -/
def bX (i : Fin 2) : B := algebraMap (MvPolynomial (Fin 2) ℝ) B (X i)

theorem den_r : (1 + bX 0 ^ 2 + bX 1 ^ 2) * r = 1 := by
  have h : algebraMap _ B den = 1 + bX 0 ^ 2 + bX 1 ^ 2 := by simp [den, bX]
  rw [← h]
  exact IsLocalization.Away.mul_invSelf den

/-- `1/w` in `S_ℝ[1/w]`. -/
def v : Sw := IsLocalization.Away.invSelf w

/-- The elements `x`, `y`, `z` in `S_ℝ[1/w]`. -/
def c (i : Fin 3) : Sw := algebraMap (S ℝ) Sw (mk (X i))

theorem w_v : (1 - c 2) * v = 1 := by
  have h : algebraMap (S ℝ) Sw w = 1 - c 2 :=
    (map_sub (algebraMap (S ℝ) Sw) 1 (mk (X 2))).trans (by rw [map_one]; rfl)
  rw [← h]
  exact IsLocalization.Away.mul_invSelf w

theorem sphere_c : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1 := by
  simpa [c] using congrArg (algebraMap (S ℝ) Sw) SphereDegree.sphere_eq

/-- Step 5. `1 + p² + q² = 2/w` for `p = x/w` and `q = y/w`. -/
theorem den_pq : 1 + (c 0 * v) ^ 2 + (c 1 * v) ^ 2 = 2 * v := by
  linear_combination v ^ 2 * sphere_c + ((1 + c 2) * v - 1) * w_v

/-- The number `1/2` in an algebra over `ℝ`. -/
theorem half_two (R : Type*) [CommRing R] [Algebra ℝ R] : algebraMap ℝ R (1 / 2) * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℝ R) 2, ← map_mul]
  norm_num

/-- The map `ℝ[X,Y] → S_ℝ[1/w]` with `X ↦ p`, `Y ↦ q`. -/
def pq : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Sw := MvPolynomial.aeval ![c 0 * v, c 1 * v]

theorem pq_den : pq den = 2 * v := by
  rw [← den_pq]
  simp [pq, den]

theorem pq_unit : IsUnit (pq.toRingHom den) := by
  change IsUnit (pq den)
  rw [pq_den]
  exact IsUnit.of_mul_eq_one (algebraMap ℝ Sw (1 / 2) * (1 - c 2))
    (by linear_combination 2 * algebraMap ℝ Sw (1 / 2) * w_v + half_two Sw)

/-- The map `B → S_ℝ[1/w]` with `X ↦ p`, `Y ↦ q`. -/
def fromB : B →+* Sw := IsLocalization.Away.lift den pq_unit

theorem fromB_map (F : MvPolynomial (Fin 2) ℝ) : fromB (algebraMap _ B F) = pq F :=
  IsLocalization.Away.lift_eq den pq_unit F

/-- `1/(1 + X² + Y²)` goes to `w/2`. -/
theorem fromB_r : 2 * fromB r = 1 - c 2 := by
  have h : pq den * fromB r = 1 := by
    rw [← fromB_map, ← map_mul, r, IsLocalization.Away.mul_invSelf, map_one]
  rw [pq_den] at h
  linear_combination (1 - c 2) * h - 2 * fromB r * w_v

/-- The map `ℝ[x,y,z] → B` with `x ↦ 2X/(1+X²+Y²)`, `y ↦ 2Y/(1+X²+Y²)`, `z ↦ 1 - 2/(1+X²+Y²)`. -/
def xyz : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] B :=
  MvPolynomial.aeval ![2 * bX 0 * r, 2 * bX 1 * r, 1 - 2 * r]

/-- It respects the equation of the sphere. -/
theorem xyz_sphere : xyz (SphereDegree.h ℝ - 1) = 0 := by
  simp only [xyz, SphereDegree.h, map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val]
  linear_combination 4 * r * den_r

/-- The map `S_ℝ → B`. -/
def ofS : S ℝ →+* B := Ideal.Quotient.lift _ xyz.toRingHom (by
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  change xyz _ = 0
  rw [map_mul, xyz_sphere, zero_mul])

theorem ofS_mk (F : MvPolynomial (Fin 3) ℝ) : ofS (mk F) = xyz F := rfl

theorem ofS_w : ofS w = 2 * r := by
  rw [w, map_sub, map_one, ofS_mk]
  simp [xyz]

theorem ofS_unit : IsUnit (ofS w) := by
  rw [ofS_w]
  exact IsUnit.of_mul_eq_one
    (algebraMap ℝ B (1 / 2) * (1 + bX 0 ^ 2 + bX 1 ^ 2))
    (by linear_combination 2 * algebraMap ℝ B (1 / 2) * den_r + half_two B)

/-- The map `S_ℝ[1/w] → B`. -/
def toB : Sw →+* B := IsLocalization.Away.lift w ofS_unit

theorem toB_map (f : S ℝ) : toB (algebraMap _ Sw f) = ofS f :=
  IsLocalization.Away.lift_eq w ofS_unit f

theorem toB_c (i : Fin 3) : toB (c i) =
    ![2 * bX 0 * r, 2 * bX 1 * r, 1 - 2 * r] i := by
  rw [c, toB_map, ofS_mk, xyz, MvPolynomial.aeval_X]

/-- `1/w` goes to `(1 + X² + Y²)/2`. -/
theorem toB_v : 2 * r * toB v = 1 := by
  have h := congrArg toB w_v
  rw [map_mul, map_sub, map_one, toB_c] at h
  simp only [Matrix.cons_val] at h
  linear_combination h

theorem toB_fromB : toB.comp fromB = RingHom.id B := by
  refine IsLocalization.ringHom_ext (Submonoid.powers den)
    (MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_)
  · change toB (fromB (algebraMap _ B (algebraMap ℝ _ a))) = algebraMap _ B (algebraMap ℝ _ a)
    rw [fromB_map, AlgHom.commutes, IsScalarTower.algebraMap_apply ℝ (S ℝ) Sw, toB_map]
    exact xyz.commutes a
  · change toB (fromB (bX i)) = bX i
    rw [bX, fromB_map, pq, MvPolynomial.aeval_X, ← bX]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, toB_c]
      linear_combination bX 0 * toB_v
    · simp only [Fin.mk_one, Matrix.cons_val, map_mul, toB_c]
      linear_combination bX 1 * toB_v

theorem fromB_toB : fromB.comp toB = RingHom.id Sw := by
  refine IsLocalization.ringHom_ext (Submonoid.powers w)
    (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_))
  · change fromB (toB (algebraMap _ Sw (mk (MvPolynomial.C a)))) = algebraMap _ Sw (algebraMap ℝ _ a)
    rw [toB_map, ofS_mk, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin 2) ℝ) B, fromB_map, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
  · change fromB (toB (c i)) = c i
    rw [toB_c]
    have h (j : Fin 2) : fromB (bX j) = ![c 0 * v, c 1 * v] j := by
      rw [bX, fromB_map, pq, MvPolynomial.aeval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val, map_mul, map_ofNat, h]
      linear_combination c 0 * v * fromB_r + c 0 * w_v
    · simp only [Fin.mk_one, Matrix.cons_val, map_mul, map_ofNat, h]
      linear_combination c 1 * v * fromB_r + c 1 * w_v
    · simp only [Fin.reduceFinMk, Matrix.cons_val, map_sub, map_one, map_mul, map_ofNat]
      linear_combination -fromB_r

/-- Step 5. `B` is the ring `S_ℝ[1/w]`. -/
def iso : B ≃+* Sw := RingEquiv.ofRingHom fromB toB fromB_toB toB_fromB

/-- Step 5. `S_ℝ` has unique factorisation. -/
theorem real_unique : UniqueFactorizationMonoid (S ℝ) := by
  have h0 : (0 : MvPolynomial (Fin 2) ℝ) ∉ Submonoid.powers den := by
    rintro ⟨n, hn⟩
    exact pow_ne_zero n den_ne hn
  have hB := (fractions_unique (Submonoid.powers den) h0 B).2
  have hS : UniqueFactorizationMonoid Sw := iso.toMulEquiv.uniqueFactorizationMonoid hB
  refine Nagata.nagata (S ℝ) SphereDegree.factors (Submonoid.powers w) ?_ Sw hS
  rintro _ ⟨n, rfl⟩
  exact ⟨1, Multiset.replicate n w, isUnit_one,
    fun p hp => Multiset.eq_of_mem_replicate hp ▸ w_prime, by simp⟩

/-- `ring.circle.sphere`: `S_ℝ` and `C_ℂ` are integral domains with unique factorisation, and `C_ℝ`
and `S_ℂ` are integral domains without it. -/
theorem sphere :
    (IsDomain (S ℝ) ∧ UniqueFactorizationMonoid (S ℝ)) ∧
    (IsDomain (CircleRings.Circ ℂ) ∧ UniqueFactorizationMonoid (CircleRings.Circ ℂ)) ∧
    (IsDomain (CircleRings.Circ ℝ) ∧ ¬ UniqueFactorizationMonoid (CircleRings.Circ ℝ)) ∧
    (IsDomain (S ℂ) ∧ ¬ UniqueFactorizationMonoid (S ℂ)) :=
  ⟨⟨inferInstance, real_unique⟩, ⟨CircleRings.complex_pid.1, CircleRings.complex_unique⟩,
    ⟨CircleRings.realIso.toMulEquiv.isDomain _, CircleRings.real_not_unique⟩,
    ⟨inferInstance, SphereDegree.not_unique Complex.I_mul_I⟩⟩

end

end Arche.Lessons.Next.N1Circle.Sphere
