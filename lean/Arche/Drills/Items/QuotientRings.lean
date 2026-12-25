import Arche.Drills.Claims.QuotientRings
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
Certificates for the fixed drills of `ring.quotient.ring`.

Two-sided ideals and congruences are defined as on the page, in
`Arche.Drills.Claims.QuotientRings`. The quotient ring is Mathlib's `R ⧸ J`, and "everything that must
then be zero" is the ideal `Ideal.span` that the named elements generate.
-/

set_option autoImplicit false

open Polynomial Arche.Drills.Claims.QuotientRings

namespace Arche.Drills.Items.QuotientRings

/-- Drill `ring.quotient.ring/how-many-left`: the four quotients have 6, 1, 3 and 1 elements. The
other parts are the reasons in the explanation. -/
theorem how_many_left :
    Nat.card (ℤ ⧸ Ideal.span {(12 : ℤ), 18}) = 6 ∧
    Nat.card (ℤ ⧸ Ideal.span {(8 : ℤ), 15}) = 1 ∧
    Nat.card (ℤ[X] ⧸ Ideal.span {(X : ℤ[X]), 3}) = 3 ∧
    Nat.card (ℚ ⧸ Ideal.span {(5 : ℚ)}) = 1 ∧
    (Ideal.span {(12 : ℤ), 18} = Ideal.span {6} ∧ (18 - 12 : ℤ) = 6) ∧
    (Ideal.span {(8 : ℤ), 15} = ⊤ ∧ (2 * 8 - 15 : ℤ) = 1) ∧
    (∀ p : ℤ[X], Ideal.Quotient.mk (Ideal.span {(X : ℤ[X]), 3}) p
      = Ideal.Quotient.mk _ (C (p.coeff 0))) ∧
    (∀ p : ℤ[X], p ∈ Ideal.span {(X : ℤ[X]), 3} ↔ 3 ∣ p.coeff 0) ∧
    Ideal.span {(5 : ℚ)} = ⊤ ∧ (1 / 5 * 5 : ℚ) = 1 := by
  have h6 : Ideal.span {(12 : ℤ), 18} = Ideal.span {6} := by
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ (rfl | rfl)
      · exact Ideal.mem_span_singleton.2 ⟨2, by norm_num⟩
      · exact Ideal.mem_span_singleton.2 ⟨3, by norm_num⟩
    · rintro _ rfl
      exact Ideal.mem_span_pair.2 ⟨-1, 1, by norm_num⟩
  have h1 : Ideal.span {(8 : ℤ), 15} = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (Ideal.mem_span_pair.2 ⟨2, -1, by norm_num⟩)
  have h5 : Ideal.span {(5 : ℚ)} = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 ⟨1 / 5, by norm_num⟩)
  have hX : ∀ p : ℤ[X], p - C (p.coeff 0) ∈ Ideal.span {(X : ℤ[X]), 3} := fun p =>
    Ideal.mem_span_pair.2 ⟨p.divX, 0, by linear_combination p.divX_mul_X_add⟩
  have h3 : ∀ p : ℤ[X], p ∈ Ideal.span {(X : ℤ[X]), 3} ↔ 3 ∣ p.coeff 0 := by
    intro p
    constructor
    · intro h
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
      refine ⟨b.coeff 0, ?_⟩
      have := mul_coeff_zero b 3
      rw [coeff_add, coeff_mul_X_zero, this, show (3 : ℤ[X]) = C 3 from rfl, coeff_C_zero]
      ring
    · rintro ⟨k, hk⟩
      have h := hX p
      have hC : C (p.coeff 0) ∈ Ideal.span {(X : ℤ[X]), 3} := by
        refine Ideal.mem_span_pair.2 ⟨0, C k, ?_⟩
        rw [hk, C_mul, show (3 : ℤ[X]) = C 3 from rfl]
        ring
      simpa using Ideal.add_mem _ h hC
  have one : ∀ {R : Type} [CommRing R] (I : Ideal R), I = ⊤ → Nat.card (R ⧸ I) = 1 := by
    intro R _ I h
    have : Subsingleton (R ⧸ I) := Ideal.Quotient.subsingleton_iff.2 h
    exact Nat.card_unique
  refine ⟨?_, one _ h1, ?_, one _ h5, ⟨h6, by norm_num⟩, ⟨h1, by norm_num⟩,
    fun p => Ideal.Quotient.eq.2 (hX p), h3, h5, by norm_num⟩
  · rw [h6]
    have := Nat.card_congr (Int.quotientSpanNatEquivZMod 6).toEquiv
    rw [Nat.card_zmod] at this
    exact this
  · let f : ℤ[X] →+* ZMod 3 := (Int.castRingHom (ZMod 3)).comp constantCoeff
    have hf : Function.Surjective f := fun z => by
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective z
      exact ⟨C n, by simp [f, hn]⟩
    have hk : Ideal.span {(X : ℤ[X]), 3} = RingHom.ker f := by
      ext p
      rw [h3, RingHom.mem_ker]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).symm
    rw [hk, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hf).toEquiv, Nat.card_zmod]

/-- `Z` is the set of all elements that become zero in some quotient ring of `R`. -/
def IsZeroSet {R : Type*} [Ring R] (Z : Set R) : Prop :=
  ∃ (I : Ideal R) (_ : I.IsTwoSided), ∀ a, Ideal.Quotient.mk I a = 0 ↔ a ∈ Z

/-- A set that contains `1` but not everything is not such a set. -/
theorem not_isZeroSet {R : Type*} [Ring R] {Z : Set R} (h1 : (1 : R) ∈ Z) (a : R) (ha : a ∉ Z) :
    ¬ IsZeroSet Z := by
  rintro ⟨I, _, h⟩
  apply ha
  rw [← h, ← one_mul a, map_mul, (h 1).2 h1, zero_mul]

/-- Drill `ring.quotient.ring/which-lists`: the first and the third set can be the set of all elements
that become zero, the others cannot, for they contain `1` and not every polynomial. -/
theorem which_lists :
    IsZeroSet {f : ℝ[X] | f.coeff 0 = 0} ∧
    ¬ IsZeroSet {f : ℝ[X] | ∀ n, f.coeff n ≠ 0 → Even n} ∧
    IsZeroSet {f : ℝ[X] | f.eval 1 = 0 ∧ f.eval 2 = 0} ∧
    ¬ IsZeroSet {f : ℝ[X] | f.degree ≤ 1} ∧
    ¬ IsZeroSet {f : ℝ[X] | f.derivative.eval 0 = 0} ∧
    ((1 : ℝ[X]) ∈ {f : ℝ[X] | ∀ n, f.coeff n ≠ 0 → Even n} ∧
      (X : ℝ[X]) ∉ {f : ℝ[X] | ∀ n, f.coeff n ≠ 0 → Even n}) ∧
    ((1 : ℝ[X]) ∈ {f : ℝ[X] | f.degree ≤ 1} ∧ (X : ℝ[X]) ∈ {f : ℝ[X] | f.degree ≤ 1} ∧
      (X * X : ℝ[X]) ∉ {f : ℝ[X] | f.degree ≤ 1}) ∧
    ((1 : ℝ[X]) ∈ {f : ℝ[X] | f.derivative.eval 0 = 0} ∧
      (X : ℝ[X]) ∉ {f : ℝ[X] | f.derivative.eval 0 = 0}) := by
  have e1 : (1 : ℝ[X]) ∈ {f : ℝ[X] | ∀ n, f.coeff n ≠ 0 → Even n} := by
    intro n hn
    rw [coeff_one] at hn
    have : n = 0 := by
      by_contra h
      simp [h] at hn
    simp [this]
  have eX : (X : ℝ[X]) ∉ {f : ℝ[X] | ∀ n, f.coeff n ≠ 0 → Even n} := fun h => by
    have := h 1 (by simp)
    simp at this
  have d1 : (1 : ℝ[X]) ∈ {f : ℝ[X] | f.degree ≤ 1} := by
    simp only [Set.mem_ofPred_eq, degree_one]
    exact zero_le_one
  have dX : (X * X : ℝ[X]) ∉ {f : ℝ[X] | f.degree ≤ 1} := fun h => by
    simp only [Set.mem_ofPred_eq, ← pow_two, degree_X_pow] at h
    exact absurd h (by decide)
  have f1 : (1 : ℝ[X]) ∈ {f : ℝ[X] | f.derivative.eval 0 = 0} := by simp
  have fX : (X : ℝ[X]) ∉ {f : ℝ[X] | f.derivative.eval 0 = 0} := by simp
  refine ⟨⟨RingHom.ker (constantCoeff : ℝ[X] →+* ℝ), inferInstance, fun f => ?_⟩,
    not_isZeroSet e1 _ eX,
    ⟨RingHom.ker (evalRingHom (1 : ℝ)) ⊓ RingHom.ker (evalRingHom (2 : ℝ)), inferInstance,
      fun f => ?_⟩,
    not_isZeroSet d1 _ dX, not_isZeroSet f1 _ fX, ⟨e1, eX⟩, ⟨d1, degree_X_le, dX⟩, f1, fX⟩
  · rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Iff.rfl
  · rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Iff.rfl

/-- Drill `ring.quotient.ring/triangular`: the first, second and fourth set are two-sided ideals of
the ring of the matrices `(a b; 0 d)`, the third and the fifth are not. The last parts are the rule
for the diagonal of a product, and that the two sets contain the identity but not everything. -/
theorem triangular :
    IsTwoSidedIdeal {M : Upper | M.1 0 0 = 0 ∧ M.1 1 1 = 0} ∧
    IsTwoSidedIdeal {M : Upper | M.1 0 0 = 0} ∧
    ¬ IsTwoSidedIdeal {M : Upper | M.1 0 1 = 0} ∧
    IsTwoSidedIdeal {M : Upper | M.1 1 1 = 0} ∧
    ¬ IsTwoSidedIdeal {M : Upper | M.1 0 0 = M.1 1 1} ∧
    (∀ M N : Upper, (M * N).1 0 0 = M.1 0 0 * N.1 0 0 ∧ (M * N).1 1 1 = M.1 1 1 * N.1 1 1) ∧
    ((1 : Upper) ∈ {M : Upper | M.1 0 1 = 0} ∧ ∃ M, M ∉ {M : Upper | M.1 0 1 = 0}) ∧
    ((1 : Upper) ∈ {M : Upper | M.1 0 0 = M.1 1 1} ∧
      ∃ M, M ∉ {M : Upper | M.1 0 0 = M.1 1 1}) := by
  have no : ∀ {Z : Set Upper} (M : Upper), 1 ∈ Z → M ∉ Z → ¬ IsTwoSidedIdeal Z :=
    fun M h1 hM h => hM (by simpa using h.left M 1 h1)
  have b1 : (1 : Upper) ∈ {M : Upper | M.1 0 1 = 0} := by
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0
    simp
  have b2 : upper 0 1 0 ∉ {M : Upper | M.1 0 1 = 0} := one_ne_zero (α := ℝ)
  have d1 : (1 : Upper) ∈ {M : Upper | M.1 0 0 = M.1 1 1} := by
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    simp
  have d2 : upper 1 0 0 ∉ {M : Upper | M.1 0 0 = M.1 1 1} := one_ne_zero (α := ℝ)
  refine ⟨table.{0}.2.2.2.2.2.1.1,
    (isQuotientBy_of_surjective _ ((RingHom.fst ℝ ℝ).comp diagonal)
      (fun a => ⟨upper a 0 0, rfl⟩) fun _ => Iff.rfl).1, no _ b1 b2,
    (isQuotientBy_of_surjective _ ((RingHom.snd ℝ ℝ).comp diagonal)
      (fun a => ⟨upper 0 0 a, rfl⟩) fun _ => Iff.rfl).1, no _ d1 d2,
    fun M N => Prod.ext_iff.1 (map_mul diagonal M N), ⟨b1, _, b2⟩, d1, _, d2⟩

/-- The rational polynomials modulo the multiples of `X ^ 2 - X - 1`. -/
abbrev Golden : Type := ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}

/-- The class of the constant `a`. -/
noncomputable def con : ℚ →+* Golden := (Ideal.Quotient.mk _).comp C

/-- Drill `ring.quotient.ring/golden`: with `x` the class of `X`, `x ^ 5 = a + b x` holds for `a = 3`,
`b = 5` and no other rational numbers, and `x (x - 1)` is the rational number `1` and no other. The
other parts are the steps of the explanation. -/
theorem golden (x : Golden) (hx : x = Ideal.Quotient.mk _ X) :
    (∀ a b : ℚ, x ^ 5 = con a + con b * x ↔ a = 3 ∧ b = 5) ∧
    (∀ c : ℚ, x * (x - 1) = con c ↔ c = 1) ∧
    x ^ 2 = x + 1 ∧ x ^ 3 = 2 * x + 1 ∧ x ^ 4 = 3 * x + 2 ∧ x ^ 5 = 5 * x + 3 ∧ IsUnit x := by
  have h2 : x ^ 2 = x + 1 := by
    have : Ideal.Quotient.mk (Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) (X ^ 2 - X - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [map_sub, map_sub, map_pow, map_one, ← hx] at this
    linear_combination this
  have h5 : x ^ 5 = 5 * x + 3 := by linear_combination (x ^ 3 + x ^ 2 + 2 * x + 3) * h2
  have hx1 : x * (x - 1) = 1 := by linear_combination h2
  have indep : ∀ a b : ℚ, con a + con b * x = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    rw [hx] at h
    change Ideal.Quotient.mk _ (C a) + Ideal.Quotient.mk _ (C b) * Ideal.Quotient.mk _ X = 0 at h
    rw [← map_mul, ← map_add, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have hd : (X ^ 2 - X - 1 : ℚ[X]).degree = 2 := by compute_degree!
    have h0 := eq_zero_of_dvd_of_degree_lt h (by
      rw [hd, add_comm]
      exact lt_of_le_of_lt degree_linear_le (by decide))
    have c0 := congrArg (fun p : ℚ[X] => p.coeff 0) h0
    have c1 := congrArg (fun p : ℚ[X] => p.coeff 1) h0
    simp at c0 c1
    exact ⟨c0, c1⟩
  refine ⟨fun a b => ⟨fun h => ?_, ?_⟩, fun c => ⟨fun h => ?_, ?_⟩, h2, ?_, ?_, h5,
    IsUnit.of_mul_eq_one _ hx1⟩
  · have := indep (a - 3) (b - 5) (by
      rw [map_sub, map_sub, map_ofNat, map_ofNat]
      linear_combination h5 - h)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rintro ⟨rfl, rfl⟩
    rw [map_ofNat, map_ofNat, h5]
    ring
  · have := indep (c - 1) 0 (by
      rw [map_sub, map_one, map_zero]
      linear_combination hx1 - h)
    linarith [this.1]
  · rintro rfl
    rw [hx1, map_one]
  · linear_combination (x + 1) * h2
  · linear_combination (x ^ 2 + x + 2) * h2

/-- Drill `ring.quotient.ring/one-plus-epsilon`: in every ring, if `ε ^ 2 = 0` then `1 + ε` has the
two-sided inverse `1 - ε`. -/
theorem one_plus_epsilon {R : Type*} [Ring R] (ε : R) (h : ε ^ 2 = 0) :
    IsUnit (1 + ε) ∧ (1 + ε) * (1 - ε) = 1 ∧ (1 - ε) * (1 + ε) = 1 := by
  have a : (1 + ε) * (1 - ε) = 1 := by
    rw [show (1 + ε) * (1 - ε) = 1 - ε ^ 2 by noncomm_ring, h, sub_zero]
  have b : (1 - ε) * (1 + ε) = 1 := by
    rw [show (1 - ε) * (1 + ε) = 1 - ε ^ 2 by noncomm_ring, h, sub_zero]
  exact ⟨⟨⟨_, _, a, b⟩, rfl⟩, a, b⟩

/-- Drill `ring.quotient.ring/which-modulus`: the equation has no solution modulo 3, and it has the
named solutions modulo 2, 4 and 5. So it has none in whole numbers. -/
theorem which_modulus :
    (¬ ∃ x y : ZMod 3, x ^ 2 - 3 * y ^ 2 = 2) ∧
    ((1 : ZMod 2) ^ 2 - 3 * 1 ^ 2 = 2) ∧ ((1 : ZMod 4) ^ 2 - 3 * 1 ^ 2 = 2) ∧
    ((0 : ZMod 5) ^ 2 - 3 * 1 ^ 2 = 2) ∧
    (∀ s : ZMod 3, (∃ x, s = x ^ 2) ↔ s = 0 ∨ s = 1) ∧
    ¬ ∃ x y : ℤ, x ^ 2 - 3 * y ^ 2 = 2 := by
  have h : ¬ ∃ x y : ZMod 3, x ^ 2 - 3 * y ^ 2 = 2 := by decide
  refine ⟨h, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨x, y, e⟩
  have := congrArg (Int.cast : ℤ → ZMod 3) e
  push_cast at this
  exact h ⟨_, _, this⟩

/-- The set `a + I`. -/
def coset {R : Type*} [Ring R] (I : Set R) (a : R) : Set R := {x | ∃ i ∈ I, x = a + i}

theorem coset_eq {R : Type*} [Ring R] (I : AddSubgroup R) (a b : R) (h : b - a ∈ I) :
    coset (I : Set R) b = coset I a := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨b - a + i, I.add_mem h hi, by abel⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨-(b - a) + i, I.add_mem (I.neg_mem h) hi, by abel⟩

theorem exists_of_coset_eq {R : Type*} [Ring R] (I : AddSubgroup R) (a b : R)
    (h : coset (I : Set R) a = coset I b) : ∃ i ∈ I, b = a + i := by
  have : b ∈ coset (I : Set R) b := ⟨0, I.zero_mem, by simp⟩
  rwa [← h] at this

/-- Drill `ring.quotient.ring/only-a-subgroup`: `I` contains `0` and is closed under sums and
negatives. The first two lines follow for every such `I`. The third does not: for `ℤ` in `ℚ`, `a = 1/2`
and `j = 1` the product `a * j` is not in `ℤ`, nor is the sum of the three. The fourth would follow from
the third. The claim itself is false, for `ℤ` in `ℚ`. The three products always lie in `I` exactly when
`I` is a two-sided ideal. -/
theorem only_a_subgroup :
    (∀ (R : Type*) [Ring R] (I : AddSubgroup R),
      (∀ a a' b b' : R, coset I a = coset I a' → coset I b = coset I b' →
        ∃ i ∈ I, ∃ j ∈ I, a' = a + i ∧ b' = b + j) ∧
      (∀ a b i j : R, (a + i) * (b + j) = a * b + a * j + i * b + i * j) ∧
      (∀ a b i j : R, a * j + i * b + i * j ∈ I →
        coset I ((a + i) * (b + j)) = coset I (a * b)) ∧
      ((∀ a b, ∀ i ∈ I, ∀ j ∈ I, a * j ∈ I ∧ i * b ∈ I ∧ i * j ∈ I) ↔
        IsTwoSidedIdeal (I : Set R))) ∧
    (let Z : AddSubgroup ℚ := (Int.castAddHom ℚ).range;
      (∀ q, q ∈ Z ↔ ∃ n : ℤ, (n : ℚ) = q) ∧ (1 : ℚ) ∈ Z ∧ (0 : ℚ) ∈ Z ∧ (1 / 2 : ℚ) * 1 ∉ Z ∧
      (1 / 2 : ℚ) * 1 + 0 * 0 + 0 * 1 ∉ Z ∧
      coset Z (1 / 2 : ℚ) = coset Z (1 / 2) ∧ coset Z (0 : ℚ) = coset Z 1 ∧
      coset Z (1 / 2 * 0 : ℚ) ≠ coset Z (1 / 2 * 1)) := by
  constructor
  · intro R _ I
    refine ⟨fun a a' b b' h k => ?_, fun a b i j => by noncomm_ring, fun a b i j h => ?_, ?_⟩
    · obtain ⟨i, hi, e⟩ := exists_of_coset_eq I _ _ h
      obtain ⟨j, hj, e'⟩ := exists_of_coset_eq I _ _ k
      exact ⟨i, hi, j, hj, e, e'⟩
    · refine coset_eq I _ _ ?_
      rwa [show (a + i) * (b + j) - a * b = a * j + i * b + i * j by noncomm_ring]
    · constructor
      · intro h
        exact ⟨I.zero_mem, fun _ ha _ hb => I.add_mem ha hb, fun _ ha => I.neg_mem ha,
          fun r a ha => (h r 0 0 I.zero_mem a ha).1, fun r a ha => (h 0 r a ha 0 I.zero_mem).2.1⟩
      · intro h a b i hi j hj
        exact ⟨h.left a j hj, h.right b i hi, h.left i j hj⟩
  · intro Z
    have half : (1 / 2 : ℚ) * 1 ∉ Z := by
      rintro ⟨n, hn⟩
      have hn' : (n : ℚ) = 1 / 2 * 1 := hn
      have h : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
      have := Int.cast_injective h
      omega
    have one : (1 : ℚ) ∈ Z := ⟨1, by simp⟩
    refine ⟨fun _ => Iff.rfl, one, Z.zero_mem, half, by simpa using half, rfl,
      (coset_eq Z _ _ (by simpa using one)).symm, fun h => half ?_⟩
    obtain ⟨i, hi, e⟩ := exists_of_coset_eq Z _ _ h
    rw [e]
    simpa using hi

/-- There are as many congruences on a ring as two-sided ideals. -/
theorem card_congruences (R : Type*) [Ring R] :
    Nat.card {r : R → R → Prop // IsCongruence r} = Nat.card {I : Set R // IsTwoSidedIdeal I} :=
  Nat.card_congr (congruenceEquivIdeal R)

/-- A simple ring has only the two-sided ideals zero and everything. -/
theorem ideal_of_simple {R : Type*} [Ring R] [IsSimpleRing R] (I : Set R) :
    IsTwoSidedIdeal I ↔ I = {0} ∨ I = Set.univ := by
  constructor
  · intro h
    let J : TwoSidedIdeal R := TwoSidedIdeal.mk' I h.zero (fun {_ _} ha hb => h.add _ ha _ hb)
      (fun {_} ha => h.neg _ ha) (fun {_ _} hb => h.left _ _ hb) (fun {_ _} ha => h.right _ _ ha)
    have hJ : ∀ a, a ∈ J ↔ a ∈ I := fun a => TwoSidedIdeal.mem_mk' ..
    by_cases h0 : ∃ a ∈ I, a ≠ 0
    · obtain ⟨a, ha, hne⟩ := h0
      have h1 : (1 : R) ∈ I :=
        (hJ 1).1 (IsSimpleRing.one_mem_of_ne_zero_mem J hne ((hJ a).2 ha))
      exact Or.inr (Set.eq_univ_of_forall fun r => by simpa using h.left r 1 h1)
    · push Not at h0
      exact Or.inl (Set.eq_singleton_iff_unique_mem.2 ⟨h.zero, h0⟩)
  · rintro (rfl | rfl)
    · constructor <;> simp
    · constructor <;> simp

/-- So it has exactly two congruences. -/
theorem card_of_simple (R : Type*) [Ring R] [IsSimpleRing R] :
    Nat.card {r : R → R → Prop // IsCongruence r} = 2 := by
  rw [card_congruences]
  have hs : {I : Set R | IsTwoSidedIdeal I} = {{0}, Set.univ} := by
    ext I
    exact ideal_of_simple I
  change Nat.card ({I : Set R | IsTwoSidedIdeal I} : Set (Set R)) = 2
  rw [hs, Nat.card_coe_set_eq, Set.ncard_pair]
  intro h
  have : (1 : R) ∈ ({0} : Set R) := h ▸ Set.mem_univ 1
  exact one_ne_zero this

/-- The multiples of `d` in `ℤ/12`. -/
def multiples (d : ℕ) : Set (ZMod 12) := {x | ∃ c, x = d * c}

theorem ideals_twelve (I : Set (ZMod 12)) :
    IsTwoSidedIdeal I ↔ ∃ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), multiples d = I := by
  constructor
  · intro h
    have : IsPrincipalIdealRing (ZMod 12) :=
      IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod 12)) (ZMod.ringHom_surjective _)
    let J : Ideal (ZMod 12) :=
      { carrier := I, zero_mem' := h.zero, add_mem' := fun ha hb => h.add _ ha _ hb
        smul_mem' := fun r _ ha => h.left r _ ha }
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal J).principal
    have hI : ∀ x, x ∈ I ↔ ∃ c, x = a * c := fun x => by
      change x ∈ J ↔ _
      rw [ha]
      exact Ideal.mem_span_singleton
    have key : ∀ a : ZMod 12, ∃ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
        ∀ x : ZMod 12, (∃ c : ZMod 12, x = d * c) ↔ ∃ c, x = a * c := by decide
    obtain ⟨d, hd, hx⟩ := key a
    exact ⟨d, hd, Set.ext fun x => (hx x).trans (hI x).symm⟩
  · rintro ⟨d, -, rfl⟩
    refine ⟨⟨0, by simp⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a + b, by ring⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨-a, by ring⟩
    · rintro r _ ⟨a, rfl⟩
      exact ⟨r * a, by ring⟩
    · rintro r _ ⟨a, rfl⟩
      exact ⟨a * r, by ring⟩

/-- Drill `ring.quotient.ring/how-many-congruences`: there are 6, 2 and 2 congruences. On every ring
there are as many as two-sided ideals; in `ℤ/12` these are the multiples of the divisors of 12, and in
the other two rings they are zero and everything. -/
theorem how_many_congruences :
    Nat.card {r : ZMod 12 → ZMod 12 → Prop // IsCongruence r} = 6 ∧
    Nat.card {r : ℚ → ℚ → Prop // IsCongruence r} = 2 ∧
    Nat.card {r : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → Prop //
      IsCongruence r} = 2 ∧
    (∀ (R : Type*) [Ring R], Nat.card {r : R → R → Prop // IsCongruence r}
      = Nat.card {I : Set R // IsTwoSidedIdeal I}) ∧
    (∀ I : Set (ZMod 12), IsTwoSidedIdeal I ↔ ∃ d ∈ Nat.divisors 12, multiples d = I) ∧
    Nat.divisors 12 = {1, 2, 3, 4, 6, 12} ∧
    (∀ I : Set ℚ, IsTwoSidedIdeal I ↔ I = {0} ∨ I = Set.univ) ∧
    ∀ I : Set (Matrix (Fin 2) (Fin 2) ℝ), IsTwoSidedIdeal I ↔ I = {0} ∨ I = Set.univ := by
  have hd : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
  refine ⟨?_, card_of_simple _, card_of_simple _, fun R _ => card_congruences R,
    fun I => by rw [hd]; exact ideals_twelve I, hd, ideal_of_simple, ideal_of_simple⟩
  rw [card_congruences]
  have hs : {I : Set (ZMod 12) | IsTwoSidedIdeal I}
      = multiples '' (({1, 2, 3, 4, 6, 12} : Finset ℕ) : Set ℕ) := by
    ext I
    exact ideals_twelve I
  change Nat.card ({I : Set (ZMod 12) | IsTwoSidedIdeal I} : Set _) = 6
  rw [hs, Nat.card_coe_set_eq, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  · rfl
  · have key : ∀ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ∀ e ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
        (∀ x : ZMod 12, (∃ c : ZMod 12, x = d * c) ↔ ∃ c : ZMod 12, x = e * c) → d = e := by decide
    intro d hd e he h
    exact key d hd e he fun x => Set.ext_iff.1 h x

/-- Drill `ring.quotient.ring/set-of-products`: not every multiple of 6 is a product of a number from
the class of 2 and a number from the class of 3 modulo 6, for `0` is not. All these products are
multiples of 6. -/
theorem set_of_products :
    (¬ ∀ n : ℤ, 6 ∣ n → ∃ a b : ℤ, a ≡ 2 [ZMOD 6] ∧ b ≡ 3 [ZMOD 6] ∧ n = a * b) ∧
    (∀ a b : ℤ, a ≡ 2 [ZMOD 6] → b ≡ 3 [ZMOD 6] → 6 ∣ a * b) ∧
    (¬ ∃ a b : ℤ, a ≡ 2 [ZMOD 6] ∧ b ≡ 3 [ZMOD 6] ∧ 0 = a * b) ∧
    ¬ (0 : ℤ) ≡ 2 [ZMOD 6] ∧ ¬ (0 : ℤ) ≡ 3 [ZMOD 6] := by
  have h2 : ¬ (0 : ℤ) ≡ 2 [ZMOD 6] := by decide
  have h3 : ¬ (0 : ℤ) ≡ 3 [ZMOD 6] := by decide
  have h0 : ¬ ∃ a b : ℤ, a ≡ 2 [ZMOD 6] ∧ b ≡ 3 [ZMOD 6] ∧ 0 = a * b := by
    rintro ⟨a, b, ha, hb, h⟩
    rcases mul_eq_zero.1 h.symm with rfl | rfl
    exacts [h2 ha, h3 hb]
  exact ⟨fun h => h0 (h 0 (dvd_zero 6)),
    fun a b ha hb => Int.modEq_zero_iff_dvd.1 (ha.mul hb), h0, h2, h3⟩

end Arche.Drills.Items.QuotientRings
