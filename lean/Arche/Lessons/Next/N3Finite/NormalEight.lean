import Arche.Lessons.Next.N3Finite.NormalBasis
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! Which elements of the fields with `8` and `16` elements give a basis of their squares. The
proper divisors of `Xⁿ - 1` over the field with two elements decide it. -/

namespace Arche.Lessons.Next.N3Finite.NormalEight
open Module Polynomial
open Arche.Lessons.First.L2Annihilate.Equation (IsMinimal)
open Arche.Lessons.First.L2Annihilate.Vector (VectorMinimal exists_unique_of basis_iff kills_iff)
open Arche.Lessons.Next.N3Finite.NormalBasis

/-- Step 1, for one vector: its minimal polynomial `μ` divides `Xⁿ - 1`, and the vectors form a
basis exactly if `μ` has degree `n`, so exactly if no divisor of smaller degree annihilates `b`. -/
lemma no_divisor {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {n : ℕ} (hn : 0 < n) (dim : finrank F V = n) {φ : End F V} (hφ : φ ^ n = 1) (b : V) :
    (∃ B : Basis (Fin n) F V, ∀ i, B i = (φ ^ (i : ℕ)) b) ↔
      ¬ ∃ h : F[X], h ∣ X ^ n - 1 ∧ h.natDegree < n ∧ aeval φ h b = 0 := by
  have ne : (X ^ n - 1 : F[X]) ≠ 0 := (monic_X_pow_sub_C (1 : F) hn.ne').ne_zero
  have kills : aeval φ (X ^ n - 1 : F[X]) b = 0 := by simp [hφ]
  obtain ⟨m, hm, -⟩ := exists_unique_of ne kills
  have hdvd : m ∣ X ^ n - 1 := (kills_iff hm _).mp kills
  have le : m.natDegree ≤ n := natDegree_equation (F := F) n ▸ natDegree_le_of_dvd hdvd ne
  rw [basis_iff dim hm]
  constructor
  · rintro deg ⟨h, hd, small, hh⟩
    have h0 : h ≠ 0 := fun e => ne (zero_dvd_iff.mp (e ▸ hd))
    have := natDegree_le_of_dvd ((kills_iff hm h).mp hh) h0
    omega
  · intro none
    by_contra hne
    exact none ⟨m, hdvd, by omega, hm.2.1⟩

/-- Step 1. The powers of `b` form a basis exactly if no proper divisor of `Xⁿ - 1` annihilates
`b`. -/
lemma criterion {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K] {q n : ℕ}
    (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) {φ : End F K} (hφ : ∀ x, φ x = x ^ q)
    (b : K) : (∃ B : Basis (Fin n) F K, ∀ i, B i = b ^ q ^ (i : ℕ)) ↔
      ¬ ∃ h : F[X], h ∣ X ^ n - 1 ∧ h.natDegree < n ∧ aeval φ h b = 0 := by
  have dim := dimension hF hK
  have one := power_n hK hφ
  have hn := pos_dimension hK
  rw [same_vectors hφ b]
  exact no_divisor hn dim one b

/-- A divisor of `Xⁿ - 1` of smaller degree is not a multiple of it. -/
lemma proper {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) {h : F[X]} (hd : h ∣ X ^ n - 1)
    (small : h.natDegree < n) : ¬ X ^ n - 1 ∣ h := by
  intro h'
  have ne : (X ^ n - 1 : F[X]) ≠ 0 := (monic_X_pow_sub_C (1 : F) hn.ne').ne_zero
  have := natDegree_le_of_dvd h' (fun e => ne (zero_dvd_iff.mp (e ▸ hd)))
  rw [natDegree_equation] at this
  omega

/-- The largest proper divisors of a product of two irreducible polynomials. -/
lemma two_factors {F : Type*} [Field F] {p r h : F[X]} (hp : Irreducible p) (hr : Irreducible r)
    (hd : h ∣ p * r) (hn : ¬ p * r ∣ h) : h ∣ p ∨ h ∣ r := by
  by_cases ph : p ∣ h
  · obtain ⟨c, rfl⟩ := ph
    obtain ⟨d, hcd⟩ := (mul_dvd_mul_iff_left hp.ne_zero).mp hd
    rcases hr.isUnit_or_isUnit hcd with hc | hdu
    · exact .inl (hc.mul_right_dvd.mpr dvd_rfl)
    · exact absurd (mul_dvd_mul_left p (hcd ▸ hdu.mul_right_dvd.mpr dvd_rfl)) hn
  · exact .inr ((hp.coprime_iff_not_dvd.mpr ph).symm.dvd_of_dvd_mul_left hd)

lemma kills_multiple {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {φ : End F V}
    {h : F[X]} {b : V} (hh : aeval φ h b = 0) (c : F[X]) : aeval φ (h * c) b = 0 := by
  rw [mul_comm, map_mul, mul_apply_eq_comp, hh, map_zero]

lemma two_poly : (2 : (ZMod 2)[X]) = 0 := by
  have : ((2 : ℕ) : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  exact_mod_cast this

lemma factor_three : (X ^ 3 - 1 : (ZMod 2)[X]) = (X + 1) * (X ^ 2 + X + 1) := by
  linear_combination -(1 + X + X ^ 2) * two_poly

lemma factor_four : (X ^ 4 - 1 : (ZMod 2)[X]) = (X + 1) ^ 4 := by
  linear_combination -(1 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3) * two_poly

lemma irreducible_line : Irreducible (X + 1 : (ZMod 2)[X]) :=
  irreducible_of_degree_eq_one (by compute_degree!)

/-- `X² + X + 1` has no root, so it is irreducible. -/
lemma irreducible_square : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have deg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide) fun x => ?_
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
  revert x; decide

section Field
variable {K : Type*} [Field K]

lemma zero_or_one {t : K} (h : t ^ 2 = t) : t = 0 ∨ t = 1 := by
  have : t * (t - 1) = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).imp id sub_eq_zero.mp

variable [Algebra (ZMod 2) K]

variable (K) in
include K in
lemma two_zero : (2 : K) = 0 := by
  have := map_ofNat (algebraMap (ZMod 2) K) 2
  rw [← this, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

/-- An additive map with values `0` and `1` that is not zero takes the value `1` on half of the
elements. -/
lemma half [Finite K] (t : K → K) (add : ∀ x y, t (x + y) = t x + t y)
    (val : ∀ x, t x = 0 ∨ t x = 1) {c : K} (hc : t c = 1) :
    2 * {x | t x = 1}.ncard = Nat.card K := by
  have move : (fun x => x + c) '' {x | t x = 1} = {x | t x = 1}ᶜ := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ h
      rw [add, hx, hc] at h
      exact one_ne_zero (by linear_combination h : (1 : K) = 0)
    · intro hy
      have y0 := (val y).resolve_right hy
      refine ⟨y + c, by rw [add, y0, hc, zero_add], ?_⟩
      linear_combination c * two_zero K
  have same : ({x | t x = 1}ᶜ).ncard = {x | t x = 1}.ncard := by
    rw [← move, Set.ncard_image_of_injective _ (add_left_injective c)]
  have := Set.ncard_add_ncard_compl {x : K | t x = 1}
  omega

lemma square_map [Finite K] : ∃ φ : End (ZMod 2) K, ∀ x, φ x = x ^ 2 :=
  power_map (Nat.card_zmod 2)

/-- Step 2, the criterion for eight elements. -/
lemma eight [Finite K] (hK : Nat.card K = 8) (b : K) :
    ((b + b ^ 2 + b ^ 4) = 0 ∨ (b + b ^ 2 + b ^ 4) = 1) ∧
    ((∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = b ^ 2 ^ (i : ℕ)) ↔
      b + b ^ 2 + b ^ 4 = 1 ∧ b ≠ 1) := by
  have := Fintype.ofFinite K
  obtain ⟨φ, hφ⟩ := square_map (K := K)
  have b8 : b ^ 8 = b := by rw [← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have h2 := two_zero K
  have line : aeval φ (X + 1 : (ZMod 2)[X]) b = b ^ 2 + b := by simp [hφ]
  have square : aeval φ (X ^ 2 + X + 1 : (ZMod 2)[X]) b = b + b ^ 2 + b ^ 4 := by
    simp [power_iterate hφ, hφ]; ring
  have val : (b + b ^ 2 + b ^ 4) = 0 ∨ (b + b ^ 2 + b ^ 4) = 1 :=
    zero_or_one (by linear_combination b8 + (b ^ 3 + b ^ 5 + b ^ 6) * h2)
  refine ⟨val, ?_⟩
  rw [criterion (Nat.card_zmod 2) (n := 3) (by rw [hK]; norm_num) hφ]
  constructor
  · intro none
    refine ⟨val.resolve_left fun t0 => none ⟨X ^ 2 + X + 1, ?_, ?_, by rw [square, t0]⟩,
      fun b1 => none ⟨X + 1, ?_, ?_, by rw [line, b1]; linear_combination h2⟩⟩
    · rw [factor_three]; exact dvd_mul_left _ _
    · exact lt_of_le_of_lt (b := 2) (by compute_degree) (by norm_num)
    · rw [factor_three]; exact dvd_mul_right _ _
    · exact lt_of_le_of_lt (b := 1) (by compute_degree) (by norm_num)
  · rintro ⟨t1, b1⟩ ⟨h, hd, small, hh⟩
    have hn := proper (by norm_num) hd small
    rw [factor_three] at hd hn
    rcases two_factors irreducible_line irreducible_square hd hn with ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [hc, kills_multiple hh] at line
      rcases zero_or_one (t := b) (by linear_combination -line - b * h2) with b0 | b0
      · simp [b0] at t1
      · exact b1 b0
    · rw [hc, kills_multiple hh, t1] at square
      exact zero_ne_one square

/-- Step 3, the criterion for sixteen elements. -/
lemma sixteen [Finite K] (hK : Nat.card K = 16) (b : K) :
    ((b + b ^ 2 + b ^ 4 + b ^ 8) = 0 ∨ (b + b ^ 2 + b ^ 4 + b ^ 8) = 1) ∧
    ((∃ B : Basis (Fin 4) (ZMod 2) K, ∀ i, B i = b ^ 2 ^ (i : ℕ)) ↔
      b + b ^ 2 + b ^ 4 + b ^ 8 = 1) := by
  have := Fintype.ofFinite K
  obtain ⟨φ, hφ⟩ := square_map (K := K)
  have b16 : b ^ 16 = b := by rw [← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have h2 := two_zero K
  have expand : ((X + 1) ^ 3 : (ZMod 2)[X]) = X ^ 3 + X ^ 2 + X + 1 := by
    linear_combination (X + X ^ 2) * two_poly
  have cube : aeval φ ((X + 1) ^ 3 : (ZMod 2)[X]) b = b + b ^ 2 + b ^ 4 + b ^ 8 := by
    rw [expand]; simp [power_iterate hφ, hφ]; ring
  have val : (b + b ^ 2 + b ^ 4 + b ^ 8) = 0 ∨ (b + b ^ 2 + b ^ 4 + b ^ 8) = 1 :=
    zero_or_one (by
      linear_combination b16 + (b ^ 3 + b ^ 5 + b ^ 6 + b ^ 9 + b ^ 10 + b ^ 12) * h2)
  refine ⟨val, ?_⟩
  rw [criterion (Nat.card_zmod 2) (n := 4) (by rw [hK]; norm_num) hφ]
  constructor
  · refine fun none => val.resolve_left fun t0 => none ⟨(X + 1) ^ 3, ?_, ?_, by rw [cube, t0]⟩
    · rw [factor_four]; exact pow_dvd_pow _ (by norm_num)
    · exact lt_of_le_of_lt (b := 3) (by compute_degree) (by norm_num)
  · rintro t1 ⟨h, hd, small, hh⟩
    have hn := proper (by norm_num) hd small
    rw [factor_four] at hd hn
    -- a proper divisor of `(X+1)⁴` divides `(X+1)³`
    obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow irreducible_line.prime 4).mp hd
    have i3 : i ≤ 3 := by
      by_contra hne
      obtain rfl : i = 4 := by omega
      exact hn assoc.symm.dvd
    obtain ⟨c, hc⟩ := assoc.dvd.trans (pow_dvd_pow (X + 1 : (ZMod 2)[X]) i3)
    rw [hc, kills_multiple hh, t1] at cube
    exact zero_ne_one cube

end Field

/-- x.fld.power.normal-eight.solution. (a) In a field with `8` elements, `b, b², b⁴` is a basis
over the field with two elements exactly if `b + b² + b⁴ = 1` and `b ≠ 1`, and there are `3` such
`b`. (b) In a field with `16` elements, `b, b², b⁴, b⁸` is a basis exactly if
`b + b² + b⁴ + b⁸ = 1`, and there are `8` such `b`. -/
theorem normal_eight (K : Type*) [Field K] [Algebra (ZMod 2) K] :
    (Nat.card K = 8 →
      (∀ b : K, (∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = b ^ 2 ^ (i : ℕ)) ↔
        b + b ^ 2 + b ^ 4 = 1 ∧ b ≠ 1) ∧
      {b : K | ∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = b ^ 2 ^ (i : ℕ)}.ncard = 3) ∧
    (Nat.card K = 16 →
      (∀ b : K, (∃ B : Basis (Fin 4) (ZMod 2) K, ∀ i, B i = b ^ 2 ^ (i : ℕ)) ↔
        b + b ^ 2 + b ^ 4 + b ^ 8 = 1) ∧
      {b : K | ∃ B : Basis (Fin 4) (ZMod 2) K, ∀ i, B i = b ^ 2 ^ (i : ℕ)}.ncard = 8) := by
  have h2 := two_zero K
  constructor
  · intro hK
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨fun b => (eight hK b).2, ?_⟩
    have one : (1 : K) + 1 ^ 2 + 1 ^ 4 = 1 := by linear_combination h2
    have add (x y : K) : (x + y) + (x + y) ^ 2 + (x + y) ^ 4 =
        (x + x ^ 2 + x ^ 4) + (y + y ^ 2 + y ^ 4) := by
      linear_combination (x * y + 2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3) * h2
    have four := half (fun b : K => b + b ^ 2 + b ^ 4)
      add
      (fun b => (eight hK b).1) one
    have set : {b : K | ∃ B : Basis (Fin 3) (ZMod 2) K, ∀ i, B i = b ^ 2 ^ (i : ℕ)} =
        {b | b + b ^ 2 + b ^ 4 = 1} \ {1} := by
      ext b; exact (eight hK b).2
    have mem : (1 : K) ∈ {b : K | b + b ^ 2 + b ^ 4 = 1} := one
    rw [set, Set.ncard_sdiff_singleton_of_mem mem]
    omega
  · intro hK
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite K
    refine ⟨fun b => (sixteen hK b).2, ?_⟩
    -- the sum is not always `0`, since `X⁸ + X⁴ + X² + X` has at most `8` roots
    obtain ⟨c, hc⟩ : ∃ c : K, c + c ^ 2 + c ^ 4 + c ^ 8 = 1 := by
      by_contra none
      push Not at none
      let g : K[X] := X ^ 8 + X ^ 4 + X ^ 2 + X
      have deg : g.natDegree = 8 := by unfold g; compute_degree!
      have g0 : g = 0 := by
        refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' g Finset.univ (fun x _ => ?_) ?_
        · have := (sixteen hK x).1.resolve_right (none x)
          simp only [g, eval_add, eval_pow, eval_X]
          linear_combination this
        · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hK, deg]; norm_num
      rw [g0, natDegree_zero] at deg
      omega
    have add2 (x y : K) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by linear_combination x * y * h2
    have count := half (fun b : K => b + b ^ 2 + b ^ 4 + b ^ 8)
      (fun x y => by
        have e4 (z : K) : z ^ 4 = (z ^ 2) ^ 2 := by ring
        have e8 (z : K) : z ^ 8 = ((z ^ 2) ^ 2) ^ 2 := by ring
        simp only [e4, e8, add2]; ring)
      (fun b => (sixteen hK b).1) hc
    have set : {b : K | ∃ B : Basis (Fin 4) (ZMod 2) K, ∀ i, B i = b ^ 2 ^ (i : ℕ)} =
        {b | b + b ^ 2 + b ^ 4 + b ^ 8 = 1} := by
      ext b; exact (sixteen hK b).2
    rw [set]
    omega

end Arche.Lessons.Next.N3Finite.NormalEight
