import Arche.Lessons.Next.N3Adjoin.Reciprocity
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Three pieces there, three pieces here

The polynomials `X ^ 6 + 108` and `X ^ 3 - 2` over `ℚ`, and each of them over the field of the other.
The lemmas hold in every extension `L` of `ℚ` that contains a cube root `c` of `2` and a square root
`s` of `-3`; the example takes `L = ℂ`.
-/

namespace Arche.Lessons.Next.N3Adjoin.SixAndThree

open Polynomial IntermediateField Reciprocity

-- `ℚ(a)` is a `ℚ`-algebra as an intermediate field; this is the structure that is used here.
attribute [local instance 10] DivisionRing.toRatAlgebra

/-- An equation `x ^ n = m` in an intermediate field may be read in the large field. -/
lemma pow_eq_iff {K L : Type*} [Field K] [Field L] [Algebra K L] {F : IntermediateField K L}
    (x : F) (n m : ℕ) [m.AtLeastTwo] :
    (x ^ n = OfNat.ofNat m ↔ (x : L) ^ n = OfNat.ofNat m) ∧
      (x ^ n = -OfNat.ofNat m ↔ (x : L) ^ n = -OfNat.ofNat m) := by
  constructor
  · rw [← (algebraMap F L).injective.eq_iff, map_pow, map_ofNat]; rfl
  · rw [← (algebraMap F L).injective.eq_iff, map_pow, map_neg, map_ofNat]; rfl

/-- `X ^ 6 + 108`. -/
noncomputable def sextic : ℚ[X] := X ^ 6 + 108

/-- `X ^ 3 - 2`. -/
noncomputable def cubic : ℚ[X] := X ^ 3 - 2

lemma sextic_monic : sextic.Monic := by unfold sextic; monicity!
lemma sextic_natDegree : sextic.natDegree = 6 := by unfold sextic; compute_degree!
lemma cubic_monic : cubic.Monic := by unfold cubic; monicity!
lemma cubic_natDegree : cubic.natDegree = 3 := by unfold cubic; compute_degree!

lemma sextic_map {E : Type*} [Field E] [Algebra ℚ E] :
    sextic.map (algebraMap ℚ E) = X ^ 6 + 108 := by simp [sextic]
lemma cubic_map {E : Type*} [Field E] [Algebra ℚ E] :
    cubic.map (algebraMap ℚ E) = X ^ 3 - 2 := by simp [cubic]

lemma aeval_sextic {E : Type*} [Field E] [Algebra ℚ E] (x : E) :
    aeval x sextic = x ^ 6 + 108 := by simp [sextic, map_ofNat]
lemma aeval_cubic {E : Type*} [Field E] [Algebra ℚ E] (x : E) :
    aeval x cubic = x ^ 3 - 2 := by simp [cubic, map_ofNat]

/-! ### Factorisations with two or three factors, all exponents `1` -/

section Lists

variable {E : Type*} [Field E] {F u v w : E[X]}

lemma factorisation_two (hu : u.Monic) (hui : Irreducible u) (hv : v.Monic) (hvi : Irreducible v)
    (huv : u ≠ v) (h : F = u * v) : IsFactorisation F ![u, v] ![1, 1] where
  monic := by simp [Fin.forall_fin_two, hu, hv]
  irreducible := by simp [Fin.forall_fin_two, hui, hvi]
  injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [huv.symm]
  pos := by simp [Fin.forall_fin_two]
  prod_eq := by simp [Fin.prod_univ_two, h]

lemma factorisation_three (hu : u.Monic) (hui : Irreducible u) (hv : v.Monic) (hvi : Irreducible v)
    (hw : w.Monic) (hwi : Irreducible w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h : F = u * v * w) : IsFactorisation F ![u, v, w] ![1, 1, 1] where
  monic := by simp [Fin.forall_fin_succ, hu, hv, hw]
  irreducible := by simp [Fin.forall_fin_succ, hui, hvi, hwi]
  injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [huv.symm, huw.symm, hvw.symm]
  pos := by simp [Fin.forall_fin_succ]
  prod_eq := by simp [Fin.prod_univ_three, h]

end Lists

/-! ### The numbers `c`, `s` and `a = c s` -/

section Numbers

variable {L : Type*} [Field L] [Algebra ℚ L] {c s a : L}

omit [Algebra ℚ L] in
lemma powers (hc : c ^ 3 = 2) (hs : s ^ 2 = -3) (ha : a = c * s) :
    (a ^ 3 = 2 * s ^ 3 ∧ 2 * s ^ 3 = -6 * s) ∧ (a ^ 4 = c ^ 4 * s ^ 4 ∧ c ^ 4 * s ^ 4 = 18 * c) ∧
      a ^ 6 = -108 := by
  subst ha
  refine ⟨⟨?_, ?_⟩, ⟨by ring, ?_⟩, ?_⟩
  · linear_combination s ^ 3 * hc
  · linear_combination 2 * s * hs
  · linear_combination c * s ^ 4 * hc + 2 * c * (s ^ 2 - 3) * hs
  · linear_combination (c ^ 3 + 2) * s ^ 6 * hc + 4 * (s ^ 4 - 3 * s ^ 2 + 9) * hs

/-- `X ^ 3 - 2` has no rational root: the exponent of `2` in a cube is a multiple of `3`. -/
lemma no_rational_cube_root (x : ℚ) : x ^ 3 ≠ 2 := by
  intro h
  have := congrArg (padicValRat 2) h
  rw [padicValRat.pow, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicValRat.self (by norm_num)] at this
  push_cast at this
  omega

lemma cubic_irreducible : Irreducible cubic := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [cubic_natDegree]) fun x hx => ?_
  refine no_rational_cube_root x ?_
  have h : x ^ 3 - 2 = 0 := by simpa [cubic, IsRoot] using hx
  linear_combination h

lemma finrank_c (hc : c ^ 3 = 2) : Module.finrank ℚ ℚ⟮c⟯ = 3 := by
  rw [finrank_adjoin cubic_monic cubic_irreducible (by rw [aeval_cubic, hc, sub_self]),
    cubic_natDegree]

/-- No element of `ℚ(c)` has the square `-3`: its degree `2` does not divide `3`. -/
lemma no_sqrt_in (hc : c ^ 3 = 2) (x : ℚ⟮c⟯) : x ^ 2 ≠ -3 := by
  intro hx
  have hm : (X ^ 2 + 3 : ℚ[X]).Monic := by monicity!
  have hd : (X ^ 2 + 3 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hi : Irreducible (X ^ 2 + 3 : ℚ[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun y hy => ?_
    have h : y ^ 2 + 3 = 0 := by simpa [IsRoot] using hy
    nlinarith [sq_nonneg y]
  have hx' : (x : L) ^ 2 = -3 := (pow_eq_iff x 2 3).2.1 hx
  have h2 : Module.finrank ℚ ℚ⟮(x : L)⟯ = 2 := by
    rw [finrank_adjoin hm hi (by rw [map_add, map_pow, aeval_X, hx', map_ofNat]; ring), hd]
  have hle : ℚ⟮(x : L)⟯ ≤ ℚ⟮c⟯ := adjoin_simple_le_iff.2 x.2
  have := finrank_dvd_of_le_right hle
  rw [h2, finrank_c hc] at this
  omega

lemma s_not_mem (hc : c ^ 3 = 2) (hs : s ^ 2 = -3) : s ∉ ℚ⟮c⟯ := fun h =>
  no_sqrt_in hc ⟨s, h⟩ ((pow_eq_iff _ 2 3).2.2 hs)

/-- `ℚ(c, s)` has degree `6`. -/
lemma finrank_cs (hc : c ^ 3 = 2) (hs : s ^ 2 = -3) : Module.finrank ℚ ℚ⟮c, s⟯ = 6 := by
  have hm : (X ^ 2 + 3 : ℚ⟮c⟯[X]).Monic := by monicity!
  have hd : (X ^ 2 + 3 : ℚ⟮c⟯[X]).natDegree = 2 := by compute_degree!
  have hi : Irreducible (X ^ 2 + 3 : ℚ⟮c⟯[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun y hy => ?_
    have h : y ^ 2 + 3 = 0 := by simpa [IsRoot] using hy
    exact no_sqrt_in hc y (by linear_combination h)
  have h2 : Module.finrank ℚ⟮c⟯ ℚ⟮c⟯⟮s⟯ = 2 := by
    rw [finrank_adjoin hm hi (by rw [map_add, map_pow, aeval_X, hs, map_ofNat]; ring), hd]
  have h3 := Module.finrank_mul_finrank ℚ ℚ⟮c⟯ ℚ⟮c⟯⟮s⟯
  rw [h2, finrank_c hc] at h3
  rw [← adjoin_simple_adjoin_simple]
  have h4 : Module.finrank ℚ (ℚ⟮c⟯⟮s⟯.restrictScalars ℚ) = Module.finrank ℚ ℚ⟮c⟯⟮s⟯ :=
    LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun q x => map_rat_smul
          (AddMonoidHom.mk' (fun x : ℚ⟮c⟯⟮s⟯.restrictScalars ℚ => (⟨x.1, x.2⟩ : ℚ⟮c⟯⟮s⟯))
            fun _ _ => rfl) q x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  omega

/-- `ℚ(a) = ℚ(c, s)`. -/
lemma adjoin_a (hc : c ^ 3 = 2) (hs : s ^ 2 = -3) (ha : a = c * s) : ℚ⟮a⟯ = ℚ⟮c, s⟯ := by
  have : CharZero L := algebraRat.charZero L
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := powers hc hs ha
  have haa : a ∈ ℚ⟮a⟯ := mem_adjoin_simple_self ℚ a
  apply le_antisymm
  · rw [adjoin_simple_le_iff, ha]
    exact mul_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))
  · rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · have : x = a ^ 4 / 18 := by rw [h3, h4]; field_simp
      rw [this]
      exact div_mem (pow_mem haa 4) (ofNat_mem _ 18)
    · have : x = -(a ^ 3) / 6 := by rw [h1, h2]; field_simp
      rw [this]
      exact div_mem (neg_mem (pow_mem haa 3)) (ofNat_mem _ 6)

lemma minpoly_a (hc : c ^ 3 = 2) (hs : s ^ 2 = -3) (ha : a = c * s) : minpoly ℚ a = sextic := by
  have h0 : aeval a sextic = 0 := by rw [aeval_sextic, (powers hc hs ha).2.2]; ring
  have hint : IsIntegral ℚ a := isIntegral_root sextic_monic h0
  have hdeg : (minpoly ℚ a).natDegree = 6 := by
    rw [← adjoin.finrank hint, adjoin_a hc hs ha, finrank_cs hc hs]
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) sextic_monic
    (minpoly.dvd ℚ a h0) (by rw [hdeg, sextic_natDegree])).symm

lemma irreducible_of_numbers (hc : c ^ 3 = 2) (hs : s ^ 2 = -3) : Irreducible sextic := by
  have h0 : aeval (c * s) sextic = 0 := by rw [aeval_sextic, (powers hc hs rfl).2.2]; ring
  rw [← minpoly_a hc hs rfl]
  exact minpoly.irreducible (isIntegral_root sextic_monic h0)

/-- Every root of `X ^ 6 + 108` is a product `c s`. -/
lemma numbers_of_root (ha : a ^ 6 = -108) :
    (a ^ 4 / 18) ^ 3 = 2 ∧ (-(a ^ 3) / 6) ^ 2 = -3 ∧ a = a ^ 4 / 18 * (-(a ^ 3) / 6) := by
  have : CharZero L := algebraRat.charZero L
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination (a ^ 6 - 108) * ha
  · linear_combination ha
  · linear_combination a * ha

end Numbers

/-! ### The cubic over the field of the sextic -/

section CubicOverSextic

variable {E : Type*} [Field E] [Algebra ℚ E]

/-- If `x ^ 6 = -108`, then `X ^ 3 - 2` has the roots `x⁴/18` and `-x⁴/36 ± x/2`. -/
lemma cubic_over (x : E) (hx : x ^ 6 = -108) :
    IsFactorisation (cubic.map (algebraMap ℚ E))
      ![X - C (x ^ 4 / 18), X - C (-(x ^ 4) / 36 + x / 2), X - C (-(x ^ 4) / 36 - x / 2)]
      ![1, 1, 1] := by
  have : CharZero E := algebraRat.charZero E
  have h0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have h3 : x ^ 3 ≠ 6 ∧ x ^ 3 ≠ -6 := by
    constructor <;> intro h <;>
    · have : x ^ 6 = 36 := by rw [show x ^ 6 = (x ^ 3) ^ 2 by ring, h]; norm_num
      rw [this] at hx; norm_num at hx
  refine factorisation_three (monic_X_sub_C _) (irreducible_X_sub_C _) (monic_X_sub_C _)
    (irreducible_X_sub_C _) (monic_X_sub_C _) (irreducible_X_sub_C _) ?_ ?_ ?_ ?_
  · intro h
    have h' := C_injective (sub_right_injective h)
    field_simp at h'
    exact h3.1 (mul_left_cancel₀ h0 (by linear_combination x * h' / 108))
  · intro h
    have h' := C_injective (sub_right_injective h)
    field_simp at h'
    exact h3.2 (mul_left_cancel₀ h0 (by linear_combination x * h' / 108))
  · intro h
    have h' := C_injective (sub_right_injective h)
    exact h0 (by linear_combination h')
  · rw [cubic_map]
    have key : ∀ u v w : E, u + v + w = 0 → u * v + u * w + v * w = 0 → u * v * w = 2 →
        (X ^ 3 - 2 : E[X]) = (X - C u) * (X - C v) * (X - C w) := by
      intro u v w h1 h2 h3
      have h1' := congrArg (C : E → E[X]) h1
      have h2' := congrArg (C : E → E[X]) h2
      have h3' := congrArg (C : E → E[X]) h3
      simp only [C_add, C_mul, C_0, map_ofNat] at h1' h2' h3'
      linear_combination X ^ 2 * h1' - X * h2' + h3'
    apply key
    · ring
    · linear_combination (-(x ^ 2) / 432) * hx
    · linear_combination (x ^ 6 / 23328 - 1 / 72 - 1 / 216) * hx

end CubicOverSextic

/-! ### The sextic and the cubic over the field of the cubic -/

section OverCubic

variable {E : Type*} [Field E]

/-- The two products of the text. -/
lemma products (c : E) (hc : c ^ 3 = 2) :
    ((X ^ 2 + C (3 * c) * X + C (3 * c ^ 2)) * (X ^ 2 - C (3 * c) * X + C (3 * c ^ 2)) : E[X])
        = X ^ 4 - C (3 * c ^ 2) * X ^ 2 + C (9 * c ^ 4) ∧
      (X ^ 6 + 108 : E[X]) = (X ^ 2 + C (3 * c ^ 2)) * (X ^ 2 + C (3 * c) * X + C (3 * c ^ 2)) *
        (X ^ 2 - C (3 * c) * X + C (3 * c ^ 2)) := by
  have h := congrArg (C : E → E[X]) hc
  simp only [C_pow, map_ofNat] at h
  simp only [C_mul, C_pow, map_ofNat]
  exact ⟨by ring, by linear_combination -27 * (C c ^ 3 + 2) * h⟩

variable {L L' : Type*} [Field L] [Algebra ℚ L] [Field L'] [Algebra ℚ L'] {a : L} {c : L'}

/-- By reciprocity every monic irreducible factor of the sextic over `ℚ(c)` has degree
`6 · 1 / 3 = 2`, and there are three of them, with exponent `1`. -/
lemma sextic_pieces (ha : a ^ 6 = -108) (hc : c ^ 3 = 2) {r : ℕ} {q : Fin r → ℚ⟮c⟯[X]}
    {d : Fin r → ℕ} (hq : IsFactorisation (sextic.map (algebraMap ℚ ℚ⟮c⟯)) q d) :
    r = 3 ∧ ∀ j, (q j).natDegree = 2 ∧ d j = 1 := by
  have ha0 : aeval a sextic = 0 := by rw [aeval_sextic, ha]; ring
  have hc0 : aeval c cubic = 0 := by rw [aeval_cubic, hc, sub_self]
  have hx : (AdjoinSimple.gen ℚ a) ^ 6 = -108 := (pow_eq_iff _ 6 108).2.2 ha
  obtain ⟨h1, h2, h3⟩ := numbers_of_root ha
  obtain ⟨⟨hr, σ, hσ⟩, -⟩ := reciprocity sextic_monic (irreducible_of_numbers h1 h2) cubic_monic
    cubic_irreducible ha0 hc0 (cubic_over _ hx) hq
  refine ⟨hr.symm, fun j => ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective j
  have h := hσ i
  rw [sextic_natDegree, cubic_natDegree] at h
  have hi : (![X - C ((AdjoinSimple.gen ℚ a) ^ 4 / 18),
      X - C (-((AdjoinSimple.gen ℚ a) ^ 4) / 36 + (AdjoinSimple.gen ℚ a) / 2),
      X - C (-((AdjoinSimple.gen ℚ a) ^ 4) / 36 - (AdjoinSimple.gen ℚ a) / 2)] i).natDegree = 1 ∧
      (![1, 1, 1] : Fin 3 → ℕ) i = 1 := by
    fin_cases i <;> exact ⟨natDegree_X_sub_C _, rfl⟩
  rw [hi.1, hi.2] at h
  exact ⟨by omega, h.2.symm⟩

/-- A monic divisor of degree `2` of the sextic over `ℚ(c)` is irreducible. -/
lemma quadratic_irreducible (ha : a ^ 6 = -108) (hc : c ^ 3 = 2) {u : ℚ⟮c⟯[X]} (hu : u.Monic)
    (hd : u.natDegree = 2) (hdvd : u ∣ sextic.map (algebraMap ℚ ℚ⟮c⟯)) : Irreducible u := by
  obtain ⟨r, q, d, hq⟩ := exists_factorisation (sextic_monic.map (algebraMap ℚ ℚ⟮c⟯))
  obtain ⟨h, hh, hhu⟩ := WfDvdMonoid.exists_irreducible_factor (a := u)
    (fun hun => by simp [natDegree_eq_zero_of_isUnit hun] at hd) hu.ne_zero
  obtain ⟨j, hj⟩ := hq.exists_dvd hh (hhu.trans hdvd)
  have : q j = u := (eq_of_monic_of_dvd_of_natDegree_le (hq.monic j) hu (hj.trans hhu)
    (by rw [hd, ((sextic_pieces ha hc hq).2 j).1])).symm
  exact this ▸ hq.irreducible j

/-- The sextic over `ℚ(c)`. -/
lemma sextic_over (ha : a ^ 6 = -108) (hc : c ^ 3 = 2) (y : ℚ⟮c⟯) (hy : y ^ 3 = 2) :
    IsFactorisation (sextic.map (algebraMap ℚ ℚ⟮c⟯))
      ![X ^ 2 + C (3 * y ^ 2), X ^ 2 + C (3 * y) * X + C (3 * y ^ 2),
        X ^ 2 - C (3 * y) * X + C (3 * y ^ 2)] ![1, 1, 1] := by
  have hy0 : y ≠ 0 := by rintro rfl; norm_num at hy
  have hp := (products y hy).2
  rw [← sextic_map] at hp
  have hm1 : (X ^ 2 + C (3 * y ^ 2) : ℚ⟮c⟯[X]).Monic := by monicity!
  have hm2 : (X ^ 2 + C (3 * y) * X + C (3 * y ^ 2) : ℚ⟮c⟯[X]).Monic := by monicity!
  have hm3 : (X ^ 2 - C (3 * y) * X + C (3 * y ^ 2) : ℚ⟮c⟯[X]).Monic := by monicity!
  refine factorisation_three
    hm1 (quadratic_irreducible ha hc hm1 (by compute_degree!) ⟨_, hp.trans (mul_assoc _ _ _)⟩)
    hm2 (quadratic_irreducible ha hc hm2 (by compute_degree!) ⟨(X ^ 2 + C (3 * y ^ 2)) * (X ^ 2 - C (3 * y) * X + C (3 * y ^ 2)),
      hp.trans (by ring)⟩)
    hm3 (quadratic_irreducible ha hc hm3 (by compute_degree!) ⟨_, hp.trans (mul_comm _ _)⟩)
    ?_ ?_ ?_ hp
  all_goals
    intro h
    have h' := congrArg (eval 1) h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h'
    apply hy0
  · linear_combination -h' / 3
  · linear_combination h' / 3
  · linear_combination h' / 6

/-- The cubic over its own field `ℚ(c)`: degrees `1` and `2`. -/
lemma cubic_over_itself (hc : c ^ 3 = 2) (y : ℚ⟮c⟯) (hy : y ^ 3 = 2) :
    IsFactorisation (cubic.map (algebraMap ℚ ℚ⟮c⟯)) ![X - C y, X ^ 2 + C y * X + C (y ^ 2)]
      ![1, 1] := by
  have hy0 : y ≠ 0 := by rintro rfl; norm_num at hy
  have hd : (X ^ 2 + C y * X + C (y ^ 2) : ℚ⟮c⟯[X]).natDegree = 2 := by compute_degree!
  refine factorisation_two (monic_X_sub_C _) (irreducible_X_sub_C _) (by monicity!)
    (irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_) ?_ ?_
  · -- a root would give a square root of `-3` in `ℚ(c)`
    have h : x ^ 2 + y * x + y ^ 2 = 0 := by simpa [IsRoot] using hx
    apply no_sqrt_in hc ((2 * x + y) / y)
    field_simp
    linear_combination 4 * h
  · intro h
    have := congrArg natDegree h
    rw [hd, natDegree_X_sub_C] at this
    omega
  · rw [cubic_map]
    have h := congrArg (C : ℚ⟮c⟯ → ℚ⟮c⟯[X]) hy
    simp only [C_pow, map_ofNat] at h ⊢
    linear_combination h

end OverCubic

/-! ### The example and the witness -/

/-- **`fld.adjoin.eg-six-and-three`.** Let `c` be a complex root of `X ^ 3 - 2`, let `s ^ 2 = -3` and
`a = c s`. The theorem states in order: the powers of `a`; the degrees of `ℚ(c)`, `ℚ(c, s)` and
`ℚ(a)`, and that `X ^ 6 + 108` is irreducible and is the minimal polynomial of `a`; the three roots
`c, ω c, ω² c` of `X ^ 3 - 2` in `ℚ(a)` in terms of `a`, and the three factors of degree `1`; the
three factors of degree `2` of `X ^ 6 + 108` over `ℚ(c)`, with the product of the last two; and the
two factors of `X ^ 3 - 2` over its own field. -/
theorem six_and_three (c s a ω : ℂ) (hc : c ^ 3 = 2) (hs : s ^ 2 = -3) (ha : a = c * s)
    (hω : ω = (-1 + s) / 2) :
    (a ^ 3 = 2 * s ^ 3 ∧ 2 * s ^ 3 = -6 * s ∧ a ^ 4 = c ^ 4 * s ^ 4 ∧ c ^ 4 * s ^ 4 = 18 * c ∧
      a ^ 6 = -108) ∧
    ((∀ x : ℚ, x ^ 3 ≠ 2) ∧ Module.finrank ℚ ℚ⟮c⟯ = 3 ∧ s ∉ ℚ⟮c⟯ ∧
      Module.finrank ℚ ℚ⟮c, s⟯ = 6 ∧ ℚ⟮a⟯ = ℚ⟮c, s⟯ ∧ Module.finrank ℚ ℚ⟮a⟯ = 6 ∧
      Irreducible sextic ∧ minpoly ℚ a = sextic) ∧
    (ω ∈ ℚ⟮a⟯ ∧ ω ^ 2 + ω + 1 = 0 ∧
      c = a ^ 4 / 18 ∧ ω * c = -(a ^ 4) / 36 + a / 2 ∧ ω ^ 2 * c = -(a ^ 4) / 36 - a / 2 ∧
      ∀ x : ℚ⟮a⟯, (x : ℂ) = a →
        IsFactorisation (cubic.map (algebraMap ℚ ℚ⟮a⟯))
          ![X - C (x ^ 4 / 18), X - C (-(x ^ 4) / 36 + x / 2), X - C (-(x ^ 4) / 36 - x / 2)]
          ![1, 1, 1]) ∧
    (∀ y : ℚ⟮c⟯, (y : ℂ) = c →
      IsFactorisation (sextic.map (algebraMap ℚ ℚ⟮c⟯))
        ![X ^ 2 + C (3 * y ^ 2), X ^ 2 + C (3 * y) * X + C (3 * y ^ 2),
          X ^ 2 - C (3 * y) * X + C (3 * y ^ 2)] ![1, 1, 1] ∧
      ((X ^ 2 + C (3 * y) * X + C (3 * y ^ 2)) * (X ^ 2 - C (3 * y) * X + C (3 * y ^ 2)) : ℚ⟮c⟯[X])
        = X ^ 4 - C (3 * y ^ 2) * X ^ 2 + C (9 * y ^ 4) ∧
      IsFactorisation (cubic.map (algebraMap ℚ ℚ⟮c⟯)) ![X - C y, X ^ 2 + C y * X + C (y ^ 2)]
        ![1, 1]) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h6⟩ := powers hc hs ha
  have h4' : a ^ 4 = 18 * c := h3.trans h4
  refine ⟨⟨h1, h2, h3, h4, h6⟩, ⟨no_rational_cube_root, finrank_c hc, s_not_mem hc hs,
    finrank_cs hc hs, adjoin_a hc hs ha, (adjoin_a hc hs ha) ▸ finrank_cs hc hs,
    irreducible_of_numbers hc hs, minpoly_a hc hs ha⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hsa : s ∈ ℚ⟮a⟯ := by
      rw [adjoin_a hc hs ha]; exact subset_adjoin ℚ _ (by simp)
    rw [hω]
    exact div_mem (add_mem (neg_mem (one_mem _)) hsa) (ofNat_mem _ 2)
  · rw [hω]; linear_combination hs / 4
  · rw [h4']; ring
  · rw [h4', ha, hω]; ring
  · rw [h4', ha, hω]; linear_combination c / 4 * hs
  · intro x hx
    exact cubic_over x ((pow_eq_iff x 6 108).2.2 (by rw [hx]; exact h6))
  · intro y hy
    have hy3 : y ^ 3 = 2 := (pow_eq_iff y 3 2).1.2 (by rw [hy]; exact hc)
    exact ⟨sextic_over h6 hc y hy3, (products y hy3).1, cubic_over_itself hc y hy3⟩

/-- The sextic has no root in `ℚ(b)`: the root would generate a field of degree `6` inside a field of
degree `3`. -/
lemma no_root {L : Type*} [Field L] [Algebra ℚ L] {b : L} (hb : b ^ 3 = 2)
    (hi : Irreducible sextic) (y : ℚ⟮b⟯) : aeval y sextic ≠ 0 := by
  intro hy
  have hy' : aeval (y : L) sextic = 0 := by
    have := congrArg (algebraMap ℚ⟮b⟯ L) hy
    rwa [← aeval_algebraMap_apply, map_zero] at this
  have h6 : Module.finrank ℚ ℚ⟮(y : L)⟯ = 6 := by
    rw [finrank_adjoin sextic_monic hi hy', sextic_natDegree]
  have hle : ℚ⟮(y : L)⟯ ≤ ℚ⟮b⟯ := adjoin_simple_le_iff.2 y.2
  have := finrank_dvd_of_le_right hle
  rw [h6, finrank_c hb] at this
  omega

lemma exists_numbers : ∃ c s : ℂ, c ^ 3 = 2 ∧ s ^ 2 = -3 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (n := 3) (by norm_num)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (n := 2) (by norm_num)
  exact ⟨c, s, hc, hs⟩

/-- **`fld.adjoin.false-mutual.witness`.** `X ^ 6 + 108` and `X ^ 3 - 2` are irreducible over `ℚ`. For
every root `a` of the first and every root `b` of the second, in any extensions, the second has three
different roots in `ℚ(a)` and the first has none in `ℚ(b)`; every factorisation of the second over
`ℚ(a)` has three factors of degree `1`, and every factorisation of the first over `ℚ(b)` has three
factors of degree `2`. So the claim is false: that a root of `g` in `K(a)` always brings a root of `f`
in `K(b)`. -/
theorem not_mutual :
    (Irreducible sextic ∧ Irreducible cubic) ∧
    (∀ (L L' : Type) [Field L] [Algebra ℚ L] [Field L'] [Algebra ℚ L'] (a : L) (b : L'),
      aeval a sextic = 0 → aeval b cubic = 0 →
        (∃ x : Fin 3 → ℚ⟮a⟯, Function.Injective x ∧ ∀ i, aeval (x i) cubic = 0) ∧
        (∀ y : ℚ⟮b⟯, aeval y sextic ≠ 0) ∧
        (∀ (r : ℕ) (p : Fin r → ℚ⟮a⟯[X]) (e : Fin r → ℕ),
          IsFactorisation (cubic.map (algebraMap ℚ ℚ⟮a⟯)) p e →
            r = 3 ∧ ∀ i, (p i).natDegree = 1 ∧ e i = 1) ∧
        (∀ (r : ℕ) (q : Fin r → ℚ⟮b⟯[X]) (d : Fin r → ℕ),
          IsFactorisation (sextic.map (algebraMap ℚ ℚ⟮b⟯)) q d →
            r = 3 ∧ ∀ i, (q i).natDegree = 2 ∧ d i = 1)) ∧
    ¬ ∀ (K L L' : Type) [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L'] (f g : K[X])
        (a : L) (b : L'), Irreducible f → Irreducible g → aeval a f = 0 → aeval b g = 0 →
        (∃ x : K⟮a⟯, aeval x g = 0) → ∃ y : K⟮b⟯, aeval y f = 0 := by
  obtain ⟨c, s, hc, hs⟩ := exists_numbers
  have hi := irreducible_of_numbers hc hs
  have three : ∀ (L : Type) [Field L] [Algebra ℚ L] (a : L), aeval a sextic = 0 →
      ∃ x : Fin 3 → ℚ⟮a⟯, Function.Injective x ∧ ∀ i, aeval (x i) cubic = 0 := by
    intro L _ _ a ha
    rw [aeval_sextic] at ha
    have hx : (AdjoinSimple.gen ℚ a) ^ 6 = -108 :=
      (pow_eq_iff _ 6 108).2.2 (eq_neg_of_add_eq_zero_left ha)
    have hF := cubic_over _ hx
    set x := AdjoinSimple.gen ℚ a
    have hp : ∀ i, ![X - C (x ^ 4 / 18), X - C (-(x ^ 4) / 36 + x / 2),
        X - C (-(x ^ 4) / 36 - x / 2)] i
          = X - C (![x ^ 4 / 18, -(x ^ 4) / 36 + x / 2, -(x ^ 4) / 36 - x / 2] i) := by
      intro i; fin_cases i <;> rfl
    refine ⟨![x ^ 4 / 18, -(x ^ 4) / 36 + x / 2, -(x ^ 4) / 36 - x / 2], ?_, ?_⟩
    · intro i j hij
      exact hF.injective (by rw [hp, hp, hij])
    · intro i
      have hd := (dvd_pow_self _ (hF.pos i).ne').trans (hF.dvd i)
      rw [hp, dvd_iff_isRoot, IsRoot, eval_map_algebraMap] at hd
      exact hd
  refine ⟨⟨hi, cubic_irreducible⟩, ?_, ?_⟩
  · intro L L' _ _ _ _ a b ha hb
    have ha' : a ^ 6 = -108 := by rw [aeval_sextic] at ha; exact eq_neg_of_add_eq_zero_left ha
    have hb' : b ^ 3 = 2 := by rw [aeval_cubic] at hb; exact sub_eq_zero.1 hb
    refine ⟨three L a ha, no_root hb' hi, ?_, fun r q d hq => sextic_pieces ha' hb' hq⟩
    -- the number of pieces and their degrees, by reciprocity in the other direction
    intro r p e hp
    obtain ⟨t, q, d, hq⟩ := exists_factorisation (sextic_monic.map (algebraMap ℚ ℚ⟮b⟯))
    obtain ⟨ht, hq2⟩ := sextic_pieces ha' hb' hq
    obtain ⟨⟨hr, σ, hσ⟩, -⟩ :=
      reciprocity sextic_monic hi cubic_monic cubic_irreducible ha hb hp hq
    refine ⟨hr.trans ht, fun i => ?_⟩
    have h := hσ i
    rw [sextic_natDegree, cubic_natDegree, (hq2 (σ i)).1, (hq2 (σ i)).2] at h
    exact ⟨by omega, h.2⟩
  · intro h
    have ha : aeval (c * s) sextic = 0 := by rw [aeval_sextic, (powers hc hs rfl).2.2]; ring
    have hb : aeval c cubic = 0 := by rw [aeval_cubic, hc, sub_self]
    obtain ⟨x, -, hx⟩ := three ℂ (c * s) ha
    obtain ⟨y, hy⟩ := h ℚ ℂ ℂ sextic cubic (c * s) c hi cubic_irreducible ha hb ⟨x 0, hx 0⟩
    exact no_root hc hi y hy

end Arche.Lessons.Next.N3Adjoin.SixAndThree
