import Arche.Lessons.Next.N3Layers.NormalLayers
import Arche.Lessons.Next.N3Layers.SharedLinear
import Arche.Lessons.Next.N3Layers.SharedRoots
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.Tactic

/-!
# Two equations of degree six in characteristic 3

`L = K(a)` with `a⁶ + sa³ + c = 0`, where `K = 𝔽₃(s)` and `c = 1`, or `K = 𝔽₃(t)(s)` and `c = t`.
-/

namespace Arche.Lessons.Next.N3Layers.TwoSextics

open Polynomial IntermediateField Module

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### Third powers in `k(s)` in characteristic 3 -/

section Cubes

variable {k : Type*} [Field k] [CharP k 3]

/-- The coefficients of a third power in characteristic 3. -/
theorem coeff_cube (P : k[X]) (n : ℕ) : (P ^ 3).coeff (3 * n) = P.coeff n ^ 3 ∧
    (P ^ 3).coeff (3 * n + 1) = 0 ∧ (P ^ 3).coeff (3 * n + 2) = 0 := by
  have e : expand k 3 (P.map (frobenius k 3)) = P ^ 3 := by
    rw [← map_expand, map_frobenius_expand]
  rw [← e, coeff_expand three_pos, coeff_expand three_pos, coeff_expand three_pos]
  refine ⟨?_, ite_eq_right (by omega), ite_eq_right (by omega)⟩
  rw [ite_eq_left (dvd_mul_right 3 n), Nat.mul_div_cancel_left n three_pos, coeff_map, frobenius_def]

omit [CharP k 3] in
/-- Three elements of `k(s)` have a common denominator. -/
theorem common (x y z : RatFunc k) : ∃ P Q R d : k[X], d ≠ 0 ∧
    x * algebraMap k[X] (RatFunc k) d = algebraMap k[X] (RatFunc k) P ∧
    y * algebraMap k[X] (RatFunc k) d = algebraMap k[X] (RatFunc k) Q ∧
    z * algebraMap k[X] (RatFunc k) d = algebraMap k[X] (RatFunc k) R := by
  have hx := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hy := RatFunc.algebraMap_ne_zero y.denom_ne_zero
  have hz := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  refine ⟨x.num * y.denom * z.denom, y.num * x.denom * z.denom, z.num * x.denom * y.denom,
    x.denom * y.denom * z.denom,
    mul_ne_zero (mul_ne_zero x.denom_ne_zero y.denom_ne_zero) z.denom_ne_zero, ?_, ?_, ?_⟩
  · nth_rw 1 [← x.num_div_denom]
    simp only [map_mul]; field_simp
  · nth_rw 1 [← y.num_div_denom]
    simp only [map_mul]; field_simp
  · nth_rw 1 [← z.num_div_denom]
    simp only [map_mul]; field_simp

/-- The variable `s` is not a third power in `k(s)`. -/
theorem var_not_cube (x : RatFunc k) : (RatFunc.X : RatFunc k) ≠ x ^ 3 := by
  intro h
  obtain ⟨P, -, -, d, hd, hP, -, -⟩ := common x 0 0
  have e : X * d ^ 3 = P ^ 3 := by
    apply RatFunc.algebraMap_injective k
    simp only [map_mul, map_pow, RatFunc.algebraMap_X, ← hP]
    rw [h]; ring
  have := congrArg (fun q => q.coeff (3 * d.natDegree + 1)) e
  simp only [coeff_X_mul, (coeff_cube _ _).1, (coeff_cube _ _).2.1] at this
  exact hd (leadingCoeff_eq_zero.mp (pow_eq_zero_iff three_ne_zero |>.mp this))

/-- If `c ∈ k` is a third power in `k(s')` with `s'³ = s`, that is, if `c = u³ + v³s + w³s²`, then
`c` is a third power in `k`. -/
theorem const_cube {c : k} {u v w : RatFunc k}
    (h : RatFunc.C c = u ^ 3 + v ^ 3 * RatFunc.X + w ^ 3 * RatFunc.X ^ 2) : ∃ r : k, c = r ^ 3 := by
  obtain ⟨P, Q, R, d, hd, hP, hQ, hR⟩ := common u v w
  have e : C c * d ^ 3 = P ^ 3 + Q ^ 3 * X + R ^ 3 * X ^ 2 := by
    apply RatFunc.algebraMap_injective k
    simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← hP, ← hQ,
      ← hR]
    rw [h]; ring
  -- Compare the coefficients at `s^(3n)`, where `n` is the degree of `d`.
  have hl : d.coeff d.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hd
  have h1 : (Q ^ 3 * X).coeff (3 * d.natDegree) = 0 := by
    rcases Nat.eq_zero_or_pos d.natDegree with h0 | h0
    · rw [h0, mul_zero, coeff_mul_X_zero]
    · rw [show 3 * d.natDegree = 3 * (d.natDegree - 1) + 2 + 1 by omega, coeff_mul_X,
        (coeff_cube _ _).2.2]
  have h2 : (R ^ 3 * X ^ 2).coeff (3 * d.natDegree) = 0 := by
    rcases Nat.eq_zero_or_pos d.natDegree with h0 | h0
    · rw [h0, mul_zero, coeff_mul_X_pow']; simp
    · rw [show 3 * d.natDegree = 3 * (d.natDegree - 1) + 1 + 2 by omega, coeff_mul_X_pow,
        (coeff_cube _ _).2.1]
  have := congrArg (fun q => q.coeff (3 * d.natDegree)) e
  simp only [coeff_add, coeff_C_mul, (coeff_cube _ _).1, h1, h2, add_zero] at this
  exact ⟨P.coeff d.natDegree / d.coeff d.natDegree, by rw [div_pow, ← this]; field_simp⟩

end Cubes

/-! ### Step 1, for both equations -/

section General

variable {K : Type*} [Field K]

/-- The polynomial `X⁶ + sX³ + c`. -/
noncomputable def f (s c : K) : K[X] := X ^ 6 + C s * X ^ 3 + C c

theorem f_monic (s c : K) : (f s c).Monic := by unfold f; monicity!

theorem f_degree (s c : K) : (f s c).natDegree = 6 := by unfold f; compute_degree!

theorem coeffs (s c : K) : (f s c).coeff 3 = s ∧ (f s c).coeff 0 = c := by
  constructor <;> simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] <;> norm_num

/-- `f` has degree 1 in `s`, and its coefficients `X³` and `X⁶ + c` have no common factor. -/
theorem irreducible {F : Type*} [Field F] {c : F} (hc : c ≠ 0) :
    Irreducible (f (RatFunc.X : RatFunc F) (RatFunc.C c)) := by
  have e : f (RatFunc.X : RatFunc F) (RatFunc.C c) = (X ^ 6 + C c : F[X]).map (algebraMap F _) +
      C SharedLinear.t * (X ^ 3 : F[X]).map (algebraMap F _) := by
    simp only [f, Polynomial.map_pow, map_X, Polynomial.map_add, map_C, RatFunc.algebraMap_eq_C]
    ring
  have cop : IsCoprime (X ^ 6 + C c : F[X]) (X ^ 3) := by
    refine ⟨C c⁻¹, -(C c⁻¹ * X ^ 3), ?_⟩
    have : (C c⁻¹ * C c : F[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
    linear_combination this
  rw [e]
  exact SharedLinear.irreducible_linear cop (pow_ne_zero 3 X_ne_zero) (by rw [← e, f_degree]; omega)

variable {L : Type*} [Field L] [Algebra K L] {a : L} {s c : K}

theorem aeval_f (a : L) :
    aeval a (f s c) = a ^ 6 + algebraMap K L s * a ^ 3 + algebraMap K L c := by
  simp only [f, map_add, map_mul, map_pow, aeval_X, aeval_C]

variable [CharP K 3]

/-- Step 1. The degree is 6, `a` is not separable, and `S = K(a³)` has degree 2, if the discriminant
`s² - 4c = s² - c` of `Y² + sY + c` is not 0. -/
theorem step1 (hi : Irreducible (f s c)) (disc : s ^ 2 - c ≠ 0) (ha : aeval a (f s c) = 0)
    (gen : K⟮a⟯ = ⊤) : minpoly K a = f s c ∧ finrank K L = 6 ∧ FiniteDimensional K L ∧
      separableClosure K L = K⟮a ^ 3⟯ ∧ finrank K K⟮a ^ 3⟯ = 2 := by
  obtain ⟨hmin, h6, fin⟩ := SharedRoots.finrank_eq_of_root hi (f_monic s c) ha gen
  rw [f_degree] at h6
  have three : (3 : K[X]) = 0 := CharP.cast_eq_zero K[X] 3
  have nsep : ¬ IsSeparable K a := by
    have d : derivative (f s c) = 0 := by
      simp only [f, derivative_add, derivative_C_mul, derivative_X_pow, derivative_C,
        Nat.cast_ofNat, map_ofNat, add_zero]
      linear_combination (2 * X ^ (6 - 1) + C s * X ^ (3 - 1)) * three
    rw [IsSeparable, hmin, Polynomial.Separable, d, isCoprime_zero_right]
    exact hi.not_isUnit
  let g : K[X] := X ^ 2 + C s * X + C c
  have gm : g.Monic := by unfold g; monicity!
  have gd : g.natDegree = 2 := by unfold g; compute_degree!
  have hg : aeval (a ^ 3) g = 0 := by
    rw [aeval_f] at ha
    simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination ha
  have gs : g.Separable := by
    have d : derivative g = 2 * X + C s := by
      simp only [g, derivative_add, derivative_C_mul, derivative_X_pow, derivative_X, derivative_C,
        Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one, add_zero, mul_one]
    -- `g'² - 4g = s² - 4c`
    have h1 : (C (s ^ 2 - c)⁻¹ * (C s ^ 2 - C c) : K[X]) = 1 := by
      rw [← C_pow, ← C_sub, ← C_mul, inv_mul_cancel₀ disc, C_1]
    rw [Polynomial.Separable, d]
    refine ⟨-4 * C (s ^ 2 - c)⁻¹, C (s ^ 2 - c)⁻¹ * (2 * X + C s), ?_⟩
    linear_combination h1 - C (s ^ 2 - c)⁻¹ * C c * three
  obtain ⟨d2, -⟩ := SharedRoots.degrees gen three_pos two_pos h6 gm gd hg
  have le : K⟮a ^ 3⟯ ≤ separableClosure K L :=
    adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr (gs.of_dvd (minpoly.dvd _ _ hg)))
  refine ⟨hmin, h6, fin, (eq_of_le_of_finrank_le le ?_).symm, d2⟩
  rw [d2]
  -- `[S : K] · 3^n = 6` with `n ≠ 0`.
  obtain ⟨n, hn⟩ := (TwoLayers.twoLayers.{_, _, 0} K L 3).2.2.2
  have mul := finrank_mul_finrank K (separableClosure K L) L
  have ne : n ≠ 0 := by
    rintro rfl
    exact nsep (mem_separableClosure_iff.mp (finrank_eq_one_iff_eq_top.mp hn ▸ mem_top))
  have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right three_pos (by omega)
  rw [h6, hn] at mul
  nlinarith

omit [CharP K 3] in
theorem cube_mem_iff {x : L} : x ^ 3 ∈ (⊥ : IntermediateField K L) ↔
    ∃ β : K, algebraMap K L β = x ^ 3 := mem_bot

/-- If `b ∉ K` and `b³ ∈ K`, then `K(b)` has degree 3 over `K`. -/
theorem degree_three {b : L} (hb : b ∉ (⊥ : IntermediateField K L)) {β : K}
    (h : algebraMap K L β = b ^ 3) : finrank K K⟮b⟯ = 3 := by
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap K L).injective 3
  have hi : Irreducible (X ^ 3 - C β) := by
    refine irreducible_X_pow_sub_C_of_prime Nat.prime_three fun y hy => hb (mem_bot.mpr ⟨y, ?_⟩)
    have : (algebraMap K L y - b) ^ 3 = 0 := by rw [sub_pow_char, ← map_pow, hy, h, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff three_ne_zero |>.mp this)
  have h0 : aeval b (X ^ 3 - C β) = 0 := by simp [h]
  have hm : (X ^ 3 - C β).Monic := monic_X_pow_sub_C β three_ne_zero
  rw [adjoin.finrank ⟨_, hm, h0⟩, ← minpoly.eq_of_irreducible_of_monic hi h0 hm,
    natDegree_X_pow_sub_C]

omit [CharP K 3] in
/-- The elements of `K(b)` are `u + vb + wb²` if `b³ ∈ K`. -/
theorem normal_form {b : L} {β : K} (hb : algebraMap K L β = b ^ 3) {x : L} (hx : x ∈ K⟮b⟯) :
    ∃ u v w : K, x = algebraMap K L u + algebraMap K L v * b + algebraMap K L w * b ^ 2 := by
  have hm : (X ^ 3 - C β : K[X]).Monic := monic_X_pow_sub_C β three_ne_zero
  have h0 : aeval b (X ^ 3 - C β : K[X]) = 0 := by simp [hb]
  have int : IsIntegral K b := ⟨_, hm, h0⟩
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q, rfl⟩ := hx
  have deg : (q %ₘ (X ^ 3 - C β)).natDegree < 3 := by
    have := natDegree_modByMonic_lt q hm (fun h => by
      simpa [natDegree_X_pow_sub_C] using congrArg natDegree h)
    rwa [natDegree_X_pow_sub_C] at this
  refine ⟨(q %ₘ (X ^ 3 - C β)).coeff 0, (q %ₘ (X ^ 3 - C β)).coeff 1,
    (q %ₘ (X ^ 3 - C β)).coeff 2, ?_⟩
  change aeval b q = _
  rw [← aeval_modByMonic_eq_self_of_root h0, aeval_eq_sum_range' deg]
  simp [Finset.sum_range_succ, Algebra.smul_def]

/-- The third power of `u + vb + wb²`. -/
theorem cube_form (u v w : K) (b : L) {β : K} (hb : algebraMap K L β = b ^ 3) :
    (algebraMap K L u + algebraMap K L v * b + algebraMap K L w * b ^ 2) ^ 3 =
      algebraMap K L (u ^ 3 + v ^ 3 * β + w ^ 3 * β ^ 2) := by
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap K L).injective 3
  rw [add_pow_char, add_pow_char]
  simp only [map_add, map_mul, map_pow, hb]
  ring

/-- The images of an element with an iterated third power in `K` under all embeddings are equal. -/
theorem images_eq {Ω : Type*} [Field Ω] [Algebra K Ω] (σ τ : L →ₐ[K] Ω) {x : L}
    (hx : x ∈ perfectClosure K L) : σ x = τ x := by
  have : CharP Ω 3 := charP_of_injective_algebraMap (algebraMap K Ω).injective 3
  obtain ⟨k, y, hy⟩ := (mem_perfectClosure_iff_pow_mem 3).mp hx
  have e : (σ x - τ x) ^ 3 ^ k = 0 := by
    rw [sub_pow_char_pow, ← map_pow, ← map_pow, ← hy, σ.commutes, τ.commutes, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero k three_ne_zero) |>.mp e)

end General

/-! ### Step 2 and the first half of step 4: the equation `a⁶ + sa³ + 1 = 0` -/

/-- The field `𝔽₃(s)`. -/
abbrev BaseA : Type := RatFunc (ZMod 3)

/-- The variable of `𝔽₃(s)`. -/
noncomputable abbrev sA : BaseA := RatFunc.X

instance : CharP BaseA 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) BaseA).injective 3

theorem irreducibleA : Irreducible (f sA 1) := by
  have := irreducible (F := ZMod 3) one_ne_zero
  rwa [map_one] at this

theorem discA : sA ^ 2 - 1 ≠ 0 := by
  intro h
  have e : (X ^ 2 - 1 : (ZMod 3)[X]) = 0 := by
    apply RatFunc.algebraMap_injective (ZMod 3)
    simpa [RatFunc.algebraMap_X] using h
  exact (monic_X_pow_sub_C (1 : ZMod 3) two_ne_zero).ne_zero (by simpa using e)

section A

variable {L : Type*} [Field L] [Algebra BaseA L] {a : L}

theorem a_ne (h : a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0) : a ≠ 0 := by
  rintro rfl; simp at h

theorem rootA (h : a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0) : aeval a (f sA 1) = 0 := by
  rw [aeval_f, map_one, h]

/-- Dividing the equation by `a³` gives `u³ = a³ + a⁻³ = -s`. -/
theorem u_cube (h : a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0) :
    algebraMap BaseA L (-sA) = (a + a⁻¹) ^ 3 := by
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap BaseA L).injective 3
  have h0 := a_ne h
  rw [add_pow_char, map_neg]
  field_simp
  linear_combination -h

/-- `u` has degree 3 over `K`, as `s` is not a third power in `K`. -/
theorem u_degree (h : a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0) :
    finrank BaseA BaseA⟮a + a⁻¹⟯ = 3 := by
  refine degree_three (fun hu => ?_) (u_cube h)
  obtain ⟨y, hy⟩ := mem_bot.mp hu
  refine var_not_cube (-y) ((algebraMap BaseA L).injective ?_)
  have := u_cube h
  rw [map_neg] at this
  rw [map_pow, map_neg, hy]
  linear_combination -this

/-- Step 2. `P = K(u)`. -/
theorem step2 (h : a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0) (gen : BaseA⟮a⟯ = ⊤) :
    perfectClosure BaseA L = BaseA⟮a + a⁻¹⟯ := by
  obtain ⟨hmin, h6, _, hS, h2⟩ := step1 irreducibleA discA (rootA h) gen
  have d3 := u_degree h
  have le : BaseA⟮a + a⁻¹⟯ ≤ perfectClosure BaseA L := adjoin_simple_le_iff.mpr
    ((mem_perfectClosure_iff_pow_mem 3).mpr ⟨1, -sA, (u_cube h).trans (by rw [pow_one])⟩)
  by_contra hne
  -- `[L : K(u)] = 2` is prime, so a larger `P` is `L`.
  have top : perfectClosure BaseA L = ⊤ := by
    have m2 := finrank_mul_finrank BaseA (perfectClosure BaseA L) L
    have pos : 0 < finrank (perfectClosure BaseA L) L := finrank_pos
    have big : 3 < finrank BaseA (perfectClosure BaseA L) := by
      by_contra hle
      exact hne (eq_of_le_of_finrank_le le (by omega)).symm
    have m1 : 3 ∣ finrank BaseA (perfectClosure BaseA L) := by
      have := finrank_dvd_of_le_right le
      rwa [d3] at this
    obtain ⟨m, hm⟩ := m1
    rw [h6, hm] at m2
    refine finrank_eq_one_iff_eq_top.mp ?_
    have : 2 ≤ m := by omega
    nlinarith
  -- Then `a³ ∈ P` has one image, but `L` has two embeddings, which differ on `S = K(a³)`.
  have two := ((TwoLayers.twoLayers BaseA L 3).2.2.1 (AlgebraicClosure BaseA) {a} gen
    fun _ _ => IsAlgClosed.splits _).2
  rw [hS, h2] at two
  have : Finite (L →ₐ[BaseA] AlgebraicClosure BaseA) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨σ, τ, hne⟩ := Finite.one_lt_card_iff_nontrivial.mp (two ▸ one_lt_two)
  have eq : σ (a ^ 3) = τ (a ^ 3) := images_eq σ τ (top ▸ mem_top)
  refine hne (TwoLayers.step2 3 fun x hx => ?_)
  rw [hS] at hx
  have : BaseA⟮a ^ 3⟯.toSubalgebra ≤ AlgHom.equalizer σ τ := by
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic (.of_finite _ _)]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr eq)
  exact this hx

/-- Step 4. Over `L` the polynomial `f` is `(X - a)³(X - a⁻¹)³`. -/
theorem factorsA (h : a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0) :
    (f sA 1).map (algebraMap BaseA L) = (X - C a) ^ 3 * (X - C a⁻¹) ^ 3 := by
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap BaseA L).injective 3
  have h1 : (C (a ^ 3) * C (a⁻¹ ^ 3) : L[X]) = 1 := by
    rw [← C_mul, ← mul_pow, mul_inv_cancel₀ (a_ne h), one_pow, C_1]
  have h2 : (C (algebraMap BaseA L sA) : L[X]) = -(C (a ^ 3) + C (a⁻¹ ^ 3)) := by
    have := u_cube h
    rw [add_pow_char, map_neg] at this
    rw [← C_add, ← this, C_neg, neg_neg]
  rw [sub_pow_char, sub_pow_char, ← C_pow, ← C_pow]
  simp only [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, h2,
    map_one, Polynomial.map_one]
  linear_combination -h1

/-- Step 4. `a ≠ a⁻¹`, as `a² = 1` would give `a ∈ K`. -/
theorem a_ne_inv (h : a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0) (gen : BaseA⟮a⟯ = ⊤) :
    a ≠ a⁻¹ := by
  intro e
  have h0 := a_ne h
  have sq : a ^ 2 = 1 := by
    rw [pow_two]; nth_rw 2 [e]; exact mul_inv_cancel₀ h0
  have : a ∈ (⊥ : IntermediateField BaseA L) := by
    rcases sq_eq_one_iff.mp sq with h1 | h1 <;> rw [h1]
    · exact one_mem _
    · exact neg_mem (one_mem _)
  have h6 := (step1 irreducibleA discA (rootA h) gen).2.1
  rw [← IntermediateField.finrank_top', ← gen, adjoin_simple_eq_bot_iff.mpr this,
    IntermediateField.finrank_bot] at h6
  omega

/-- Step 4. The roots of `f` are `a` and `a⁻¹`. -/
theorem rootsA (h : a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0) :
    (f sA 1).rootSet L = {a, a⁻¹} := by
  ext x
  rw [mem_rootSet, Set.mem_insert_iff, Set.mem_singleton_iff, ← eval_map_algebraMap, factorsA h]
  simp [(f_monic sA 1).ne_zero, sub_eq_zero]

/-- Step 4. `L` is a splitting field of `f`, so it is normal. -/
theorem normalA (h : a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0) (gen : BaseA⟮a⟯ = ⊤) :
    IsSplittingField BaseA L (f sA 1) ∧ Normal BaseA L := by
  have : FiniteDimensional BaseA L := (step1 irreducibleA discA (rootA h) gen).2.2.1
  have sp : IsSplittingField BaseA L (f sA 1) := by
    refine isSplittingField_iff_intermediateField.mpr ⟨?_, ?_⟩
    · rw [factorsA h]
      exact ((Splits.X_sub_C a).pow 3).mul ((Splits.X_sub_C a⁻¹).pow 3)
    · rw [rootsA h, eq_top_iff, ← gen]
      exact adjoin.mono _ _ _ (by simp)
  exact ⟨sp, .of_isSplittingField (f sA 1)⟩

/-- The remark. `a` and `a⁻¹` are the roots of `X² - uX + 1`, so `L` is separable over `P`. -/
theorem remarkA (h : a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0) (gen : BaseA⟮a⟯ = ⊤)
    {P : IntermediateField BaseA L} (hu : a + a⁻¹ ∈ P) : Algebra.IsSeparable P L := by
  have h0 := a_ne h
  let q : P[X] := X ^ 2 - C ⟨a + a⁻¹, hu⟩ * X + 1
  have hq : q.map (algebraMap P L) = (X - C a) * (X - C a⁻¹) := by
    have h1 : (C a * C a⁻¹ : L[X]) = 1 := by rw [← C_mul, mul_inv_cancel₀ h0, C_1]
    simp only [q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, Polynomial.map_one, IntermediateField.algebraMap_apply, C_add]
    linear_combination -h1
  have sep : q.Separable := by
    rw [← separable_map (algebraMap P L), hq]
    exact (separable_X_sub_C).mul separable_X_sub_C
      (pairwise_coprime_X_sub_C Function.injective_id (a_ne_inv h gen))
  have rt : aeval a q = 0 := by rw [← eval_map_algebraMap, hq]; simp
  refine (separableClosure.eq_top_iff P L).mp (eq_top_iff.mpr ?_)
  rw [← SharedRoots.adjoin_middle gen P]
  exact adjoin_simple_le_iff.mpr
    (mem_separableClosure_iff.mpr (sep.of_dvd (minpoly.dvd _ _ rt)))

end A

/-! ### Step 3 and the second half of step 4: the equation `a⁶ + sa³ + t = 0` -/

/-- The field `𝔽₃(s, t)`, built as `𝔽₃(t)(s)`. -/
abbrev BaseB : Type := RatFunc (RatFunc (ZMod 3))

/-- The variable `s`. -/
noncomputable abbrev s : BaseB := RatFunc.X

/-- The variable `t`. -/
noncomputable abbrev t : BaseB := RatFunc.C RatFunc.X

instance : CharP BaseB 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) BaseB).injective 3

theorem irreducibleB : Irreducible (f s t) := irreducible RatFunc.X_ne_zero

theorem discB : s ^ 2 - t ≠ 0 := by
  intro h
  have e : (X ^ 2 - C RatFunc.X : (RatFunc (ZMod 3))[X]) = 0 := by
    apply RatFunc.algebraMap_injective
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
  exact (monic_X_pow_sub_C (RatFunc.X : RatFunc (ZMod 3)) two_ne_zero).ne_zero e

section B

variable {L : Type*} [Field L] [Algebra BaseB L] {a : L}

/-- Step 3. No `b ∈ L` outside `K` has its third power in `K`. -/
theorem no_root (ha : aeval a (f s t) = 0) (gen : BaseB⟮a⟯ = ⊤) {b : L}
    (hb : b ∉ (⊥ : IntermediateField BaseB L)) (hb3 : b ^ 3 ∈ (⊥ : IntermediateField BaseB L)) :
    False := by
  obtain ⟨hmin, h6, _, -, -⟩ := step1 irreducibleB discB ha gen
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap BaseB L).injective 3
  have inj := (algebraMap BaseB L).injective
  obtain ⟨β, hβ⟩ := mem_bot.mp hb3
  -- `K(b)` has degree 3 over `K`, and `a` has degree 2 over `K(b)`.
  have d1 : finrank BaseB BaseB⟮b⟯ = 3 := degree_three hb hβ
  have d2 : finrank BaseB⟮b⟯ L = 2 := by
    have := finrank_mul_finrank BaseB BaseB⟮b⟯ L
    rw [h6, d1] at this; omega
  let q := minpoly BaseB⟮b⟯ a
  have qm : q.Monic := minpoly.monic (.of_finite _ a)
  have qd : q.natDegree = 2 := by
    refine (adjoin.finrank (.of_finite _ a)).symm.trans (Eq.trans ?_ d2)
    rw [SharedRoots.adjoin_middle gen, IntermediateField.finrank_top']
  let s' : L := q.coeff 1
  let t' : L := q.coeff 0
  have rel : a ^ 2 + s' * a + t' = 0 := by
    have := minpoly.aeval BaseB⟮b⟯ a
    rw [aeval_eq_sum_range, show (minpoly BaseB⟮b⟯ a).natDegree = 2 from qd] at this
    have lead : (minpoly BaseB⟮b⟯ a).coeff 2 = 1 := by
      have := qm.coeff_natDegree
      rwa [qd] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, lead, OneMemClass.coe_one, one_mul,
      zero_add, pow_zero, pow_one, Algebra.smul_def, mul_one,
      IntermediateField.algebraMap_apply] at this
    linear_combination this
  -- The third powers of `s'` and `t'` lie in `K`.
  have cube {x : L} (hx : x ∈ BaseB⟮b⟯) : ∃ y : BaseB, algebraMap BaseB L y = x ^ 3 := by
    obtain ⟨u, v, w, rfl⟩ := normal_form hβ hx
    exact ⟨_, (cube_form u v w b hβ).symm⟩
  obtain ⟨s₁, hs₁⟩ := cube (q.coeff 1).2
  obtain ⟨t₁, ht₁⟩ := cube (q.coeff 0).2
  change _ = s' ^ 3 at hs₁
  change _ = t' ^ 3 at ht₁
  -- The third power of the relation is a second equation of degree 6 over `K`, so `f` it is.
  have h0 : aeval a (f s₁ t₁) = 0 := by
    have e : (a ^ 2 + s' * a + t') ^ 3 = 0 := by rw [rel]; ring
    rw [add_pow_char, add_pow_char] at e
    rw [aeval_f, hs₁, ht₁]
    linear_combination e
  have hf : f s₁ t₁ = f s t := by
    refine eq_of_monic_of_dvd_of_natDegree_le (f_monic s t) (f_monic s₁ t₁)
      (hmin ▸ minpoly.dvd _ _ h0) ?_
    rw [f_degree, f_degree]
  have es : s₁ = s := by
    have := congrArg (fun q => q.coeff 3) hf
    rwa [(coeffs _ _).1, (coeffs _ _).1] at this
  have et : t₁ = t := by
    have := congrArg (fun q => q.coeff 0) hf
    rwa [(coeffs _ _).2, (coeffs _ _).2] at this
  rw [es] at hs₁
  rw [et] at ht₁
  -- `K(s')` has degree 3 too, so it is `K(b)` and contains `t'`.
  have hs' : s' ∉ (⊥ : IntermediateField BaseB L) := fun h => by
    obtain ⟨y, hy⟩ := mem_bot.mp h
    exact var_not_cube y (inj (by rw [map_pow, hy]; exact hs₁))
  have eq : BaseB⟮s'⟯ = BaseB⟮b⟯ := eq_of_le_of_finrank_eq
    (adjoin_simple_le_iff.mpr (q.coeff 1).2) ((degree_three hs' hs₁).trans d1.symm)
  have ht' : t' ∈ BaseB⟮s'⟯ := eq ▸ (q.coeff 0).2
  -- So `t` is a third power in `K(s') = 𝔽₃(s', t)`.
  obtain ⟨u, v, w, e⟩ := normal_form hs₁ ht'
  have : t = u ^ 3 + v ^ 3 * s + w ^ 3 * s ^ 2 := inj (by
    rw [ht₁, e, cube_form u v w s' hs₁])
  obtain ⟨r, hr⟩ := const_cube this
  exact var_not_cube r hr

/-- Step 3. `P = K`: among the iterated third powers of an element of `P` outside `K` there is a
last one outside `K`. -/
theorem step3 (ha : aeval a (f s t) = 0) (gen : BaseB⟮a⟯ = ⊤) :
    perfectClosure BaseB L = ⊥ := by
  classical
  refine eq_bot_iff.mpr fun x hx => ?_
  have hx : ∃ k, x ^ 3 ^ k ∈ (⊥ : IntermediateField BaseB L) := by
    obtain ⟨k, hk⟩ := (mem_perfectClosure_iff_pow_mem 3).mp hx
    exact ⟨k, mem_bot.mpr hk⟩
  by_contra hn
  obtain ⟨n, hk⟩ : ∃ n, Nat.find hx = n + 1 := Nat.exists_eq_succ_of_ne_zero fun e => hn (by
    simpa [e] using Nat.find_spec hx)
  have h := Nat.find_spec hx
  rw [hk, pow_succ, pow_mul] at h
  exact no_root ha gen (Nat.find_min hx (by omega)) h

/-- Step 4. A normal extension would satisfy `[L : P] = [S : K] = 2`, but `[L : P] = 6`. -/
theorem not_normalB (ha : aeval a (f s t) = 0) (gen : BaseB⟮a⟯ = ⊤) : ¬ Normal BaseB L := by
  intro _
  obtain ⟨-, h6, _, hS, h2⟩ := step1 irreducibleB discB ha gen
  obtain ⟨-, hP, -, -, hd, -⟩ := NormalLayers.normalLayers BaseB L 3
  have e : NormalLayers.Fix BaseB L = ⊥ := by
    rw [← step3 ha gen]
    ext x
    rw [hP, mem_perfectClosure_iff_pow_mem 3]
    rfl
  rw [hS, h2, e, IntermediateField.finrank_bot', h6] at hd
  omega

end B

/-- `x.fld.layers.two-sextics.solution`. Here `S = separableClosure K L`, and `P = perfectClosure K L`
is the field of the elements with an iterated third power in `K`.
(a) For `K = 𝔽₃(s)` and `L = K(a)` with `a⁶ + sa³ + 1 = 0`: `S = K(a³)` has degree 2 and
`P = K(a + 1/a)` has degree 3. (c) `L` is the splitting field of `X⁶ + sX³ + 1`, whose roots are
`a ≠ 1/a`, so it is normal. By the remark `L/P` is separable.
(b) For `K = 𝔽₃(s, t)` and `L = K(a)` with `a⁶ + sa³ + t = 0`: `S = K(a³)` has degree 2 and `P = K`.
(c) `L/K` is not normal. In both cases `[L : K] = 6`, and such an `L` exists. -/
theorem twoSextics :
    ((∃ (L : Type) (_ : Field L) (_ : Algebra BaseA L) (a : L),
        a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0 ∧ BaseA⟮a⟯ = ⊤) ∧
      ∀ (L : Type) [Field L] [Algebra BaseA L] (a : L),
        a ^ 6 + algebraMap BaseA L sA * a ^ 3 + 1 = 0 → BaseA⟮a⟯ = ⊤ →
        finrank BaseA L = 6 ∧
        ((∀ x : L, x ∈ separableClosure BaseA L ↔ IsSeparable BaseA x) ∧
          ∀ x : L, x ∈ perfectClosure BaseA L ↔
            ∃ k : ℕ, x ^ 3 ^ k ∈ (⊥ : IntermediateField BaseA L)) ∧
        (separableClosure BaseA L = BaseA⟮a ^ 3⟯ ∧ finrank BaseA BaseA⟮a ^ 3⟯ = 2) ∧
        (perfectClosure BaseA L = BaseA⟮a + 1 / a⟯ ∧ finrank BaseA BaseA⟮a + 1 / a⟯ = 3) ∧
        (Normal BaseA L ∧ IsSplittingField BaseA L (f sA 1) ∧
          (f sA 1).rootSet L = {a, 1 / a} ∧ a ≠ 1 / a) ∧
        Algebra.IsSeparable (perfectClosure BaseA L) L) ∧
    ((∃ (L : Type) (_ : Field L) (_ : Algebra BaseB L) (a : L),
        a ^ 6 + algebraMap BaseB L s * a ^ 3 + algebraMap BaseB L t = 0 ∧ BaseB⟮a⟯ = ⊤) ∧
      ∀ (L : Type) [Field L] [Algebra BaseB L] (a : L),
        a ^ 6 + algebraMap BaseB L s * a ^ 3 + algebraMap BaseB L t = 0 → BaseB⟮a⟯ = ⊤ →
        finrank BaseB L = 6 ∧
        ((∀ x : L, x ∈ separableClosure BaseB L ↔ IsSeparable BaseB x) ∧
          ∀ x : L, x ∈ perfectClosure BaseB L ↔
            ∃ k : ℕ, x ^ 3 ^ k ∈ (⊥ : IntermediateField BaseB L)) ∧
        (separableClosure BaseB L = BaseB⟮a ^ 3⟯ ∧ finrank BaseB BaseB⟮a ^ 3⟯ = 2) ∧
        perfectClosure BaseB L = ⊥ ∧ ¬ Normal BaseB L) := by
  refine ⟨⟨?_, fun L _ _ a h gen => ?_⟩, ?_, fun L _ _ a h gen => ?_⟩
  · obtain ⟨L, _, _, a, ha, gen⟩ := SharedRoots.exists_root irreducibleA
    exact ⟨L, _, _, a, by rwa [aeval_f, map_one] at ha, gen⟩
  · obtain ⟨-, h6, -, hS, h2⟩ := step1 irreducibleA discA (rootA h) gen
    have hP := step2 h gen
    rw [one_div]
    refine ⟨h6, ⟨fun _ => mem_separableClosure_iff, fun x => ?_⟩, ⟨hS, h2⟩, ⟨hP, u_degree h⟩,
      ⟨(normalA h gen).2, (normalA h gen).1, rootsA h, a_ne_inv h gen⟩,
      remarkA h gen (hP ▸ mem_adjoin_simple_self BaseA _)⟩
    rw [mem_perfectClosure_iff_pow_mem 3]; rfl
  · obtain ⟨L, _, _, a, ha, gen⟩ := SharedRoots.exists_root irreducibleB
    exact ⟨L, _, _, a, (aeval_f a).symm.trans ha, gen⟩
  · have ha : aeval a (f s t) = 0 := (aeval_f a).trans h
    obtain ⟨-, h6, -, hS, h2⟩ := step1 irreducibleB discB ha gen
    refine ⟨h6, ⟨fun _ => mem_separableClosure_iff, fun x => ?_⟩, ⟨hS, h2⟩, step3 ha gen,
      not_normalB ha gen⟩
    rw [mem_perfectClosure_iff_pow_mem 3]; rfl

end Arche.Lessons.Next.N3Layers.TwoSextics
