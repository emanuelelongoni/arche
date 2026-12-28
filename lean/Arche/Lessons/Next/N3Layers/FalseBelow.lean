import Arche.Lessons.Next.N3Layers.TwoLayers
import Arche.Lessons.Next.N3Layers.SharedRoots
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.Tactic

/-!
# The layer without choice cannot always be put below

The base is `K = 𝔽₂(s)(t)`, and `L = K(a)` with `a⁴ + sa² + t = 0`.
-/

namespace Arche.Lessons.Next.N3Layers.FalseBelow

open Polynomial IntermediateField Module

/-- The field `𝔽₂(s, t)`, built as `𝔽₂(s)(t)`. -/
abbrev Base : Type := RatFunc (RatFunc (ZMod 2))

/-- The first variable. -/
noncomputable abbrev s : Base := RatFunc.C RatFunc.X

/-- The second variable. -/
noncomputable abbrev t : Base := RatFunc.X

/-- The polynomial `X⁴ + sX² + t`. -/
noncomputable def f : Base[X] := X ^ 4 + C s * X ^ 2 + C t

instance : CharP Base 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) Base).injective 2

/-! ### Squares in `k(t)` in characteristic 2 -/

section Squares

variable {k : Type*} [Field k] [CharP k 2]

/-- The coefficients of a square in characteristic 2. -/
theorem coeff_sq (P : k[X]) (n : ℕ) :
    (P ^ 2).coeff (2 * n) = P.coeff n ^ 2 ∧ (P ^ 2).coeff (2 * n + 1) = 0 := by
  have e : expand k 2 (P.map (frobenius k 2)) = P ^ 2 := by
    rw [← map_expand, map_frobenius_expand]
  rw [← e, coeff_expand two_pos, coeff_expand two_pos]
  refine ⟨?_, ite_eq_right (by omega)⟩
  rw [ite_eq_left (dvd_mul_right 2 n), Nat.mul_div_cancel_left n two_pos, coeff_map, frobenius_def]

omit [CharP k 2] in
/-- Two elements of `k(t)` have a common denominator. -/
theorem common (x y : RatFunc k) : ∃ P Q d : k[X], d ≠ 0 ∧
    x * algebraMap k[X] (RatFunc k) d = algebraMap k[X] (RatFunc k) P ∧
    y * algebraMap k[X] (RatFunc k) d = algebraMap k[X] (RatFunc k) Q := by
  have hx := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hy := RatFunc.algebraMap_ne_zero y.denom_ne_zero
  refine ⟨x.num * y.denom, y.num * x.denom, x.denom * y.denom,
    mul_ne_zero x.denom_ne_zero y.denom_ne_zero, ?_, ?_⟩
  · nth_rw 1 [← x.num_div_denom]
    simp only [map_mul]; field_simp
  · nth_rw 1 [← y.num_div_denom]
    simp only [map_mul]; field_simp

/-- `t` is not `x² + cy²` with `x, y ∈ k(t)` and `c ∈ k`: the right side has only even powers of
`t` after clearing denominators. -/
theorem t_ne (c : k) (x y : RatFunc k) : (RatFunc.X : RatFunc k) ≠ x ^ 2 + RatFunc.C c * y ^ 2 := by
  intro h
  obtain ⟨P, Q, d, hd, hP, hQ⟩ := common x y
  have e : X * d ^ 2 = P ^ 2 + C c * Q ^ 2 := by
    apply RatFunc.algebraMap_injective k
    simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← hP, ← hQ]
    rw [h]; ring
  have := congrArg (fun q => q.coeff (2 * d.natDegree + 1)) e
  simp only [coeff_X_mul, coeff_add, coeff_C_mul, (coeff_sq _ _).1, (coeff_sq _ _).2, mul_zero,
    add_zero] at this
  exact hd (leadingCoeff_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))

/-- A constant that is a square in `k(t)` is a square in `k`. -/
theorem const_sq {c : k} {x : RatFunc k} (h : RatFunc.C c = x ^ 2) : ∃ u : k, c = u ^ 2 := by
  obtain ⟨P, -, d, hd, hP, -⟩ := common x 0
  have e : C c * d ^ 2 = P ^ 2 := by
    apply RatFunc.algebraMap_injective k
    simp only [map_mul, map_pow, RatFunc.algebraMap_C, ← hP]
    rw [h]; ring
  have := congrArg (fun q => q.coeff (2 * d.natDegree)) e
  simp only [coeff_C_mul, (coeff_sq _ _).1] at this
  have hl : d.coeff d.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hd
  exact ⟨P.coeff d.natDegree / d.coeff d.natDegree, by rw [div_pow, ← this]; field_simp⟩

end Squares

instance : CharP (RatFunc (ZMod 2)) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2

/-- `s` is not a square in `K`. -/
theorem s_not_sq (x : Base) : s ≠ x ^ 2 := by
  intro h
  obtain ⟨u, hu⟩ := const_sq h
  exact t_ne (0 : ZMod 2) u 0 (by simpa using hu)

/-- `t` is not in `K²(s)`. So `s` and `t` have no square roots in one extension of degree 2. -/
theorem t_not (x y : Base) : t ≠ x ^ 2 + s * y ^ 2 := t_ne _ x y

/-! ### Step 1 -/

theorem f_monic : f.Monic := by unfold f; monicity!

theorem f_degree : f.natDegree = 4 := by unfold f; compute_degree!

theorem coeffs (c d : Base) : (X ^ 4 + C c * X ^ 2 + C d : Base[X]).coeff 2 = c ∧
    (X ^ 4 + C c * X ^ 2 + C d : Base[X]).coeff 0 = d := by
  constructor <;> simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] <;> norm_num

/-- `f` has degree 1 in `t` with leading coefficient `1`, so it is irreducible. -/
theorem f_irreducible : Irreducible f := by
  let F : (RatFunc (ZMod 2))[X][X] := X ^ 4 + C (C RatFunc.X) * X ^ 2 + C X
  have hF : F.Monic := by unfold F; monicity!
  have hs : Bivariate.swap F = X + C (X ^ 4 + C RatFunc.X * X ^ 2) := by
    simp [F, Bivariate.swap_Y, Bivariate.swap_C, map_pow]; ring
  have := SharedRoots.irreducible_of_swap hF (by
    rw [hs, ← sub_neg_eq_add, ← C_neg]
    exact irreducible_X_sub_C _)
  have e : F.map (algebraMap (RatFunc (ZMod 2))[X] Base) = f := by
    simp [F, f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
  rwa [e] at this

variable {L : Type*} [Field L] [Algebra Base L] {a : L}

theorem aeval_f (a : L) :
    aeval a f = a ^ 4 + algebraMap Base L s * a ^ 2 + algebraMap Base L t := by
  simp only [f, map_add, map_mul, map_pow, aeval_X, aeval_C]

/-- Step 1. The degree is 4, `a` is not separable, and `S = K(a²)` has degree 2. -/
theorem step1 [FiniteDimensional Base L] (ha : aeval a f = 0) (gen : Base⟮a⟯ = ⊤) :
    finrank Base L = 4 ∧ ¬ IsSeparable Base a ∧
    separableClosure Base L = Base⟮a ^ 2⟯ ∧ finrank Base Base⟮a ^ 2⟯ = 2 := by
  obtain ⟨hmin, hL, -⟩ := SharedRoots.finrank_eq_of_root f_irreducible f_monic ha gen
  rw [f_degree] at hL
  have two : (2 : Base[X]) = 0 := CharP.cast_eq_zero Base[X] 2
  have nsep : ¬ IsSeparable Base a := by
    have d : derivative f = 0 := by
      simp only [f, derivative_add, derivative_C_mul, derivative_X_pow, derivative_C, Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one, add_zero]
      linear_combination (2 * X ^ 3 + C s * X) * two
    rw [IsSeparable, hmin, Polynomial.Separable, d, isCoprime_zero_right]
    exact f_irreducible.not_isUnit
  -- `a²` is a root of `Y² + sY + t`, whose derivative is `s ≠ 0`.
  let g : Base[X] := X ^ 2 + C s * X + C t
  have gm : g.Monic := by unfold g; monicity!
  have gd : g.natDegree = 2 := by unfold g; compute_degree!
  have hg : aeval (a ^ 2) g = 0 := by
    rw [aeval_f] at ha
    simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination ha
  have hs0 : s ≠ 0 := fun h => s_not_sq 0 (by simpa using h)
  have gs : g.Separable := by
    have d : derivative g = C s := by
      simp only [g, derivative_add, derivative_C_mul, derivative_X_pow, derivative_X, derivative_C,
        Nat.cast_ofNat, map_ofNat, Nat.add_one_sub_one, pow_one, add_zero, mul_one]
      linear_combination X * two
    rw [Polynomial.Separable, d]
    exact ⟨0, C s⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hs0, C_1]⟩
  obtain ⟨d1, d2⟩ := SharedRoots.degrees gen two_pos two_pos hL gm gd hg
  have le : Base⟮a ^ 2⟯ ≤ separableClosure Base L :=
    adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr (gs.of_dvd (minpoly.dvd _ _ hg)))
  refine ⟨hL, nsep, (eq_of_le_of_finrank_le le ?_).symm, d1⟩
  -- `S ≠ L`, so `[L : S] ≥ 2`.
  have mul := finrank_mul_finrank Base (separableClosure Base L) L
  have pos : 0 < finrank (separableClosure Base L) L := finrank_pos
  have ne : finrank (separableClosure Base L) L ≠ 1 := fun h => nsep
    (mem_separableClosure_iff.mp (finrank_eq_one_iff_eq_top.mp h ▸ mem_top))
  rw [hL] at mul
  rw [d1]
  have : 2 ≤ finrank (separableClosure Base L) L := by omega
  nlinarith

/-! ### Step 2 -/

/-- The elements of `K(b)` are `u + vb` if `b² ∈ K`. -/
theorem normal_form {b : L} {β : Base} (hb : b ^ 2 = algebraMap Base L β) {x : L}
    (hx : x ∈ Base⟮b⟯) : ∃ u v : Base, x = algebraMap Base L u + algebraMap Base L v * b := by
  have hm : (X ^ 2 - C β : Base[X]).Monic := monic_X_pow_sub_C β two_ne_zero
  have h0 : aeval b (X ^ 2 - C β : Base[X]) = 0 := by simp [hb]
  have int : IsIntegral Base b := ⟨_, hm, h0⟩
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q, rfl⟩ := hx
  have deg : (q %ₘ (X ^ 2 - C β)).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt q hm (fun h => by
      simpa [natDegree_X_pow_sub_C] using congrArg natDegree h)
    rw [natDegree_X_pow_sub_C] at this; omega
  obtain ⟨v, u, e⟩ := exists_eq_X_add_C_of_natDegree_le_one deg
  refine ⟨u, v, ?_⟩
  change aeval b q = _
  rw [← aeval_modByMonic_eq_self_of_root h0, e]
  simp [add_comm]

/-- Step 2. No `b ∈ L` outside `K` has its square in `K`. -/
theorem no_root [FiniteDimensional Base L] (ha : aeval a f = 0) (gen : Base⟮a⟯ = ⊤)
    {b : L} (hb : b ∉ (⊥ : IntermediateField Base L)) (hb2 : b ^ 2 ∈ (⊥ : IntermediateField Base L)) :
    False := by
  obtain ⟨hmin, hL, -⟩ := SharedRoots.finrank_eq_of_root f_irreducible f_monic ha gen
  rw [f_degree] at hL
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap Base L).injective 2
  have two : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have inj := (algebraMap Base L).injective
  obtain ⟨β, hβ⟩ := mem_bot.mp hb2
  -- `K(b)` has degree 2 over `K`, and `a` has degree 2 over `K(b)`.
  have d1 : finrank Base Base⟮b⟯ = 2 := by
    have le : finrank Base Base⟮b⟯ ≤ 2 := (adjoin.finrank (.of_finite _ b)).trans_le
      ((natDegree_le_of_dvd (minpoly.dvd _ _ (by simp [hβ]))
        (monic_X_pow_sub_C β two_ne_zero).ne_zero).trans_eq (natDegree_X_pow_sub_C _))
    have pos : 0 < finrank Base Base⟮b⟯ := finrank_pos
    have ne : finrank Base Base⟮b⟯ ≠ 1 := fun h =>
      hb (adjoin_simple_eq_bot_iff.mp (finrank_eq_one_iff.mp h))
    omega
  have d2 : finrank Base⟮b⟯ L = 2 := by
    have := finrank_mul_finrank Base Base⟮b⟯ L
    rw [hL, d1] at this; omega
  let q := minpoly Base⟮b⟯ a
  have qm : q.Monic := minpoly.monic (.of_finite _ a)
  have qd : q.natDegree = 2 := by
    refine (adjoin.finrank (.of_finite _ a)).symm.trans (Eq.trans ?_ d2)
    rw [SharedRoots.adjoin_middle gen, IntermediateField.finrank_top']
  let s' : L := q.coeff 1
  let t' : L := q.coeff 0
  have rel : a ^ 2 + s' * a + t' = 0 := by
    have := minpoly.aeval Base⟮b⟯ a
    rw [aeval_eq_sum_range, show (minpoly Base⟮b⟯ a).natDegree = 2 from qd] at this
    have lead : (minpoly Base⟮b⟯ a).coeff 2 = 1 := by
      have := qm.coeff_natDegree
      rwa [qd] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, lead, OneMemClass.coe_one, one_mul, zero_add, pow_zero,
      pow_one, Algebra.smul_def, mul_one, IntermediateField.algebraMap_apply] at this
    linear_combination this
  -- The square of `u + vb` is `u² + v²b² ∈ K`.
  obtain ⟨u, v, hs'⟩ := normal_form hβ.symm (q.coeff 1).2
  obtain ⟨u', v', ht'⟩ := normal_form hβ.symm (q.coeff 0).2
  have sq (u v : Base) : (algebraMap Base L u + algebraMap Base L v * b) ^ 2 =
      algebraMap Base L (u ^ 2 + v ^ 2 * β) := by
    simp only [map_add, map_mul, map_pow, hβ]
    linear_combination algebraMap Base L u * algebraMap Base L v * b * two
  -- Squaring the relation gives a second polynomial over `K` of degree 4 with the root `a`.
  let h : Base[X] := X ^ 4 + C (u ^ 2 + v ^ 2 * β) * X ^ 2 + C (u' ^ 2 + v' ^ 2 * β)
  have hm : h.Monic := by unfold h; monicity!
  have hd : h.natDegree = 4 := by unfold h; compute_degree!
  have h0 : aeval a h = 0 := by
    simp only [h, map_add (aeval a), map_mul (aeval a), map_pow (aeval a), aeval_X, aeval_C]
    rw [← sq, ← sq, ← hs', ← ht']
    change a ^ 4 + s' ^ 2 * a ^ 2 + t' ^ 2 = 0
    linear_combination (a ^ 2 + s' * a + t') * rel -
      (a ^ 2 * (s' * a) + a ^ 2 * t' + s' * a * t') * two
  have hf : h = f := by
    refine eq_of_monic_of_dvd_of_natDegree_le f_monic hm (hmin ▸ minpoly.dvd _ _ h0) ?_
    rw [hd, f_degree]
  have es : u ^ 2 + v ^ 2 * β = s := by
    have := congrArg (fun q => q.coeff 2) hf
    rwa [(coeffs _ _).1, f, (coeffs _ _).1] at this
  have et : u' ^ 2 + v' ^ 2 * β = t := by
    have := congrArg (fun q => q.coeff 0) hf
    rwa [(coeffs _ _).2, f, (coeffs _ _).2] at this
  -- `K(b)` contains `√s ∉ K`, so `√t ∈ K + K√s`, against `t ∉ K²(s)`.
  have hv : v ≠ 0 := by
    rintro rfl
    exact s_not_sq u (by rw [← es]; ring)
  have two' : (2 : Base) = 0 := CharP.cast_eq_zero Base 2
  apply t_not (u' + v' / v * u) (v' / v)
  rw [← es, ← et]
  field_simp
  linear_combination -(u' * v * v' * u + v' ^ 2 * u ^ 2) * two'

/-- Step 2. `P = K`: among the iterated squares of an element of `P` outside `K` there is a last
one outside `K`. -/
theorem step2 [FiniteDimensional Base L] (ha : aeval a f = 0) (gen : Base⟮a⟯ = ⊤) {x : L}
    (hx : ∃ k : ℕ, x ^ 2 ^ k ∈ (⊥ : IntermediateField Base L)) :
    x ∈ (⊥ : IntermediateField Base L) := by
  classical
  by_contra hn
  obtain ⟨n, hk⟩ : ∃ n, Nat.find hx = n + 1 := Nat.exists_eq_succ_of_ne_zero fun e => hn (by
    simpa [e] using Nat.find_spec hx)
  have h := Nat.find_spec hx
  rw [hk, pow_succ, pow_mul] at h
  exact no_root ha gen (Nat.find_min hx (by omega)) h

/-- The remark: if `a` and `a'` are two different roots of `f`, then `a + a'` is a square root of
`s`. -/
theorem remark {a a' : L} (ha : aeval a f = 0) (ha' : aeval a' f = 0) (h : a ≠ a') :
    (a + a') ^ 2 = algebraMap Base L s := by
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap Base L).injective 2
  have two : (2 : L) = 0 := CharP.cast_eq_zero L 2
  rw [aeval_f] at ha ha'
  have hne : (a + a') ^ 2 ≠ 0 := pow_ne_zero 2 fun e => h (by linear_combination e - a' * two)
  refine mul_left_cancel₀ hne ?_
  linear_combination ha - ha' + (2 * a ^ 3 * a' + 3 * a ^ 2 * a' ^ 2 + 2 * a * a' ^ 3 + a' ^ 4
    - algebraMap Base L s * (a ^ 2 + a * a')) * two

/-- All that the witness says about each extension `L = K(a)` with `a⁴ + sa² + t = 0`. -/
theorem layers (L : Type*) [Field L] [Algebra Base L] (a : L)
    (h : a ^ 4 + algebraMap Base L s * a ^ 2 + algebraMap Base L t = 0) (gen : Base⟮a⟯ = ⊤) :
    FiniteDimensional Base L ∧ finrank Base L = 4 ∧ ¬ IsSeparable Base a ∧
    separableClosure Base L = Base⟮a ^ 2⟯ ∧ separableClosure Base L ≠ ⊤ ∧
    (∀ (Ω : Type*) [Field Ω] [Algebra Base Ω], (f.map (algebraMap Base Ω)).Splits →
      Nat.card (L →ₐ[Base] Ω) = 2) ∧
    perfectClosure Base L = ⊥ ∧ ¬ Algebra.IsSeparable (perfectClosure Base L) L := by
  have ha : aeval a f = 0 := (aeval_f a).trans h
  obtain ⟨hmin, -, fin⟩ := SharedRoots.finrank_eq_of_root f_irreducible f_monic ha gen
  obtain ⟨h4, nsep, hS, hS2⟩ := step1 ha gen
  have hP : perfectClosure Base L = ⊥ := eq_bot_iff.mpr fun x hx => by
    obtain ⟨k, hk⟩ := (mem_perfectClosure_iff_pow_mem 2).mp hx
    exact step2 ha gen ⟨k, mem_bot.mpr hk⟩
  refine ⟨fin, h4, nsep, hS, fun e => nsep (mem_separableClosure_iff.mp (e ▸ mem_top)),
    fun Ω _ _ hΩ => ?_, hP, fun sep => nsep ?_⟩
  · rw [((TwoLayers.twoLayers Base L 2).2.2.1 Ω {a} gen fun x hx => by
      rw [Set.mem_singleton_iff.mp hx, hmin]; exact hΩ).2, hS, hS2]
  · have : Algebra.IsSeparable Base (perfectClosure Base L) := by rw [hP]; infer_instance
    have : Algebra.IsSeparable Base L := .trans Base (perfectClosure Base L) L
    exact Algebra.IsSeparable.isSeparable Base a

/-- `fld.layers.false-below.witness`. The extension `L = K(a)` of `K = 𝔽₂(s, t)` with
`a⁴ + sa² + t = 0` exists. Each such `L` has degree 4, `a` is not separable, `S = K(a²)`, there are
two embeddings, and the field `P` of the elements with an iterated square in `K` is `K`. So `L` is
not separable over `P`, and the claim `fld.layers.false-below` is false. -/
theorem falseBelow :
    (∃ (L : Type) (_ : Field L) (_ : Algebra Base L) (a : L),
      a ^ 4 + algebraMap Base L s * a ^ 2 + algebraMap Base L t = 0 ∧ Base⟮a⟯ = ⊤) ∧
    (∀ (L : Type) [Field L] [Algebra Base L] (a : L),
      a ^ 4 + algebraMap Base L s * a ^ 2 + algebraMap Base L t = 0 → Base⟮a⟯ = ⊤ →
      finrank Base L = 4 ∧ ¬ IsSeparable Base a ∧ separableClosure Base L = Base⟮a ^ 2⟯ ∧
      (∀ (Ω : Type) [Field Ω] [Algebra Base Ω], (f.map (algebraMap Base Ω)).Splits →
        Nat.card (L →ₐ[Base] Ω) = 2) ∧
      (∀ x : L, (∃ k : ℕ, x ^ 2 ^ k ∈ (⊥ : IntermediateField Base L)) ↔
        x ∈ (⊥ : IntermediateField Base L)) ∧
      ¬ Algebra.IsSeparable (⊥ : IntermediateField Base L) L) ∧
    ¬ ∀ (p : ℕ) [Fact p.Prime] (K L : Type) [Field K] [Field L] [Algebra K L] [CharP K p]
      [FiniteDimensional K L] (P : IntermediateField K L),
      (∀ x : L, x ∈ P ↔ ∃ k : ℕ, x ^ p ^ k ∈ (⊥ : IntermediateField K L)) →
        Algebra.IsSeparable P L := by
  have ex : ∃ (L : Type) (_ : Field L) (_ : Algebra Base L) (a : L),
      a ^ 4 + algebraMap Base L s * a ^ 2 + algebraMap Base L t = 0 ∧ Base⟮a⟯ = ⊤ := by
    obtain ⟨L, _, _, a, ha, gen⟩ := SharedRoots.exists_root f_irreducible
    exact ⟨L, _, _, a, (aeval_f a).symm.trans ha, gen⟩
  have iff (L : Type) [Field L] [Algebra Base L] (a : L)
      (h : a ^ 4 + algebraMap Base L s * a ^ 2 + algebraMap Base L t = 0) (gen : Base⟮a⟯ = ⊤)
      (x : L) : (∃ k : ℕ, x ^ 2 ^ k ∈ (⊥ : IntermediateField Base L)) ↔
        x ∈ (⊥ : IntermediateField Base L) :=
    have := (layers.{0, 0} L a h gen).1
    ⟨step2 ((aeval_f a).trans h) gen, fun hx => ⟨0, by simpa using hx⟩⟩
  refine ⟨ex, fun L _ _ a h gen => ?_, fun claim => ?_⟩
  · obtain ⟨-, h4, nsep, hS, -, hΩ, hP, hn⟩ := layers.{0, 0} L a h gen
    exact ⟨h4, nsep, hS, hΩ, iff L a h gen, hP ▸ hn⟩
  · obtain ⟨L, _, _, a, h, gen⟩ := ex
    obtain ⟨fin, -, -, -, -, -, hP, hn⟩ := layers.{0, 0} L a h gen
    exact (hP ▸ hn) (claim 2 Base L ⊥ fun x => (iff L a h gen x).symm)

end Arche.Lessons.Next.N3Layers.FalseBelow
