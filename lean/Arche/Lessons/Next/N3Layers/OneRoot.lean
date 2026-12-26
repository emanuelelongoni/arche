import Arche.Lessons.Next.N3Layers.FirstOrder
import Arche.Lessons.Next.N3Layers.SharedPowers
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Derivations of an extension by one element

`L = K(a)` is given as a field `L` with `adjoin K {a} = ⊤`.
-/

open Module Polynomial IntermediateField

namespace Arche.Lessons.Next.N3Layers.OneRoot

open Arche.Lessons.MissingAlgebra.Descent.Jacobson

section General
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {a : L}

/-- Every element is a value `g(a)`. -/
theorem value (ha : K⟮a⟯ = ⊤) (b : L) : ∃ g : K[X], aeval a g = b := by
  have hb : b ∈ K⟮a⟯.toSubalgebra := ha ▸ mem_top
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a),
    Algebra.adjoin_singleton_eq_range_aeval] at hb
  exact hb

/-- A derivation over `K` is determined by its value at `a`. -/
theorem determined (ha : K⟮a⟯ = ⊤) {D E : Derivation K L L} (h : D a = E a) : D = E :=
  Derivation.ext fun b => by
    obtain ⟨g, rfl⟩ := value ha b
    rw [FirstOrder.der_value ((FirstOrder.isDer_iff (M := K) D).2 ⟨D, rfl⟩),
      FirstOrder.der_value ((FirstOrder.isDer_iff (M := K) E).2 ⟨E, rfl⟩), h]

omit [FiniteDimensional K L] in
/-- Step 1: if `g(a) = h(a)`, then `g = h + f u` and `g'(a) = h'(a)`, because `f' = 0`. -/
theorem well_defined (hf : derivative (minpoly K a) = 0) {g h : K[X]} (e : aeval a g = aeval a h) :
    aeval a (derivative g) = aeval a (derivative h) := by
  obtain ⟨u, hu⟩ := minpoly.dvd K a (show aeval a (g - h) = 0 by rw [map_sub, e, sub_self])
  rw [show g = h + minpoly K a * u by rw [← hu]; ring, map_add, derivative_mul, hf]
  simp

/-- Step 1: for `f' = 0` the rule `D(g(a)) = g'(a)` defines a derivation. -/
theorem exists_der (ha : K⟮a⟯ = ⊤) (hf : derivative (minpoly K a) = 0) :
    ∃ D : Derivation K L L, ∀ g : K[X], D (aeval a g) = aeval a (derivative g) := by
  choose s hs using value ha
  have key : ∀ g : K[X], aeval a (derivative (s (aeval a g))) = aeval a (derivative g) :=
    fun g => well_defined hf (hs _)
  let D₀ : L →ₗ[K] L :=
    { toFun := fun b => aeval a (derivative (s b))
      map_add' := fun b c => by
        obtain ⟨g, rfl⟩ := value ha b
        obtain ⟨h, rfl⟩ := value ha c
        rw [← map_add, key, key, key, map_add, map_add]
      map_smul' := fun c b => by
        obtain ⟨g, rfl⟩ := value ha b
        rw [← map_smul, key, key, derivative_smul, map_smul]; rfl }
  refine ⟨Derivation.mk' D₀ fun b c => ?_, key⟩
  obtain ⟨g, rfl⟩ := value ha b
  obtain ⟨h, rfl⟩ := value ha c
  change aeval a (derivative (s (aeval a g * aeval a h))) =
    aeval a g • aeval a (derivative (s (aeval a h))) + aeval a h • aeval a (derivative (s (aeval a g)))
  rw [← map_mul, key, key, key, derivative_mul, map_add, map_mul, map_mul]
  simp only [smul_eq_mul]
  ring

/-- Step 1, part (a). -/
theorem step1 (ha : K⟮a⟯ = ⊤) :
    ((∃ D : Derivation K L L, D ≠ 0) ↔ derivative (minpoly K a) = 0) ∧
    (derivative (minpoly K a) = 0 → ∃! D : Derivation K L L, D a = 1) := by
  have hex : derivative (minpoly K a) = 0 → ∃! D : Derivation K L L, D a = 1 := fun hf => by
    obtain ⟨D, hD⟩ := exists_der ha hf
    have h1 : D a = 1 := by simpa using hD X
    exact ⟨D, h1, fun E hE => determined ha (hE.trans h1.symm)⟩
  refine ⟨⟨?_, fun hf => ?_⟩, hex⟩
  · rintro ⟨D, hD⟩
    by_contra hf
    -- `f` is irreducible and does not divide `f'`, so `a` is a simple root
    have hsep : IsSeparable K a :=
      (separable_iff_derivative_ne_zero (minpoly.irreducible (IsIntegral.of_finite K a))).2 hf
    exact hD (determined ha (FirstOrder.partB hsep
      ((FirstOrder.isDer_iff (M := K) D).2 ⟨D, rfl⟩)))
  · obtain ⟨D, hD, -⟩ := hex hf
    exact ⟨D, fun h => one_ne_zero (hD.symm.trans (by rw [h]; rfl))⟩

variable (p : ℕ) [hp : Fact p.Prime] [CharP L p]

/-- Step 2: `[K(a) : K(a^p)] ≥ p`. All exponents in `f` are divisible by `p`, so `deg f = p m`, and
`a^p` is a root of a polynomial of degree `m`. -/
theorem degree_ge (ha : K⟮a⟯ = ⊤) (hf : derivative (minpoly K a) = 0) :
    p ≤ finrank K⟮a ^ p⟯ L := by
  have : CharP K p := (RingHom.charP_iff _ (algebraMap K L).injective p).2 inferInstance
  have hint := IsIntegral.of_finite K a
  let g := contract p (minpoly K a)
  have he : expand K p g = minpoly K a := expand_contract p hf hp.out.ne_zero
  have hdeg : g.natDegree * p = finrank K L := by
    rw [← natDegree_expand, he, ← adjoin.finrank hint, ha, IntermediateField.finrank_top']
  have hroot : aeval (a ^ p) g = 0 := by rw [← expand_aeval, he, minpoly.aeval]
  have hg0 : g ≠ 0 := by
    rintro h
    rw [h, map_zero] at he
    exact minpoly.ne_zero hint he.symm
  have hle : finrank K K⟮a ^ p⟯ ≤ g.natDegree := by
    rw [adjoin.finrank (IsIntegral.of_finite K _)]
    exact natDegree_le_of_dvd (minpoly.dvd _ _ hroot) hg0
  have hmul := finrank_mul_finrank K K⟮a ^ p⟯ L
  have hpos : 0 < finrank K K⟮a ^ p⟯ := finrank_pos
  rw [← hdeg] at hmul
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  rw [hmul]
  exact Nat.mul_le_mul_right p hle

/-- Step 2, part (b): the elements with `D(b) = 0` form the field `K(a^p)`. -/
theorem step2 (ha : K⟮a⟯ = ⊤) (hf : derivative (minpoly K a) = 0) {D : Derivation K L L}
    (hD : D a = 1) (b : L) : D b = 0 ↔ b ∈ K⟮a ^ p⟯ := by
  let E := K⟮a ^ p⟯
  -- `D` vanishes on `K(a^p)`
  have hE : ∀ z ∈ E, D z = 0 := by
    have : E ≤ constants {D} := adjoin_simple_le_iff.2 (by
      rintro _ rfl
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul])
    exact fun z hz => this hz D rfl
  refine ⟨fun hb => ?_, hE b⟩
  have hD' : FirstOrder.IsDer E D := ⟨⟨map_add D, fun c x => by
      rw [Algebra.smul_def, Derivation.leibniz, Algebra.smul_def]
      change (c : L) • D x + x • D (c : L) = _
      rw [hE _ c.2, smul_zero, add_zero]; rfl⟩, fun x y => by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring⟩
  have haE : E⟮a⟯ = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have : K⟮a⟯ ≤ E⟮a⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self E a)
    exact this (ha ▸ mem_top)
  have hint : IsIntegral E a := IsIntegral.of_finite E a
  have hge : p ≤ (minpoly E a).natDegree := by
    rw [← adjoin.finrank hint, haE, IntermediateField.finrank_top']
    exact degree_ge p ha hf
  -- `a` is a root of `X^p - a^p`, so `b = ∑ c_i a^i` with `i < p`
  let P : E[X] := X ^ p - C ⟨a ^ p, mem_adjoin_simple_self K _⟩
  have hP : aeval a P = 0 := by
    simp [P]
  have hPm : P.Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have hPd : P.natDegree = p := natDegree_X_pow_sub_C _
  obtain ⟨g₀, hg₀⟩ := value haE b
  let g := g₀ %ₘ P
  have hg : aeval a g = b := by
    rw [← hg₀]
    conv_rhs => rw [← modByMonic_add_div g₀ P]
    simp [hP, g]
  have hgd : g.natDegree < p := by
    have := natDegree_modByMonic_lt g₀ hPm (fun h => by
      rw [h, natDegree_one] at hPd; exact hp.out.ne_zero hPd.symm)
    rwa [hPd] at this
  -- `D(b) = ∑ i c_i a^{i-1}` is `0` only if all `i c_i` are `0`
  have h0 : aeval a (derivative g) = 0 := by
    have := FirstOrder.der_value hD' a g
    rw [hg, hb, hD, mul_one] at this
    exact this.symm
  have hg' : derivative g = 0 := by
    by_contra hne
    have h1 := natDegree_le_of_dvd (minpoly.dvd _ _ h0) hne
    have h2 := natDegree_derivative_le g
    have := hp.out.pos
    omega
  have : CharP E p := (RingHom.charP_iff _ (algebraMap E L).injective p).2 inferInstance
  have hc : ∀ i, i ≠ 0 → g.coeff i = 0 := fun i hi => by
    by_contra hne
    have h1 := (Arche.Multiple.vanish p).1 hg' i hne
    have h2 := le_natDegree_of_ne_zero hne
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h1) (by omega)
  have hC : g = C (g.coeff 0) := by
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [hc i hi, coeff_C, ite_eq_right hi]
  rw [← hg, hC, aeval_C]
  exact (g.coeff 0).2

end General

section Example
/-- `t` in `𝔽_2(t)`. -/
noncomputable abbrev t : RatFunc (ZMod 2) := RatFunc.X

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `X^n - t` is irreducible over `k(t)`, by Eisenstein's criterion for the prime element `t`. -/
theorem irreducible_root (k : Type*) [Field k] {n : ℕ} (hn : n ≠ 0) :
    Irreducible (X ^ n - C (RatFunc.X : RatFunc k)) := by
  let q : k[X][X] := X ^ n - C X
  have hm : q.Monic := monic_X_pow_sub_C _ hn
  have hq : q.map (algebraMap k[X] (RatFunc k)) = X ^ n - C (RatFunc.X : RatFunc k) := by
    simp [q]
  rw [← hq, ← hm.irreducible_iff_irreducible_map_fraction_map]
  have hP : (Ideal.span {(X : k[X])}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [hm.leadingCoeff]
    exact fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  · intro i hi
    rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hn)] at hi
    have hi' : i ≠ n := by rintro rfl; exact lt_irrefl _ hi
    rcases eq_or_ne i 0 with rfl | h0
    · simp [q, coeff_X_pow, hn.symm]
    · simp [q, coeff_X_pow, hi', coeff_C, h0]
  · rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hn)]
    exact_mod_cast Nat.pos_of_ne_zero hn
  · have : q.coeff 0 = -X := by simp [q, coeff_X_pow, hn.symm]
    rw [this, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    have h1 := natDegree_le_of_dvd h (neg_ne_zero.2 X_ne_zero)
    simp at h1

/-- An extension generated by one integral element is finite. -/
theorem finite_of_root {K L : Type*} [Field K] [Field L] [Algebra K L] {a : L} (h : IsIntegral K a)
    (ha : K⟮a⟯ = ⊤) : FiniteDimensional K L := by
  have h1 : FiniteDimensional K K⟮a⟯ := adjoin.finiteDimensional h
  rw [ha] at h1
  exact (topEquiv (F := K) (E := L)).toLinearEquiv.finiteDimensional

/-- Step 3, part (c), over any field `K` of characteristic `2` over which `X^4 - t` is irreducible. -/
theorem step3 {K L : Type*} [Field K] [Field L] [Algebra K L] (h2 : (2 : K) = 0) {t : K}
    (hi : Irreducible (X ^ 4 - C t)) {a : L} (h4 : a ^ 4 = algebraMap K L t) (ha : K⟮a⟯ = ⊤) :
    derivative (minpoly K a) = 0 ∧ (∃! D : Derivation K L L, D a = 1) ∧
    ∀ D : Derivation K L L, D a = 1 → D (1 + a + a ^ 2 + a ^ 3) = 1 + a ^ 2 := by
  have hm : (X ^ 4 - C t).Monic := monic_X_pow_sub_C _ (by norm_num)
  have h0 : aeval a (X ^ 4 - C t) = 0 := by simp [h4]
  have : FiniteDimensional K L := finite_of_root ⟨_, hm, h0⟩ ha
  have hmin : minpoly K a = X ^ 4 - C t := (minpoly.eq_of_irreducible_of_monic hi h0 hm).symm
  have hf : derivative (minpoly K a) = 0 := by
    have h4 : ((4 : ℕ) : K) = 0 := by push_cast; linear_combination 2 * h2
    rw [hmin, derivative_sub, derivative_X_pow, derivative_C, h4]
    simp
  refine ⟨hf, (step1 ha).2 hf, fun D hD => ?_⟩
  have hL : (2 : L) = 0 := by rw [← map_ofNat (algebraMap K L) 2, h2, map_zero]
  have h1 : D 1 = 0 := D.map_one_eq_zero
  simp only [map_add, h1, hD, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  push_cast
  linear_combination (a + a ^ 2) * hL

theorem two_zero : (2 : RatFunc (ZMod 2)) = 0 := by
  have h : (algebraMap (ZMod 2) (RatFunc (ZMod 2))) 2 = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  rwa [map_ofNat] at h

end Example

/-- `x.fld.layers.derivations-of-one-root.solution`. Let `L = K(a)` be finite of degree greater than
`1` in characteristic `p`, with the minimal polynomial `f` of `a`. (a) There is a derivation
`D ≠ 0` over `K` exactly if `f' = 0`, and then exactly one with `D(a) = 1`. (b) It vanishes exactly on
`K(a^p)`. (c) For `K = 𝔽₂(t)` and `a⁴ = t` such a `D` exists, and `D(1 + a + a² + a³) = 1 + a²`. -/
theorem one_root :
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (p : ℕ)
      [Fact p.Prime] [CharP L p] (a : L), K⟮a⟯ = ⊤ → 1 < finrank K L →
        ((∃ D : Derivation K L L, D ≠ 0) ↔ derivative (minpoly K a) = 0) ∧
        (derivative (minpoly K a) = 0 → (∃! D : Derivation K L L, D a = 1) ∧
          ∀ D : Derivation K L L, D a = 1 → ∀ b, D b = 0 ↔ b ∈ K⟮a ^ p⟯)) ∧
    ∀ (L : Type*) [Field L] [Algebra (RatFunc (ZMod 2)) L] (a : L), a ^ 4 = algebraMap _ L t →
      (RatFunc (ZMod 2))⟮a⟯ = ⊤ →
        derivative (minpoly (RatFunc (ZMod 2)) a) = 0 ∧
        (∃! D : Derivation (RatFunc (ZMod 2)) L L, D a = 1) ∧
        ∀ D : Derivation (RatFunc (ZMod 2)) L L, D a = 1 →
          D (1 + a + a ^ 2 + a ^ 3) = 1 + a ^ 2 :=
  ⟨fun K L _ _ _ _ p _ _ a ha _ => ⟨(step1 ha).1, fun hf => ⟨(step1 ha).2 hf,
    fun _ hD b => step2 p ha hf hD b⟩⟩, fun _ _ _ _ h4 ha => 
    step3 two_zero (irreducible_root _ (by norm_num)) h4 ha⟩

end Arche.Lessons.Next.N3Layers.OneRoot
