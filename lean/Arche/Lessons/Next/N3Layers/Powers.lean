import Arche.Lessons.Next.N3Layers.SharedLinear
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Six roots, three roots, two roots

Certifies `fld.layers.eg-powers` and `fld.layers.false-p-fold.witness`. `F(t)` is `RatFunc F`.
-/

namespace Arche.Lessons.Next.N3Layers.Powers

open Polynomial SharedLinear

universe u v w

section Count

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- A separable polynomial has as many different roots as its degree says. -/
theorem hasRoots_of_separable {f : K[X]} (hf : f.Separable) :
    HasRoots.{u, v} f f.natDegree 1 := by
  intro L _ _ hs
  refine ⟨?_, fun a ha => ?_⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hf hs
  · refine le_antisymm (rootMultiplicity_le_one_of_separable hf.map a) ?_
    exact (rootMultiplicity_pos (Polynomial.map_ne_zero hf.ne_zero)).mpr
      (by rw [IsRoot, eval_map_algebraMap]; exact (mem_rootSet.mp ha).2)

/-- If `f = hᵉ` over `L` with `h` separable, then `f` has `deg h` different roots, each `e` times. -/
theorem count_of_power {f : K[X]} {h : L[X]} {e : ℕ} (he : e ≠ 0) (hh : h.Separable)
    (e1 : f.map (algebraMap K L) = h ^ e) (hs : (f.map (algebraMap K L)).Splits) :
    (f.rootSet L).ncard = h.natDegree ∧
      ∀ a ∈ f.rootSet L, (f.map (algebraMap K L)).rootMultiplicity a = e := by
  have h0 : h ^ e ≠ 0 := pow_ne_zero _ hh.ne_zero
  have f0 : f ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← e1, Polynomial.map_zero])
  have hs' : (h.map (algebraMap L L)).Splits := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
    exact hs.of_dvd (e1 ▸ h0) (e1 ▸ dvd_pow_self h he)
  have sets : f.rootSet L = h.rootSet L := by
    ext a
    rw [mem_rootSet, mem_rootSet, and_iff_right f0, and_iff_right hh.ne_zero, ← eval_map_algebraMap,
      e1, eval_pow, pow_eq_zero_iff he, coe_aeval_eq_eval]
  obtain ⟨h1, h2⟩ := hasRoots_of_separable.{v, v} hh L hs'
  refine ⟨by rw [sets, h1], fun a ha => ?_⟩
  have := h2 a (sets ▸ ha)
  rw [Algebra.algebraMap_self, Polynomial.map_id] at this
  classical
  rw [e1, ← count_roots, roots_pow, Multiset.count_nsmul, count_roots, this, mul_one]

end Count

section Family

variable {F : Type u} [Field F]

/-- The derivative of `X⁶ - t` is not `0`, so there are six different roots. -/
theorem six (h6 : (6 : F) ≠ 0) :
    derivative (X ^ 6 - C t : (RatFunc F)[X]) = C 6 * X ^ 5 ∧
      derivative (X ^ 6 - C t : (RatFunc F)[X]) ≠ 0 ∧
      HasRoots.{u, v} (X ^ 6 - C t : (RatFunc F)[X]) 6 1 := by
  have hd : derivative (X ^ 6 - C t : (RatFunc F)[X]) = C 6 * X ^ 5 := by
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    norm_num
  have h6' : (6 : RatFunc F) ≠ 0 := by
    have := (map_ne_zero (algebraMap F (RatFunc F))).mpr h6
    rwa [map_ofNat] at this
  have hn : derivative (X ^ 6 - C t : (RatFunc F)[X]) ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (C_ne_zero.mpr h6') (pow_ne_zero _ X_ne_zero)
  refine ⟨hd, hn, ?_⟩
  have h := hasRoots_of_separable.{u, v}
    ((separable_iff_derivative_ne_zero (irreducible_pow_sub (F := F) (n := 6) (by norm_num))).mpr hn)
  rwa [natDegree_X_pow_sub_C] at h

/-- In characteristic `p` let `c^(pᵈ) = t`. Then `X^(m pᵈ) - t = (X^m - c)^(pᵈ)`. -/
theorem factor (p : ℕ) [Fact p.Prime] [CharP F p] (m d : ℕ) {L : Type v} [Field L]
    [Algebra (RatFunc F) L] {c : L} (hc : c ^ p ^ d = algebraMap (RatFunc F) L t) :
    (X ^ (m * p ^ d) - C t : (RatFunc F)[X]).map (algebraMap (RatFunc F) L) =
      (X ^ m - C c) ^ p ^ d := by
  have : CharP (RatFunc F) p := charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc F) L).injective p
  rw [sub_pow_char_pow, ← C_pow, hc, ← pow_mul]
  simp

/-- If `m` is not divisible by `p`, then `X^m - c` has `m` different roots, and each is a root of
`X^(m pᵈ) - t` that is repeated `pᵈ` times. -/
theorem hasRoots_binomial (p : ℕ) [Fact p.Prime] [CharP F p] {m : ℕ} (hm : ¬ p ∣ m) (d : ℕ) :
    HasRoots.{u, v} (X ^ (m * p ^ d) - C t : (RatFunc F)[X]) m (p ^ d) := by
  intro L _ _ hs
  have hp := (Fact.out : p.Prime)
  have m0 : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero p)
  have q0 : 0 < p ^ d := pow_pos hp.pos d
  have : CharP (RatFunc F) p := charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc F) L).injective p
  -- a root gives an element `c`
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
    rw [degree_map]
    exact (irreducible_pow_sub (F := F) (Nat.mul_pos m0 q0)).degree_pos.ne')
  have hc : (x ^ m) ^ p ^ d = algebraMap (RatFunc F) L t := by
    simpa [sub_eq_zero, ← pow_mul] using hx
  have c0 : x ^ m ≠ 0 := by
    intro h
    rw [h, zero_pow q0.ne'] at hc
    exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero hc.symm
  have hsep : (X ^ m - C (x ^ m) : L[X]).Separable :=
    separable_X_pow_sub_C _ (by rwa [Ne, CharP.cast_eq_zero_iff L p]) c0
  have h := count_of_power q0.ne' hsep (factor p m d hc) hs
  rwa [natDegree_X_pow_sub_C] at h

end Family

/-- An irreducible polynomial of degree `6`: the number of roots times a power of `p` is `6`, so it
is not five, four or one. -/
theorem degree_six {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {f : K[X]}
    (hi : Irreducible f) (hn : f.natDegree = 6) (hs : (f.map (algebraMap K L)).Splits) :
    (CharZero K → (f.rootSet L).ncard = 6) ∧
      (∀ p : ℕ, p.Prime → CharP K p → ∃ d, (f.rootSet L).ncard * p ^ d = 6) ∧
      (f.rootSet L).ncard ≠ 5 ∧ (f.rootSet L).ncard ≠ 4 ∧ (f.rootSet L).ncard ≠ 1 := by
  obtain ⟨e, -, -, ⟨hd, hr⟩, h0, h⟩ := Multiplicity.equal_multiplicity hi hs
  rw [hn] at hd hr
  have zero (hz : CharZero K) : (f.rootSet L).ncard = 6 := by rw [hr, h0 hz]
  have pos : ∀ p : ℕ, p.Prime → CharP K p → ∃ d, (f.rootSet L).ncard * p ^ d = 6 := by
    intro p hp hc
    obtain ⟨d, -, rfl⟩ := h p hp hc
    exact ⟨d, by rw [hr, Nat.div_mul_cancel hd]⟩
  refine ⟨zero, pos, ?_⟩
  obtain ⟨p, hc⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · obtain ⟨d, hd⟩ := pos p hp hc
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hd
    · omega
    · omega
    · -- `6` is not a power of a prime number
      rw [one_mul] at hd
      have h2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow (hd ▸ (by norm_num : 2 ∣ 6)))
      have h3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.prime_three.dvd_of_dvd_pow (hd ▸ (by norm_num : 3 ∣ 6)))
      omega
  · have := zero (CharP.charP_to_charZero K)
    omega

section Nine

local instance : CharP (RatFunc (ZMod 3)) 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) (RatFunc (ZMod 3))).injective 3

theorem three : (3 : RatFunc (ZMod 3)) = 0 := by exact_mod_cast CharP.cast_eq_zero (RatFunc (ZMod 3)) 3

theorem nine : (9 : RatFunc (ZMod 3)) = 0 := by
  rw [show (9 : RatFunc (ZMod 3)) = 3 * 3 by norm_num, three, zero_mul]

theorem derivative_first : derivative (X ^ 9 - C t : (RatFunc (ZMod 3))[X]) = 0 := by
  rw [derivative_sub, derivative_X_pow, derivative_C]
  simp [nine]

theorem derivative_second :
    derivative (X ^ 9 + C t * X ^ 3 + C t : (RatFunc (ZMod 3))[X]) = 0 := by
  simp only [derivative_add, derivative_C_mul, derivative_X_pow, derivative_C]
  simp [nine, three]

/-- `f₂ = g(X³)` for `g = Y³ + tY + t`, and `g' = t` is not `0`. So `g` is separable, and `f₂` has
three different roots, each three times. -/
theorem second :
    expand (RatFunc (ZMod 3)) 3 (X ^ 3 + C t * X + C t) = X ^ 9 + C t * X ^ 3 + C t ∧
    derivative (X ^ 3 + C t * X + C t : (RatFunc (ZMod 3))[X]) = C t ∧
    (X ^ 3 + C t * X + C t : (RatFunc (ZMod 3))[X]).Separable ∧
    HasRoots.{0, v} (X ^ 9 + C t * X ^ 3 + C t : (RatFunc (ZMod 3))[X]) 3 3 := by
  have he : expand (RatFunc (ZMod 3)) 3 (X ^ 3 + C t * X + C t) = X ^ 9 + C t * X ^ 3 + C t := by
    simp only [map_add, map_mul, map_pow, expand_X, expand_C, ← pow_mul]
  have hd : derivative (X ^ 3 + C t * X + C t : (RatFunc (ZMod 3))[X]) = C t := by
    simp only [derivative_add, derivative_C_mul, derivative_X_pow, derivative_C, derivative_X]
    simp [three]
  have hs : (X ^ 3 + C t * X + C t : (RatFunc (ZMod 3))[X]).Separable := by
    rw [separable_def, hd]
    exact ⟨0, C t⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, C_1]⟩
  refine ⟨he, hd, hs, fun L _ _ hsp => ?_⟩
  obtain ⟨hi, hn⟩ := irreducible_trinomial (F := ZMod 3) (n := 9) (k := 3) (by norm_num) (by norm_num)
  have he' : expand (RatFunc (ZMod 3)) (3 ^ 1) (X ^ 3 + C t * X + C t) =
      X ^ 9 + C t * X ^ 3 + C t := he
  have mult : ∀ a ∈ (X ^ 9 + C t * X ^ 3 + C t : (RatFunc (ZMod 3))[X]).rootSet L,
      ((X ^ 9 + C t * X ^ 3 + C t : (RatFunc (ZMod 3))[X]).map (algebraMap _ L)).rootMultiplicity a
        = 3 := fun a ha =>
    Arche.Multiple.exactOrder 3 hi he' ((Arche.Multiple.maximal 3 hi he').2.mp hs) a
      (mem_rootSet.mp ha).2
  have := Multiplicity.count hsp mult
  exact ⟨by omega, mult⟩

end Nine

/-- `fld.layers.eg-powers`. First the polynomial `X⁶ - t` over `F(t)`: it is irreducible for every
field `F`; for `F = ℚ` and `F = 𝔽ₚ` with `p ≥ 5` the derivative `6X⁵` is not `0` and there are six
simple roots; over `𝔽₂(t)` it is `(X³ - c)²` with `c² = t`, with three roots, each twice; over
`𝔽₃(t)` it is `(X² - c)³` with `c³ = t`, with two roots, each three times. Then the sentence on all
irreducible polynomials of degree `6`. Last the polynomials `X⁹ - t` and `X⁹ + tX³ + t` over
`𝔽₃(t)`. -/
theorem eg_powers :
    (∀ (F : Type w) [Field F], Irreducible (X ^ 6 - C t : (RatFunc F)[X])) ∧
    (derivative (X ^ 6 - C t : (RatFunc ℚ)[X]) = C 6 * X ^ 5 ∧
      derivative (X ^ 6 - C t : (RatFunc ℚ)[X]) ≠ 0 ∧
      HasRoots.{0, v} (X ^ 6 - C t : (RatFunc ℚ)[X]) 6 1) ∧
    (∀ p : ℕ, ∀ _ : Fact p.Prime, 5 ≤ p →
      derivative (X ^ 6 - C (t (F := ZMod p)) : (RatFunc (ZMod p))[X]) = C 6 * X ^ 5 ∧
      derivative (X ^ 6 - C (t (F := ZMod p)) : (RatFunc (ZMod p))[X]) ≠ 0 ∧
      HasRoots.{0, v} (X ^ 6 - C (t (F := ZMod p)) : (RatFunc (ZMod p))[X]) 6 1) ∧
    ((∀ (L : Type v) [Field L] [Algebra (RatFunc (ZMod 2)) L] (c : L),
        c ^ 2 = algebraMap (RatFunc (ZMod 2)) L t →
        (X ^ 6 - C t : (RatFunc (ZMod 2))[X]).map (algebraMap _ L) = (X ^ 3 - C c) ^ 2) ∧
      HasRoots.{0, v} (X ^ 6 - C t : (RatFunc (ZMod 2))[X]) 3 2) ∧
    ((∀ (L : Type v) [Field L] [Algebra (RatFunc (ZMod 3)) L] (c : L),
        c ^ 3 = algebraMap (RatFunc (ZMod 3)) L t →
        (X ^ 6 - C t : (RatFunc (ZMod 3))[X]).map (algebraMap _ L) = (X ^ 2 - C c) ^ 3) ∧
      HasRoots.{0, v} (X ^ 6 - C t : (RatFunc (ZMod 3))[X]) 2 3) ∧
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (f : K[X]), Irreducible f →
      f.natDegree = 6 → (f.map (algebraMap K L)).Splits →
      (CharZero K → (f.rootSet L).ncard = 6) ∧
      (∀ p : ℕ, p.Prime → CharP K p → ∃ d, (f.rootSet L).ncard * p ^ d = 6) ∧
      (f.rootSet L).ncard ≠ 5 ∧ (f.rootSet L).ncard ≠ 4 ∧ (f.rootSet L).ncard ≠ 1) ∧
    (Irreducible (X ^ 9 - C t : (RatFunc (ZMod 3))[X]) ∧
      derivative (X ^ 9 - C t : (RatFunc (ZMod 3))[X]) = 0 ∧
      (∀ (L : Type v) [Field L] [Algebra (RatFunc (ZMod 3)) L] (c : L),
        c ^ 9 = algebraMap (RatFunc (ZMod 3)) L t →
        (X ^ 9 - C t : (RatFunc (ZMod 3))[X]).map (algebraMap _ L) = (X - C c) ^ 9) ∧
      HasRoots.{0, v} (X ^ 9 - C t : (RatFunc (ZMod 3))[X]) 1 9) ∧
    (Irreducible (X ^ 9 + C t * X ^ 3 + C t : (RatFunc (ZMod 3))[X]) ∧
      derivative (X ^ 9 + C t * X ^ 3 + C t : (RatFunc (ZMod 3))[X]) = 0 ∧
      expand (RatFunc (ZMod 3)) 3 (X ^ 3 + C t * X + C t) = X ^ 9 + C t * X ^ 3 + C t ∧
      derivative (X ^ 3 + C t * X + C t : (RatFunc (ZMod 3))[X]) = C t ∧
      (X ^ 3 + C t * X + C t : (RatFunc (ZMod 3))[X]).Separable ∧
      HasRoots.{0, v} (X ^ 9 + C t * X ^ 3 + C t : (RatFunc (ZMod 3))[X]) 3 3) := by
  refine ⟨fun F _ => irreducible_pow_sub (by norm_num), six (by norm_num), fun p hp h5 => six ?_,
    ⟨fun L _ _ c hc => factor 2 3 1 (by simpa using hc),
      hasRoots_binomial (F := ZMod 2) 2 (m := 3) (by norm_num) 1⟩,
    ⟨fun L _ _ c hc => factor 3 2 1 (by simpa using hc),
      hasRoots_binomial (F := ZMod 3) 3 (m := 2) (by norm_num) 1⟩,
    fun K L _ _ _ f hi hn hs => degree_six hi hn hs,
    ⟨irreducible_pow_sub (by norm_num), derivative_first, fun L _ _ c hc => ?_,
      hasRoots_binomial (F := ZMod 3) 3 (m := 1) (by norm_num) 2⟩,
    (irreducible_trinomial (by norm_num) (by norm_num)).1, derivative_second, second⟩
  · -- `p` does not divide `6`
    intro h
    have h6 : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h6
    have hp := hp.out
    interval_cases p
    · omega
    · exact absurd hp (by norm_num)
  · have := factor (F := ZMod 3) 3 1 2 (L := L) (c := c) (by simpa using hc)
    rw [pow_one] at this
    exact this

/-- What the argument gives: if `f' = 0` in characteristic `p`, then `f = g(X^p)`, and a simple root
`a^p` of `g` gives a root `a` of `f` of multiplicity `p`. -/
theorem argument {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {f : K[X]}
    (hf : derivative f = 0) :
    ∃ g : K[X], f = expand K p g ∧ ∀ (L : Type v) [Field L] [Algebra K L] (a : L),
      (g.map (algebraMap K L)).rootMultiplicity (a ^ p) = 1 →
      (f.map (algebraMap K L)).rootMultiplicity a = p := by
  refine ⟨contract p f, (expand_contract p hf (Fact.out : p.Prime).ne_zero).symm, fun L _ _ a h => ?_⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  conv_lhs => rw [← expand_contract p hf (Fact.out : p.Prime).ne_zero]
  rw [map_expand, rootMultiplicity_expand, h, mul_one]

/-- `fld.layers.false-p-fold.witness`. The polynomial `X⁹ - t` over `𝔽₃(t)` is irreducible with the
derivative `0`. It is `(X - c)⁹` with `c⁹ = t`, and its root has the multiplicity `9`, so the claim
is false. The argument gives `f = g(X³)`, and a simple root of `g` gives a root of `f` that is
repeated three times. Here `g = X³ - t`, and `g' = 0` again. -/
theorem false_p_fold :
    (Irreducible (X ^ 9 - C t : (RatFunc (ZMod 3))[X]) ∧
      derivative (X ^ 9 - C t : (RatFunc (ZMod 3))[X]) = 0 ∧
      (∀ (L : Type v) [Field L] [Algebra (RatFunc (ZMod 3)) L] (c : L),
        c ^ 9 = algebraMap (RatFunc (ZMod 3)) L t →
        (X ^ 9 - C t : (RatFunc (ZMod 3))[X]).map (algebraMap _ L) = (X - C c) ^ 9) ∧
      HasRoots.{0, v} (X ^ 9 - C t : (RatFunc (ZMod 3))[X]) 1 9) ∧
    (∀ (K : Type u) [Field K] [CharP K 3] (f : K[X]), derivative f = 0 →
      ∃ g : K[X], f = expand K 3 g ∧ ∀ (L : Type v) [Field L] [Algebra K L] (a : L),
        (g.map (algebraMap K L)).rootMultiplicity (a ^ 3) = 1 →
        (f.map (algebraMap K L)).rootMultiplicity a = 3) ∧
    (X ^ 9 - C t : (RatFunc (ZMod 3))[X]) = expand (RatFunc (ZMod 3)) 3 (X ^ 3 - C t) ∧
    derivative (X ^ 3 - C t : (RatFunc (ZMod 3))[X]) = 0 ∧
    ¬ ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (f : K[X]), Irreducible f →
      derivative f = 0 → ∀ a ∈ f.rootSet f.SplittingField,
        (f.map (algebraMap K f.SplittingField)).rootMultiplicity a = p := by
  have ex := eg_powers.{0, v, 0}.2.2.2.2.2.2.1
  refine ⟨ex, fun K _ _ f hf => argument 3 hf, ?_, ?_, fun claim => ?_⟩
  · simp only [map_sub, map_pow, expand_X, expand_C, ← pow_mul]
  · rw [derivative_sub, derivative_X_pow, derivative_C]
    simp [three]
  · have : CharP (RatFunc (ZMod 3)) 3 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 3) (RatFunc (ZMod 3))).injective 3
    have h := eg_powers.{0, 0, 0}.2.2.2.2.2.2.1.2.2.2 _
      (SplittingField.splits (X ^ 9 - C t : (RatFunc (ZMod 3))[X]))
    obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (h.1.trans_ne one_ne_zero)
    have h3 := claim _ 3 _ ex.1 ex.2.1 a ha
    rw [h.2 a ha] at h3
    omega

end Arche.Lessons.Next.N3Layers.Powers
