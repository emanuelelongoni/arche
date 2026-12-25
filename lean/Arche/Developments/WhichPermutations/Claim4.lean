import Arche.Lessons.First.W7Symmetry.HowMany
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

set_option autoImplicit false

namespace Arche.Developments.WhichPermutations.Claim4

/-!
Certificate for the claim `m4` of `dev.fld.symmetry.relations.which-permutations`, stated in the
problem "A pentagon that becomes a star".

`ℚ⟮ζ⟯` is the field `ℚ(ζ)` of complex numbers, and `gen` is `ζ` as an element of it.
-/

open Polynomial IntermediateField Arche.Lessons.First

/-- The fifth of a turn. -/
noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

/-- The number `ζ` as an element of `ℚ(ζ)`. -/
noncomputable def gen : ℚ⟮ζ⟯ := AdjoinSimple.gen ℚ ζ

/-- The quotient of `x` and `y` is `z` or `z⁻¹`. For fifth roots of unity and `z = ζ` this says that
they are neighbours. -/
def QuotientIs {F : Type*} [Field F] (z x y : F) : Prop := x / y = z ∨ x / y = z⁻¹

/-- `ζ` is a primitive fifth root of unity. -/
theorem primitive : IsPrimitiveRoot ζ 5 := by
  simpa [ζ] using Complex.isPrimitiveRoot_exp 5 (by norm_num)

/-- The same in `ℚ(ζ)`. -/
theorem gen_primitive : IsPrimitiveRoot gen 5 :=
  IsPrimitiveRoot.of_map_of_injective (f := algebraMap ℚ⟮ζ⟯ ℂ) primitive
    (algebraMap ℚ⟮ζ⟯ ℂ).injective

/-- The sum of the five roots of unity is 0. -/
theorem sum_zero : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
  have h := primitive.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ] using h

/-- An automorphism is determined by the image of `ζ`. -/
theorem determined {σ τ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯} (h : σ gen = τ gen) : σ = τ := by
  have h' : σ.toAlgHom = τ.toAlgHom := by
    refine adjoin_algHom_ext ℚ fun x hx => ?_
    obtain rfl : x = ζ := hx
    exact h
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h' x

/-- Each power `ζ^k` with `k = 1, 2, 3, 4` is the image of `ζ`, because `1 + X + X² + X³ + X⁴` is
irreducible. -/
theorem exists_aut {k : ℕ} (hk : k ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    ∃ σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯, σ gen = gen ^ k := by
  have cop : k.Coprime 5 := by revert k; decide
  have hi : IsIntegral ℚ ζ := (primitive.isIntegral (by norm_num)).tower_top
  have := adjoin.finiteDimensional hi
  have hr : aeval (gen ^ k) (minpoly ℚ ζ) = 0 := by
    rw [← cyclotomic_eq_minpoly_rat primitive (by norm_num), ← eval_map_algebraMap, map_cyclotomic]
    exact (gen_primitive.pow_of_coprime k cop).isRoot_cyclotomic (by norm_num)
  obtain ⟨ρ, hρ⟩ := W7Embeddings.Normal.send hi hr
  exact ⟨AlgEquiv.ofBijective ρ (Algebra.IsAlgebraic.algHom_bijective ρ), hρ⟩

/-- There are no others: the image of `ζ` is a fifth root of unity different from 1. -/
theorem image (σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯) :
    ∃ k ∈ ({1, 2, 3, 4} : Finset ℕ), σ gen = gen ^ k := by
  have h : σ gen ^ 5 = 1 := by rw [← map_pow, gen_primitive.pow_eq_one, map_one]
  obtain ⟨k, hk, he⟩ := gen_primitive.eq_pow_of_pow_eq_one h
  refine ⟨k, ?_, he.symm⟩
  have h0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, ← map_one σ] at he
    exact gen_primitive.ne_one (by norm_num) (σ.injective he).symm
  interval_cases k <;> simp_all

/-- There are exactly four automorphisms. -/
theorem card_aut : Nat.card (ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯) = 4 := by
  choose f hf using fun k : ({1, 2, 3, 4} : Finset ℕ) => exists_aut k.2
  have bij : Function.Bijective f := by
    constructor
    · intro k l h
      have h' : gen ^ (k : ℕ) = gen ^ (l : ℕ) := by rw [← hf, ← hf, h]
      have lt : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), k < 5 := by decide
      exact Subtype.ext (gen_primitive.pow_inj (lt _ k.2) (lt _ l.2) h')
    · intro σ
      obtain ⟨k, hk, h⟩ := image σ
      exact ⟨⟨k, hk⟩, determined ((hf _).trans h.symm)⟩
  rw [← Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card]
  rfl

/-- `ζ⁻¹` is the conjugate of `ζ`. -/
theorem inv_eq_conj : ζ⁻¹ = starRingEnd ℂ ζ :=
  Complex.inv_eq_conj (primitive.norm'_eq_one (by norm_num))

/-- For a number `z` on the unit circle `(z - 1)(z⁻¹ - 1)` is `|z - 1|²`. -/
theorem norm_sq {z : ℂ} (hz : z⁻¹ = starRingEnd ℂ z) :
    (z - 1) * (z⁻¹ - 1) = ((‖z - 1‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_one, hz]

/-- The side is shorter than the diagonal: `cos 72° > 0 > cos 144°`. -/
theorem shorter : ‖ζ - 1‖ ^ 2 < ‖ζ ^ 2 - 1‖ ^ 2 := by
  have e1 : ζ = Complex.exp ((2 * Real.pi / 5 : ℝ) * Complex.I) := by
    rw [ζ]; congr 1; push_cast; ring
  have e2 : ζ ^ 2 = Complex.exp ((4 * Real.pi / 5 : ℝ) * Complex.I) := by
    rw [ζ, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have val (t : ℝ) : ‖Complex.exp (t * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos t := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    linear_combination Real.sin_sq_add_cos_sq t
  have hp := Real.pi_pos
  have c1 : 0 < Real.cos (2 * Real.pi / 5) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c2 : Real.cos (4 * Real.pi / 5) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  rw [e2, e1, val, val]
  linarith

/-- Sum and product of `s` and `d`, for any root of `1 + X + X² + X³ + X⁴`. -/
theorem sum_prod {F : Type*} [Field F] {z : F}
    (h : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0) :
    (z - 1) * (z⁻¹ - 1) + (z ^ 2 - 1) * ((z ^ 2)⁻¹ - 1) = 5 ∧
      (z - 1) * (z⁻¹ - 1) * ((z ^ 2 - 1) * ((z ^ 2)⁻¹ - 1)) = 5 := by
  have h5 : z ^ 5 = 1 := by linear_combination (z - 1) * h
  have i1 : z⁻¹ = z ^ 4 := inv_eq_of_mul_eq_one_right (by linear_combination h5)
  have i2 : (z ^ 2)⁻¹ = z ^ 3 := inv_eq_of_mul_eq_one_right (by linear_combination h5)
  rw [i1, i2]
  constructor
  · linear_combination 2 * h5 - h
  · linear_combination (z ^ 5 - z ^ 4 - z ^ 3 + 3) * h5 - h

/-- The claim `m4`. -/
theorem certificate :
    -- `ζ = exp(2πi/5) = cos 72° + i sin 72°`, and `gen` is `ζ` as an element of `ℚ(ζ)`
    ζ = Complex.exp (2 * Real.pi * Complex.I / 5) ∧ (gen : ℂ) = ζ ∧
    -- there are exactly four automorphisms, one with `ζ ↦ ζ^k` for each `k = 1, 2, 3, 4`
    Nat.card (ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯) = 4 ∧
    (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∃! σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯, σ gen = gen ^ k) ∧
    (∀ σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯, ∃ k ∈ ({1, 2, 3, 4} : Finset ℕ), σ gen = gen ^ k) ∧
    -- let `x` and `y` be neighbouring fifth roots of unity; for `k = 1, 4` the images are
    -- neighbours, and for `k = 2, 3` they have the quotient `ζ²` or `ζ⁻²` and are not neighbours
    (∀ (σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯) (x y : ℚ⟮ζ⟯), x ^ 5 = 1 → y ^ 5 = 1 → QuotientIs gen x y →
      (σ gen = gen ^ 1 ∨ σ gen = gen ^ 4 → QuotientIs gen (σ x) (σ y)) ∧
      (σ gen = gen ^ 2 ∨ σ gen = gen ^ 3 →
        QuotientIs (gen ^ 2) (σ x) (σ y) ∧ ¬ QuotientIs gen (σ x) (σ y))) ∧
    -- the numbers `s` and `d` in `ℚ(ζ)`
    ∃ s d : ℚ⟮ζ⟯, s = (gen - 1) * (gen⁻¹ - 1) ∧ d = (gen ^ 2 - 1) * ((gen ^ 2)⁻¹ - 1) ∧
      (s : ℂ) = ((‖ζ - 1‖ ^ 2 : ℝ) : ℂ) ∧ (d : ℂ) = ((‖ζ ^ 2 - 1‖ ^ 2 : ℝ) : ℂ) ∧
      -- the automorphism with `k = 2` exchanges them
      (∀ σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯, σ gen = gen ^ 2 → σ s = d ∧ σ d = s) ∧
      s + d = 5 ∧ s * d = 5 ∧
      (s : ℂ) = (((5 - √5) / 2 : ℝ) : ℂ) ∧ (d : ℂ) = (((5 + √5) / 2 : ℝ) : ℂ) := by
  have h5 : gen ^ 5 = 1 := gen_primitive.pow_eq_one
  have h0 : gen ≠ 0 := gen_primitive.ne_zero (by norm_num)
  have i1 : gen⁻¹ = gen ^ 4 := inv_eq_of_mul_eq_one_right (by linear_combination h5)
  have i2 : (gen ^ 2)⁻¹ = gen ^ 3 := inv_eq_of_mul_eq_one_right (by linear_combination h5)
  have hsum : 1 + gen + gen ^ 2 + gen ^ 3 + gen ^ 4 = 0 := Subtype.ext sum_zero
  obtain ⟨hs, hp⟩ := sum_prod hsum
  have ns : (((gen - 1) * (gen⁻¹ - 1) : ℚ⟮ζ⟯) : ℂ) = ((‖ζ - 1‖ ^ 2 : ℝ) : ℂ) :=
    norm_sq inv_eq_conj
  have nd : (((gen ^ 2 - 1) * ((gen ^ 2)⁻¹ - 1) : ℚ⟮ζ⟯) : ℂ) = ((‖ζ ^ 2 - 1‖ ^ 2 : ℝ) : ℂ) :=
    norm_sq (z := ζ ^ 2) (by rw [← inv_pow, inv_eq_conj, map_pow])
  -- the two real numbers, from their sum, their product and `s < d`
  have rs : ‖ζ - 1‖ ^ 2 + ‖ζ ^ 2 - 1‖ ^ 2 = 5 := by
    have := congrArg (Subtype.val : ℚ⟮ζ⟯ → ℂ) hs
    change (((gen - 1) * (gen⁻¹ - 1) : ℚ⟮ζ⟯) : ℂ) + (((gen ^ 2 - 1) * ((gen ^ 2)⁻¹ - 1) : ℚ⟮ζ⟯) : ℂ)
      = 5 at this
    rw [ns, nd] at this
    exact_mod_cast this
  have rp : ‖ζ - 1‖ ^ 2 * ‖ζ ^ 2 - 1‖ ^ 2 = 5 := by
    have := congrArg (Subtype.val : ℚ⟮ζ⟯ → ℂ) hp
    change (((gen - 1) * (gen⁻¹ - 1) : ℚ⟮ζ⟯) : ℂ) * (((gen ^ 2 - 1) * ((gen ^ 2)⁻¹ - 1) : ℚ⟮ζ⟯) : ℂ)
      = 5 at this
    rw [ns, nd] at this
    exact_mod_cast this
  have root : √5 = ‖ζ ^ 2 - 1‖ ^ 2 - ‖ζ - 1‖ ^ 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (sub_nonneg.mpr shorter.le)]
    linear_combination 4 * rp - (‖ζ - 1‖ ^ 2 + ‖ζ ^ 2 - 1‖ ^ 2 + 5) * rs
  refine ⟨rfl, rfl, card_aut, fun k hk => ?_, image, fun σ x y _ _ hxy => ?_,
    _, _, rfl, rfl, ns, nd, fun σ hσ => ⟨?_, ?_⟩, hs, hp, ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_aut hk
    exact ⟨σ, hσ, fun τ hτ => determined (hτ.trans hσ.symm)⟩
  · -- the quotient of the images is the image of the quotient
    have q : σ x / σ y = σ gen ∨ σ x / σ y = (σ gen)⁻¹ := by
      rw [← map_div₀, ← map_inv₀]
      exact hxy.imp (congrArg σ) (congrArg σ)
    have ne {i j : ℕ} (hi : i < 5) (hj : j < 5) (hij : i ≠ j) : gen ^ i ≠ gen ^ j := fun h =>
      hij (gen_primitive.pow_inj hi hj h)
    have i3 : (gen ^ 3)⁻¹ = gen ^ 2 := by rw [← i2, inv_inv]
    have i4 : (gen ^ 4)⁻¹ = gen := by rw [← i1, inv_inv]
    have n21 : gen ^ 2 ≠ gen := by simpa using ne (i := 2) (j := 1) (by omega) (by omega) (by omega)
    have n31 : gen ^ 3 ≠ gen := by simpa using ne (i := 3) (j := 1) (by omega) (by omega) (by omega)
    have n24 := ne (i := 2) (j := 4) (by omega) (by omega) (by omega)
    have n34 := ne (i := 3) (j := 4) (by omega) (by omega) (by omega)
    unfold QuotientIs
    constructor
    · rintro (h | h) <;> rw [h] at q
      · simpa using q
      · rw [i4, ← i1] at q
        exact q.symm
    · rintro (h | h) <;> rw [h] at q
      · refine ⟨q, ?_⟩
        rw [i2] at q
        rw [i1]
        rcases q with q | q <;> rw [q] <;> simp [n21, n31, n24, n34]
      · rw [i3] at q
        refine ⟨by rw [i2]; exact q.symm, ?_⟩
        rw [i1]
        rcases q with q | q <;> rw [q] <;> simp [n21, n31, n24, n34]
  · rw [map_mul, map_sub, map_sub, map_inv₀, map_one, hσ]
  · rw [map_mul, map_sub, map_sub, map_inv₀, map_pow, map_one, hσ, ← pow_mul]
    have : (gen ^ (2 * 2))⁻¹ = gen := by rw [show 2 * 2 = 4 from rfl, ← i1, inv_inv]
    rw [this, i1]
    ring
  · rw [ns, root]
    congr 1
    linear_combination rs / 2
  · rw [nd, root]
    congr 1
    linear_combination rs / 2

end Arche.Developments.WhichPermutations.Claim4
