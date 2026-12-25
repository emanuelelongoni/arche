import Arche.Developments.NoPreferredRoot.Claim6
import Arche.Lessons.First.W7Embeddings.NormalLattice
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Developments.AllOrNone.Claim1

/-!
Certificate for the claim `m1` of `dev.fld.embeddings.normal.all-or-none`, stated in the opening and
in the section "Maps and places".

`c` is the real cube root of 2 and `ω = e^{2πi/3}`, both as complex numbers. `ℚ⟮x⟯` is the smallest
field of complex numbers that contains `ℚ` and `x`. An embedding of `ℚ⟮x⟯` into `ℂ` over `ℚ` is an
element of `ℚ⟮x⟯ →ₐ[ℚ] ℂ`, and `σ.fieldRange` is its image.
-/

open Polynomial IntermediateField
open Arche.Lessons.First.W7Embeddings.NormalLattice
open Arche.Developments.NoPreferredRoot.Claim6

/-- The numbers `p + q x` with rational `p`, `q`. -/
def two (x : ℂ) : Set ℂ := {z | ∃ p q : ℚ, z = p + q * x}

/-- The numbers `p + q x + r x²` with rational `p`, `q`, `r`. -/
def three (x : ℂ) : Set ℂ := {z | ∃ p q r : ℚ, z = p + q * x + r * x ^ 2}

/-- The three cube roots of 2. -/
theorem roots (x : ℂ) : x ^ 3 = 2 ↔ x = c ∨ x = ω * c ∨ x = ω ^ 2 * c := by
  constructor
  · intro hx
    have hprod : (x - c) * ((x - ω * c) * (x - ω ^ 2 * c)) = 0 := by
      linear_combination hx - ω ^ 3 * c_cube - 2 * ω_cube +
        (-(c * x ^ 2) + ω * c ^ 2 * x) * ω_eq
    simpa [sub_eq_zero] using hprod
  · rintro (rfl | rfl | rfl)
    · exact c_cube
    · exact ωc_cube
    · linear_combination ω ^ 6 * c_cube + 2 * (ω ^ 3 + 1) * ω_cube

/-- The number `c` is not 0. -/
theorem c_ne_zero : c ≠ 0 := by
  intro h
  have := c_cube
  rw [h] at this
  norm_num at this

/-- They are different. -/
theorem distinct : c ≠ ω * c ∧ c ≠ ω ^ 2 * c ∧ ω * c ≠ ω ^ 2 * c := by
  have h1 : ω ≠ 1 := ω_primitive.ne_one (by norm_num)
  have h2 : ω ^ 2 ≠ 1 := ω_primitive.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h0 : ω ≠ 0 := ω_primitive.ne_zero (by norm_num)
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h1 ?_⟩
  · exact mul_right_cancel₀ c_ne_zero (h.symm.trans (one_mul c).symm)
  · exact mul_right_cancel₀ c_ne_zero (h.symm.trans (one_mul c).symm)
  · have := mul_right_cancel₀ c_ne_zero h
    rw [pow_two] at this
    exact (mul_left_cancel₀ h0 ((mul_one ω).trans this)).symm

/-- If `x³ = 2`, the numbers `p + q x + r x²` form the field `ℚ(x)`. -/
theorem three_eq {x : ℂ} (hx : x ^ 3 = 2) : (ℚ⟮x⟯ : Set ℂ) = three x := by
  have root : aeval x cubic = 0 := (mem_rootSet.mp (mem_roots.mpr hx)).2
  have monic : cubic.Monic := monic_X_pow_sub_C _ (by norm_num)
  ext z
  constructor
  · intro hz
    have hz' : z ∈ ℚ⟮x⟯.toSubalgebra := hz
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic ⟨cubic, monic.ne_zero, root⟩,
      Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨f, rfl⟩ := hz'
    -- divide `f` by `X³ - 2`
    have hdeg : (f %ₘ cubic).natDegree < 3 := by
      rw [← cubic_natDegree]
      exact natDegree_modByMonic_lt f monic fun h => by
        have := cubic_natDegree
        rw [h, natDegree_one] at this
        omega
    refine ⟨(f %ₘ cubic).coeff 0, (f %ₘ cubic).coeff 1, (f %ₘ cubic).coeff 2, ?_⟩
    change aeval x f = _
    conv_lhs => rw [← modByMonic_add_div f cubic, map_add, map_mul, root, zero_mul, add_zero]
    rw [aeval_eq_sum_range' hdeg]
    simp [Finset.sum_range_succ, Algebra.smul_def]
  · rintro ⟨p, q, r, rfl⟩
    have hx := mem_adjoin_simple_self ℚ x
    have hr (q : ℚ) : (q : ℂ) ∈ ℚ⟮x⟯ := ℚ⟮x⟯.algebraMap_mem q
    exact add_mem (add_mem (hr p) (mul_mem (hr q) hx)) (mul_mem (hr r) (pow_mem hx 2))

/-- If `x² = 2`, the numbers `p + q x` form the field `ℚ(x)`. -/
theorem two_eq {x : ℂ} (hx : x ^ 2 = 2) : (ℚ⟮x⟯ : Set ℂ) = two x := by
  have monic : (X ^ 2 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  have deg : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow_sub_C _
  have root : aeval x (X ^ 2 - C 2 : ℚ[X]) = 0 := by simp [hx]
  ext z
  constructor
  · intro hz
    have hz' : z ∈ ℚ⟮x⟯.toSubalgebra := hz
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic ⟨_, monic.ne_zero, root⟩,
      Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨f, rfl⟩ := hz'
    have hdeg : (f %ₘ (X ^ 2 - C 2)).natDegree < 2 := by
      conv_rhs => rw [← deg]
      exact natDegree_modByMonic_lt f monic fun h => by
        rw [h, natDegree_one] at deg
        omega
    refine ⟨(f %ₘ (X ^ 2 - C 2)).coeff 0, (f %ₘ (X ^ 2 - C 2)).coeff 1, ?_⟩
    change aeval x f = _
    conv_lhs => rw [← modByMonic_add_div f (X ^ 2 - C 2), map_add, map_mul, root, zero_mul,
      add_zero]
    rw [aeval_eq_sum_range' hdeg]
    simp [Finset.sum_range_succ, Algebra.smul_def]
  · rintro ⟨p, q, rfl⟩
    have hr (q : ℚ) : (q : ℂ) ∈ ℚ⟮x⟯ := ℚ⟮x⟯.algebraMap_mem q
    exact add_mem (hr p) (mul_mem (hr q) (mem_adjoin_simple_self ℚ x))

/-- The fields of two different cube roots of 2 share only the rational numbers: the degree of the
common part divides 3, and it is not 3, because `ℚ(x)` contains no other cube root of 2. -/
theorem common {x y : ℂ} (hx : x ^ 3 = 2) (hy : y ^ 3 = 2) (h : x ≠ y) :
    ℚ⟮x⟯ ⊓ ℚ⟮y⟯ = ⊥ := by
  have deg {z : ℂ} (hz : z ^ 3 = 2) : IsIntegral ℚ z ∧ Module.finrank ℚ ℚ⟮z⟯ = 3 :=
    Lessons.First.W7Extensions.FalseFinite.finrank_root (F := ℂ) (n := 3) Nat.prime_two
      (by norm_num) (x := z) (by exact_mod_cast hz)
  have fx := adjoin.finiteDimensional (deg hx).1
  have fy := adjoin.finiteDimensional (deg hy).1
  have hd : Module.finrank ℚ ↥(ℚ⟮x⟯ ⊓ ℚ⟮y⟯) ∣ 3 := by
    have := finrank_dvd_of_le_right (inf_le_left : ℚ⟮x⟯ ⊓ ℚ⟮y⟯ ≤ ℚ⟮x⟯)
    rwa [(deg hx).2] at this
  rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h3
  · exact finrank_eq_one_iff.mp h1
  · have e₁ := eq_of_le_of_finrank_eq (inf_le_left : ℚ⟮x⟯ ⊓ ℚ⟮y⟯ ≤ ℚ⟮x⟯) (h3.trans (deg hx).2.symm)
    have e₂ := eq_of_le_of_finrank_eq (inf_le_right : ℚ⟮x⟯ ⊓ ℚ⟮y⟯ ≤ ℚ⟮y⟯) (h3.trans (deg hy).2.symm)
    have hm : x ∈ ℚ⟮y⟯ := by
      rw [← e₂, e₁]
      exact mem_adjoin_simple_self ℚ x
    exact absurd (only_root hy ⟨x, hm⟩ (Subtype.ext hx)) h

/-- The image of an embedding of `ℚ(x)` is the field of the image of `x`. -/
theorem image {x : ℂ} (σ : ℚ⟮x⟯ →ₐ[ℚ] ℂ) : σ.fieldRange = ℚ⟮σ (AdjoinSimple.gen ℚ x)⟯ := by
  have top : ℚ⟮AdjoinSimple.gen ℚ x⟯ = ⊤ := by
    apply map_injective ℚ⟮x⟯.val
    rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  rw [AlgHom.fieldRange_eq_map, ← top, adjoin_map, Set.image_singleton]

/-- The claim `m1`. -/
theorem certificate :
    -- `c` is the real cube root of 2
    (∀ t : ℝ, t ^ 3 = 2 ↔ (t : ℂ) = c) ∧ ω = Complex.exp (2 * Real.pi * Complex.I / 3) ∧
    -- replacing `√2` by `-√2` does not change the set of the numbers `p + q √2`
    two (√2 : ℝ) = two (-(√2 : ℝ)) ∧
    -- the complex cube roots of 2 are `c`, `ωc`, `ω²c`, and they are different
    (∀ x : ℂ, x ^ 3 = 2 ↔ x = c ∨ x = ω * c ∨ x = ω ^ 2 * c) ∧
    (c ≠ ω * c ∧ c ≠ ω ^ 2 * c ∧ ω * c ≠ ω ^ 2 * c) ∧
    -- for each of them the numbers `p + q x + r x²` form a field, the field `ℚ(x)`
    (∀ x : ℂ, x ^ 3 = 2 → three x = (ℚ⟮x⟯ : Set ℂ)) ∧
    -- each two of the three fields have only the rational numbers in common
    (∀ x y : ℂ, x ^ 3 = 2 → y ^ 3 = 2 → x ≠ y → three x ∩ three y = Set.range ((↑) : ℚ → ℂ)) ∧
    -- replacing `c` by `x` is an isomorphism over `ℚ`
    (∀ x : ℂ, x ^ 3 = 2 → ∃ e : ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮x⟯, ∀ (z : ℚ⟮c⟯) (p q r : ℚ),
      (z : ℂ) = p + q * c + r * c ^ 2 → (e z : ℂ) = p + q * x + r * x ^ 2) ∧
    -- `ℚ(√2)` consists of the numbers `p + q √2`; it has two embeddings into `ℂ`, with one image
    ((ℚ⟮((√2 : ℝ) : ℂ)⟯ : Set ℂ) = two (√2 : ℝ) ∧
      Nat.card (ℚ⟮((√2 : ℝ) : ℂ)⟯ →ₐ[ℚ] ℂ) = 2 ∧
      ∀ σ : ℚ⟮((√2 : ℝ) : ℂ)⟯ →ₐ[ℚ] ℂ, σ.fieldRange = ℚ⟮((√2 : ℝ) : ℂ)⟯) ∧
    -- `ℚ(c)` has three embeddings into `ℂ`, with three images, the three fields above
    (Nat.card (ℚ⟮c⟯ →ₐ[ℚ] ℂ) = 3 ∧
      Function.Injective (fun σ : ℚ⟮c⟯ →ₐ[ℚ] ℂ => σ.fieldRange) ∧
      Set.range (fun σ : ℚ⟮c⟯ →ₐ[ℚ] ℂ => σ.fieldRange) = {ℚ⟮c⟯, ℚ⟮ω * c⟯, ℚ⟮ω ^ 2 * c⟯}) := by
  have sq : (((√2 : ℝ) : ℂ)) ^ 2 = 2 := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))
  have swap (x : ℂ) : two x = two (-x) := by
    ext z
    constructor <;> rintro ⟨p, q, rfl⟩ <;> exact ⟨p, -q, by push_cast; ring⟩
  have cube_image (σ : ℚ⟮c⟯ →ₐ[ℚ] ℂ) : σ (AdjoinSimple.gen ℚ c) ^ 3 = 2 := by
    rw [← map_pow, show AdjoinSimple.gen ℚ c ^ 3 = 2 from Subtype.ext c_cube, map_ofNat]
  refine ⟨fun t => ⟨fun ht => ?_, fun ht => ?_⟩, rfl, swap _, roots, distinct,
    fun x hx => (three_eq hx).symm, fun x y hx hy h => ?_, fun x hx => ?_,
    ⟨two_eq sq, ?_, fun σ => ?_⟩, ?_, ?_, ?_⟩
  · rw [c]
    exact congrArg _ ((show Odd 3 by decide).strictMono_pow.injective
      (ht.trans Lessons.First.W7Extensions.CubeRoots.root_cube.symm))
  · have := c_cube
    rw [← ht] at this
    exact_mod_cast this
  · rw [← three_eq hx, ← three_eq hy, ← coe_inf, common hx hy h]
    exact coe_bot
  · obtain ⟨-, e, he, -⟩ := Arche.Developments.NoPreferredRoot.Claim6.certificate c x c_cube hx
    refine ⟨e, fun z p q r hz => ?_⟩
    have : z = algebraMap ℚ _ p + algebraMap ℚ _ q * ⟨c, mem_adjoin_simple_self ℚ c⟩ +
        algebraMap ℚ _ r * ⟨c, mem_adjoin_simple_self ℚ c⟩ ^ 2 := Subtype.ext hz
    rw [this, map_add, map_add, map_mul, map_mul, map_pow, e.commutes, e.commutes, e.commutes]
    change (p : ℂ) + q * (e _ : ℂ) + r * (e _ : ℂ) ^ 2 = _
    rw [he]
  · obtain ⟨ix, h2⟩ := Lessons.First.W7Extensions.FalseFinite.finrank_root (F := ℂ) (n := 2)
      Nat.prime_two (by norm_num) (x := ((√2 : ℝ) : ℂ)) (by exact_mod_cast sq)
    have := adjoin.finiteDimensional ix
    rw [Nat.card_eq_fintype_card, AlgHom.card, h2]
  · have hs : σ (AdjoinSimple.gen ℚ _) ^ 2 = 2 := by
      rw [← map_pow, show AdjoinSimple.gen ℚ ((√2 : ℝ) : ℂ) ^ 2 = 2 from Subtype.ext sq, map_ofNat]
    rw [image σ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans sq.symm) with h | h
    · rw [h]
    · refine SetLike.coe_injective ?_
      rw [h, two_eq sq, two_eq (by rw [neg_sq, sq]), ← swap]
  · obtain ⟨ix, h3⟩ := Lessons.First.W7Extensions.FalseFinite.finrank_root (F := ℂ) (n := 3)
      Nat.prime_two (by norm_num) (x := c) (by exact_mod_cast c_cube)
    have := adjoin.finiteDimensional ix
    rw [Nat.card_eq_fintype_card, AlgHom.card, h3]
  · intro σ τ h
    have h' : ℚ⟮σ (AdjoinSimple.gen ℚ c)⟯ = ℚ⟮τ (AdjoinSimple.gen ℚ c)⟯ := by
      rw [← image, ← image]
      exact h
    have hm : σ (AdjoinSimple.gen ℚ c) ∈ ℚ⟮τ (AdjoinSimple.gen ℚ c)⟯ :=
      h' ▸ mem_adjoin_simple_self ℚ _
    refine adjoin_algHom_ext ℚ fun x hx => ?_
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact only_root (cube_image τ) ⟨_, hm⟩ (Subtype.ext (cube_image σ))
  · ext M
    constructor
    · rintro ⟨σ, rfl⟩
      change σ.fieldRange ∈ _
      rw [image]
      rcases (roots _).mp (cube_image σ) with h | h | h <;> simp [h]
    · have hit (y : ℂ) (hy : y ^ 3 = 2) : ∃ σ : ℚ⟮c⟯ →ₐ[ℚ] ℂ, σ.fieldRange = ℚ⟮y⟯ := by
        obtain ⟨-, e, he, -⟩ := Arche.Developments.NoPreferredRoot.Claim6.certificate c y c_cube hy
        refine ⟨ℚ⟮y⟯.val.comp e.toAlgHom, ?_⟩
        rw [image]
        exact congrArg (fun t : ℂ => ℚ⟮t⟯) he
      rintro (rfl | rfl | rfl)
      · exact hit _ ((roots _).mpr (Or.inl rfl))
      · exact hit _ ((roots _).mpr (Or.inr (Or.inl rfl)))
      · exact hit _ ((roots _).mpr (Or.inr (Or.inr rfl)))

end Arche.Developments.AllOrNone.Claim1
