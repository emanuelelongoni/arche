import Arche.Lessons.Next.N3Between.SharedE
import Arche.Lessons.Reciprocity.GaussSums

/-!
# Which sums of corners are quadratic?
-/

namespace Arche.Lessons.Next.N3Between.Corners

open IntermediateField Module SharedE Reciprocity
open scoped Pointwise

/-! ### Step 1: five corners -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The squares modulo 5 are 1 and 4, so the Gauss sum is `ζ - ζ² - ζ³ + ζ⁴`. -/
theorem gauss_five (z : ℂ) : GaussSums.g z (1 : ZMod 5) = z - z ^ 2 - z ^ 3 + z ^ 4 := by
  have h0 : quadraticChar (ZMod 5) 0 = 0 := by decide
  have h1 : quadraticChar (ZMod 5) 1 = 1 := by decide
  have h2 : quadraticChar (ZMod 5) 2 = -1 := by decide
  have h3 : quadraticChar (ZMod 5) 3 = -1 := by decide
  have h4 : quadraticChar (ZMod 5) 4 = 1 := by decide
  rw [GaussSums.g, show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [one_mul, h0, h1, h2, h3, h4, show (1 : ZMod 5).val = 1 from rfl,
    show (2 : ZMod 5).val = 2 from rfl, show (3 : ZMod 5).val = 3 from rfl,
    show (4 : ZMod 5).val = 4 from rfl]
  push_cast; ring

/-- Step 1. `g = ζ - ζ² - ζ³ + ζ⁴` has the square 5, and `g = 2 cos 72° - 2 cos 144°` is positive. -/
theorem step1 : let ζ := Complex.exp (2 * Real.pi * Complex.I / 5)
    ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4 = ((√5 : ℝ) : ℂ) := by
  intro ζ
  have hz : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have sq : (ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4) ^ 2 = 5 := by
    rw [← gauss_five, (GaussSums.gaussSquare (by norm_num) hz.pow_eq_one
      (hz.ne_one (by norm_num))).2]
    norm_num
  have hπ := Real.pi_pos
  have pow (n : ℕ) : ζ ^ n = ((Real.cos (n * (2 * Real.pi / 5)) : ℝ) : ℂ) +
      ((Real.sin (n * (2 * Real.pi / 5)) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.exp_natCast_mul,
      show (n : ℂ) * (2 * Real.pi * Complex.I / 5) = ((n * (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  let r : ℝ := 2 * Real.cos (2 * Real.pi / 5) - 2 * Real.cos (4 * Real.pi / 5)
  have hr : ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4 = (r : ℂ) := by
    have p1 := pow 1
    rw [pow_one] at p1
    have c3 : Real.cos ((3 : ℕ) * (2 * Real.pi / 5)) = Real.cos (4 * Real.pi / 5) := by
      rw [← Real.cos_two_pi_sub]; congr 1; push_cast; ring
    have s3 : Real.sin ((3 : ℕ) * (2 * Real.pi / 5)) = -Real.sin (4 * Real.pi / 5) := by
      rw [← Real.sin_two_pi_sub]; congr 1; push_cast; ring
    have c4 : Real.cos ((4 : ℕ) * (2 * Real.pi / 5)) = Real.cos (2 * Real.pi / 5) := by
      rw [← Real.cos_two_pi_sub]; congr 1; push_cast; ring
    have s4 : Real.sin ((4 : ℕ) * (2 * Real.pi / 5)) = -Real.sin (2 * Real.pi / 5) := by
      rw [← Real.sin_two_pi_sub]; congr 1; push_cast; ring
    have a1 : ((1 : ℕ) : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi / 5 := by push_cast; ring
    have a2 : ((2 : ℕ) : ℝ) * (2 * Real.pi / 5) = 4 * Real.pi / 5 := by push_cast; ring
    rw [a1] at p1
    have p2 := pow 2
    have p3 := pow 3
    have p4 := pow 4
    rw [a2] at p2
    rw [c3, s3] at p3
    rw [c4, s4] at p4
    rw [p2, p3, p4]
    nth_rw 1 [p1]
    simp only [r, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  have pos : 0 < r := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * Real.pi / 5) (y := 4 * Real.pi / 5)
      (by positivity) (by linarith) (by linarith)
    simp only [r]; linarith
  rw [hr] at sq ⊢
  have sq : r ^ 2 = 5 := by exact_mod_cast sq
  rw [← sq, Real.sqrt_sq pos.le]

/-! ### Step 2: twelve corners -/

theorem sqrt_three_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `ζ³ = i` and `ζ² = (1 + √-3)/2` with `√-3 = i√3`. -/
theorem twelve : let ζ := Complex.exp (2 * Real.pi * Complex.I / 12)
    ζ ^ 3 = Complex.I ∧ ζ ^ 2 = (1 + Complex.I * ((√3 : ℝ) : ℂ)) / 2 := by
  intro ζ
  have h : ζ = (((√3 : ℝ) : ℂ) + Complex.I) / 2 := by
    simp only [ζ]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 12 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have r := sqrt_three_sq
  have i := Complex.I_sq
  have h2 : ζ ^ 2 = (1 + Complex.I * ((√3 : ℝ) : ℂ)) / 2 := by
    rw [h]; linear_combination r / 4 + i / 4
  refine ⟨?_, h2⟩
  rw [pow_succ, h2, h]
  linear_combination Complex.I / 4 * r + ((√3 : ℝ) : ℂ) / 4 * i

/-- Step 2. The fields of degree 2 in `ℚ(e^(2πi/12))` are `ℚ(i)`, `ℚ(√3)`, `ℚ(√-3)`, and these are
different. -/
theorem step2 : (∀ M : IntermediateField ℚ ℂ,
    (M ≤ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / 12)⟯ ∧ finrank ℚ M = 2) ↔
      M = ℚ⟮Complex.I⟯ ∨ M = ℚ⟮((√3 : ℝ) : ℂ)⟯ ∨ M = ℚ⟮Complex.I * ((√3 : ℝ) : ℂ)⟯) ∧
    ℚ⟮Complex.I⟯ ≠ ℚ⟮((√3 : ℝ) : ℂ)⟯ ∧ ℚ⟮Complex.I⟯ ≠ ℚ⟮Complex.I * ((√3 : ℝ) : ℂ)⟯ ∧
    ℚ⟮((√3 : ℝ) : ℂ)⟯ ≠ ℚ⟮Complex.I * ((√3 : ℝ) : ℂ)⟯ := by
  have hz : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 12)) 12 := by
    have := Complex.isPrimitiveRoot_exp 12 (by norm_num)
    exact_mod_cast this
  obtain ⟨s3, s2⟩ := twelve
  have hw := mem_adjoin_simple_self ℚ (Complex.exp (2 * Real.pi * Complex.I / 12))
  have h1 : Complex.I ^ 2 = ((-1 : ℚ) : ℂ) := by rw [Complex.I_sq]; norm_num
  have h2 : ((√3 : ℝ) : ℂ) ^ 2 = ((3 : ℚ) : ℂ) := by rw [sqrt_three_sq]; norm_num
  have h3 : (Complex.I * ((√3 : ℝ) : ℂ)) ^ 2 = ((-3 : ℚ) : ℂ) := by
    rw [mul_pow, sqrt_three_sq, Complex.I_sq]; norm_num
  have n1 : ¬ IsSquare (-1 : ℚ) := by norm_num
  have n2 : ¬ IsSquare (3 : ℚ) := by norm_num
  have n3 : ¬ IsSquare (-3 : ℚ) := by norm_num
  have d12 := field_ne h1 h2 n1 n2 (by norm_num)
  have d13 := field_ne h1 h3 n1 n3 (by norm_num)
  have d23 := field_ne h2 h3 n2 n3 (by norm_num)
  have mI : Complex.I ∈ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / 12)⟯ := by
    have := pow_mem hw 3
    rwa [s3] at this
  have m3 : Complex.I * ((√3 : ℝ) : ℂ) ∈ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / 12)⟯ := by
    have := sub_mem (mul_mem (ofNat_mem _ 2) (pow_mem hw 2)) (one_mem _)
    rw [s2] at this
    convert this using 1; ring
  -- The product of `i` and `√-3` is `-√3`.
  have mr : ((√3 : ℝ) : ℂ) ∈ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / 12)⟯ := by
    have := neg_mem (mul_mem mI m3)
    convert this using 1
    linear_combination ((√3 : ℝ) : ℂ) * Complex.I_sq
  exact ⟨three_fields hz (by rw [Nat.card_eq_fintype_card]; decide) (by decide)
    ⟨adjoin_simple_le_iff.mpr mI, degree_two h1 n1⟩ ⟨adjoin_simple_le_iff.mpr mr, degree_two h2 n2⟩
    ⟨adjoin_simple_le_iff.mpr m3, degree_two h3 n3⟩ d12 d13 d23, d12, d13, d23⟩

/-! ### Step 3: seven corners -/

/-- `S` is a union of sets `Ua`, and each of these has `|U|` elements. So `|U|` divides `|S|`. -/
theorem card_dvd {G : Type*} [Group G] [Finite G] [DecidableEq G] (S : Finset G) (U : Subgroup G)
    (hU : ∀ k ∈ U, k • S = S) : Nat.card U ∣ S.card := by
  classical
  have := Fintype.ofFinite G
  -- The fibres of `S → U \ G` are the sets `Ua`.
  let π : G → Quotient (QuotientGroup.rightRel U) := Quotient.mk _
  rw [Finset.card_eq_sum_card_image π S]
  refine Finset.dvd_sum fun c hc => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
  have e : ((S.filter fun x => π x = π a : Finset G) : Set G) = (· * a) '' (U : Set G) := by
    ext x
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨-, h⟩
      have h := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
      exact ⟨x * a⁻¹, by simpa using U.inv_mem h, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      · rw [← hU u hu]; exact Finset.smul_mem_smul_finset ha
      · simpa using U.inv_mem hu
  rw [← Set.ncard_coe_finset, e, Set.ncard_image_of_injective _ (mul_left_injective a),
    ← Nat.card_coe_set_eq]
  rfl

/-- The only subgroup with three elements, `{1, 2, 4}`: the units with third power 1. -/
def V : Finset (ZMod 7)ˣ := Finset.univ.filter fun u => u ^ 3 = 1

/-- Step 3, on sets of units: `|U| = 1`, or `|U| = 3` and `S` is `{1, 2, 4}` or `{3, 5, 6}`. -/
theorem stabilizer_index (S : Finset (ZMod 7)ˣ) (h3 : S.card = 3) :
    ((MulAction.stabilizer (ZMod 7)ˣ S).index = 6 ∧ S ≠ V ∧ S ≠ Vᶜ) ∨
      ((MulAction.stabilizer (ZMod 7)ˣ S).index = 2 ∧ (S = V ∨ S = Vᶜ)) := by
  let U := MulAction.stabilizer (ZMod 7)ˣ S
  have six : Nat.card (ZMod 7)ˣ = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have mul := U.card_mul_index
  rw [six] at mul
  have dvd : Nat.card U ∣ 3 := h3 ▸ card_dvd S U fun _ hk => MulAction.mem_stabilizer_iff.mp hk
  have cardV : V.card = 3 := by decide
  rcases (Nat.dvd_prime Nat.prime_three).mp dvd with h | h
  · left
    rw [h, one_mul] at mul
    -- `2` preserves `{1, 2, 4}` and `{3, 5, 6}`, but `U` is trivial.
    have bot : U = ⊥ := Subgroup.card_eq_one.mp h
    have two (T : Finset (ZMod 7)ˣ) (hT : Units.mk0 (2 : ZMod 7) (by decide) • T = T) : S ≠ T := by
      rintro rfl
      have : Units.mk0 (2 : ZMod 7) (by decide) ∈ U := MulAction.mem_stabilizer_iff.mpr hT
      rw [bot, Subgroup.mem_bot] at this
      exact absurd this (by decide)
    exact ⟨mul, two V (by decide), two Vᶜ (by decide)⟩
  · right
    refine ⟨by change U.index = 2; rw [h] at mul; omega, ?_⟩
    have hUV (u : (ZMod 7)ˣ) (hu : u ∈ V) : u ∈ U := by
      have sub : (U : Set (ZMod 7)ˣ) ⊆ V := fun u hu => by
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have := pow_card_eq_one' (x := (⟨u, hu⟩ : U))
        rw [h] at this
        exact congrArg Subtype.val this
      have := Set.eq_of_subset_of_ncard_le sub (by
        rw [Set.ncard_coe_finset, cardV, ← Nat.card_coe_set_eq]; exact h.ge) V.finite_toSet
      exact this.symm.subset hu
    -- `S` contains `Ua` for each `a ∈ S`, so it is `Ua`.
    obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have sub : V.image (· * a) ⊆ S := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have e : u • S = S := MulAction.mem_stabilizer_iff.mp (hUV u hu)
      rw [← e]; exact Finset.smul_mem_smul_finset ha
    have e : V.image (· * a) = S := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_image_of_injective _ (mul_left_injective a), cardV, h3])
    rw [← e]
    exact (by decide : ∀ a : (ZMod 7)ˣ, V.image (· * a) = V ∨ V.image (· * a) = Vᶜ) a

/-- Step 3. The degree of `ζ^a + ζ^b + ζ^c`. -/
theorem step3 {z : ℂ} (hz : IsPrimitiveRoot z 7) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 6)
    (h3 : S.card = 3) : finrank ℚ ℚ⟮∑ k ∈ S, z ^ k⟯ =
      if S = {1, 2, 4} ∨ S = {3, 5, 6} then 2 else 6 := by
  classical
  let val : (ZMod 7)ˣ → ℕ := fun u => (u : ZMod 7).val
  have inj : Function.Injective val := fun _ _ h => Units.ext (ZMod.val_injective 7 h)
  let T : Finset (ZMod 7)ˣ := Finset.univ.filter fun u => val u ∈ S
  have hT : T.image val = S := by
    ext k
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hk => ?_⟩
    obtain ⟨u, hu⟩ := (by decide : ∀ k ∈ Finset.Icc 1 6, ∃ u : (ZMod 7)ˣ, (u : ZMod 7).val = k) k
      (hS hk)
    exact ⟨u, by change (u : ZMod 7).val ∈ S; rwa [hu], hu⟩
  have sum : ∑ k ∈ S, z ^ k = eta z T := by
    rw [← hT, Finset.sum_image inj.injOn]; rfl
  have card : T.card = 3 := by rw [← h3, ← hT, Finset.card_image_of_injective _ inj]
  have v1 : V.image val = {1, 2, 4} := by decide
  have v2 : Vᶜ.image val = {3, 5, 6} := by decide
  have i1 : S = {1, 2, 4} ↔ T = V := by rw [← hT, ← v1, Finset.image_inj inj]
  have i2 : S = {3, 5, 6} ↔ T = Vᶜ := by rw [← hT, ← v2, Finset.image_inj inj]
  rw [sum, (degree_eta hz T).2.2]
  simp only [i1, i2]
  rcases stabilizer_index T card with ⟨h, n1, n2⟩ | ⟨h, h'⟩
  · rw [h, ite_eq_right (by tauto)]
  · rw [h, ite_eq_left h']

/-- `x.fld.between.corners.solution`.
(a) `√5 = ζ - ζ² - ζ³ + ζ⁴` for `ζ = e^(2πi/5)`.
(b) The fields of degree 2 in `ℚ(e^(2πi/12))` are `ℚ(i)`, `ℚ(√3)` and `ℚ(√-3)` with `√-3 = i√3`, and
these are three different fields.
(c) For `ζ = e^(2πi/7)` and a set `S` of three exponents among `1, …, 6` the sum of the `ζ^k` with
`k ∈ S` has degree 2 for `{1, 2, 4}` and `{3, 5, 6}`, and degree 6 otherwise. -/
theorem corners :
    (let ζ := Complex.exp (2 * Real.pi * Complex.I / 5);
      ((√5 : ℝ) : ℂ) = ζ - ζ ^ 2 - ζ ^ 3 + ζ ^ 4) ∧
    ((∀ M : IntermediateField ℚ ℂ,
      (M ≤ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / 12)⟯ ∧ finrank ℚ M = 2) ↔
        M = ℚ⟮Complex.I⟯ ∨ M = ℚ⟮((√3 : ℝ) : ℂ)⟯ ∨ M = ℚ⟮Complex.I * ((√3 : ℝ) : ℂ)⟯) ∧
      ℚ⟮Complex.I⟯ ≠ ℚ⟮((√3 : ℝ) : ℂ)⟯ ∧ ℚ⟮Complex.I⟯ ≠ ℚ⟮Complex.I * ((√3 : ℝ) : ℂ)⟯ ∧
      ℚ⟮((√3 : ℝ) : ℂ)⟯ ≠ ℚ⟮Complex.I * ((√3 : ℝ) : ℂ)⟯) ∧
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 6 → S.card = 3 →
      finrank ℚ ℚ⟮∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I / 7) ^ k⟯ =
        if S = {1, 2, 4} ∨ S = {3, 5, 6} then 2 else 6 := by
  have h7 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 7)) 7 := by
    have := Complex.isPrimitiveRoot_exp 7 (by norm_num)
    exact_mod_cast this
  exact ⟨step1.symm, step2, step3 h7⟩

end Arche.Lessons.Next.N3Between.Corners
