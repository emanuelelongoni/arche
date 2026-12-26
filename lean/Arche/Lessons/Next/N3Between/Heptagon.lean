import Arche.Lessons.Next.N3Between.SharedE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Three corners of a heptagon, two corners of an octagon

Automorphisms of `ℚ(ζ)` over `ℚ` act on `ℚ⟮ζ⟯`, whose generator `AdjoinSimple.gen ℚ ζ` is written `w`.
-/

namespace Arche.Lessons.Next.N3Between.Heptagon

open IntermediateField Module SharedE
open scoped Pointwise

/-! ### Seven corners -/

/-- The set `{kx : x ∈ S}` modulo 7. -/
def times (k : ZMod 7) (S : Finset (ZMod 7)) : Finset (ZMod 7) := S.image (k * ·)

/-- The products of the exponents, a finite calculation. -/
theorem sets :
    (∀ k ∈ ({1, 2, 4} : Finset (ZMod 7)), times k {1, 2, 4} = {1, 2, 4}) ∧
    (∀ k ∈ ({3, 5, 6} : Finset (ZMod 7)), times k {1, 2, 4} = {3, 5, 6}) ∧
    ∀ k ≠ 0, ∀ l ≠ 0, times k {1, 2, 3} = times l {1, 2, 3} → k = l := by decide

/-- The units with the classes in a set. -/
def units (S : Finset (ZMod 7)) : Finset (ZMod 7)ˣ := Finset.univ.filter fun u => (u : ZMod 7) ∈ S

theorem smul_units (k : (ZMod 7)ˣ) (S : Finset (ZMod 7)) : k • units S = units (times k S) := by
  ext u
  rw [Finset.mem_smul_finset]
  simp only [units, times, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨x, hx, e⟩
    refine ⟨k⁻¹ * u, ?_, by simp⟩
    rwa [Units.val_mul, ← e, Units.inv_mul_cancel_left]

/-- The three sums, as sums over sets of exponents. -/
theorem etas {R : Type*} [CommRing R] (w : R) : eta w (units {1, 2, 4}) = w + w ^ 2 + w ^ 4 ∧
    eta w (units {3, 5, 6}) = w ^ 3 + w ^ 5 + w ^ 6 ∧
    eta w (units {1, 2, 3}) = w + w ^ 2 + w ^ 3 := by
  have key (S : Finset (ZMod 7)) (h : 0 ∉ S) : eta w (units S) = ∑ x ∈ S, w ^ x.val := by
    refine Finset.sum_bij (fun u _ => (u : ZMod 7)) (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => Units.ext h) (fun x hx => ?_) fun _ _ => rfl
    exact ⟨Units.mk0 x (fun h0 => h (h0 ▸ hx)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [key _ (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, show (1 : ZMod 7).val = 1 from rfl, show (2 : ZMod 7).val = 2 from rfl,
      show (4 : ZMod 7).val = 4 from rfl]; ring
  · rw [key _ (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, show (3 : ZMod 7).val = 3 from rfl, show (5 : ZMod 7).val = 5 from rfl,
      show (6 : ZMod 7).val = 6 from rfl]; ring
  · rw [key _ (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, show (1 : ZMod 7).val = 1 from rfl, show (2 : ZMod 7).val = 2 from rfl,
      show (3 : ZMod 7).val = 3 from rfl]; ring

variable {z : ℂ}

/-- The images of `η = ζ + ζ² + ζ⁴` are `η` and `η' = ζ³ + ζ⁵ + ζ⁶`. -/
theorem images_eta (hz : IsPrimitiveRoot z 7) :
    let w := AdjoinSimple.gen ℚ z
    (Set.range fun σ : Gal(ℚ⟮z⟯/ℚ) => σ (w + w ^ 2 + w ^ 4)) =
      {w + w ^ 2 + w ^ 4, w ^ 3 + w ^ 5 + w ^ 6} := by
  intro w
  have h := (degree_eta hz (units {1, 2, 4})).1
  rw [(etas _).1] at h
  refine h.trans (Set.ext fun x => ?_)
  rw [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, ← (etas w).1, ← (etas w).2.1]
  constructor
  · rintro ⟨k, rfl⟩
    have : (k : ZMod 7) ∈ ({1, 2, 4} : Finset (ZMod 7)) ∨
        (k : ZMod 7) ∈ ({3, 5, 6} : Finset (ZMod 7)) :=
      (by decide : ∀ x : ZMod 7, x ≠ 0 → x ∈ ({1, 2, 4} : Finset (ZMod 7)) ∨
        x ∈ ({3, 5, 6} : Finset (ZMod 7))) k k.ne_zero
    rcases this with h | h
    · left; change eta w (k • _) = _; rw [smul_units, sets.1 _ h]
    · right; change eta w (k • _) = _; rw [smul_units, sets.2.1 _ h]
  · rintro (rfl | rfl)
    · exact ⟨1, by change eta w ((1 : (ZMod 7)ˣ) • _) = _; rw [one_smul]⟩
    · refine ⟨Units.mk0 3 (by decide), ?_⟩
      change eta w (_ • _) = _
      rw [smul_units, Units.val_mk0, sets.2.1 3 (by decide)]

/-- The sum and the product of `η` and `η'`. -/
theorem sum_product (hz : IsPrimitiveRoot z 7) :
    (z + z ^ 2 + z ^ 4) + (z ^ 3 + z ^ 5 + z ^ 6) = -1 ∧
    (z + z ^ 2 + z ^ 4) * (z ^ 3 + z ^ 5 + z ^ 6) = 2 ∧
    (z + z ^ 2 + z ^ 4) ^ 2 + (z + z ^ 2 + z ^ 4) + 2 = 0 := by
  have h7 := hz.pow_eq_one
  have h := hz.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have s : (z + z ^ 2 + z ^ 4) + (z ^ 3 + z ^ 5 + z ^ 6) = -1 := by linear_combination h
  -- Three of the nine terms are 1, and the others are `ζ, …, ζ⁶`.
  have p : (z + z ^ 2 + z ^ 4) * (z ^ 3 + z ^ 5 + z ^ 6) = 2 := by
    linear_combination (3 + z + z ^ 2 + z ^ 3) * h7 + h
  exact ⟨s, p, by linear_combination (z + z ^ 2 + z ^ 4) * s - p⟩

/-- `Im η = sin(2π/7) + sin(4π/7) - sin(π/7) > 0`, so `η = (-1 + √-7)/2` with `√-7 = i√7`. -/
theorem value : let ζ := Complex.exp (2 * Real.pi * Complex.I / 7)
    (ζ + ζ ^ 2 + ζ ^ 4).im =
      Real.sin (2 * Real.pi / 7) + Real.sin (4 * Real.pi / 7) - Real.sin (Real.pi / 7) ∧
    Real.sin (Real.pi / 7) < Real.sin (2 * Real.pi / 7) ∧ 0 < (ζ + ζ ^ 2 + ζ ^ 4).im ∧
    ζ + ζ ^ 2 + ζ ^ 4 = (-1 + Complex.I * ((√7 : ℝ) : ℂ)) / 2 := by
  intro ζ
  have hz : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  have hπ := Real.pi_pos
  have im (n : ℕ) : (ζ ^ n).im = Real.sin (n * (2 * Real.pi / 7)) := by
    rw [← Complex.exp_natCast_mul,
      show (n : ℂ) * (2 * Real.pi * Complex.I / 7) = ((n * (2 * Real.pi / 7) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im]
  have e : (ζ + ζ ^ 2 + ζ ^ 4).im =
      Real.sin (2 * Real.pi / 7) + Real.sin (4 * Real.pi / 7) - Real.sin (Real.pi / 7) := by
    have h1 := im 1
    rw [pow_one] at h1
    rw [Complex.add_im, Complex.add_im, h1, im 2, im 4]
    have : Real.sin ((4 : ℕ) * (2 * Real.pi / 7)) = -Real.sin (Real.pi / 7) := by
      rw [← Real.sin_add_pi]; congr 1; push_cast; ring
    rw [this]
    push_cast
    rw [one_mul, show 2 * (2 * Real.pi / 7) = 4 * Real.pi / 7 by ring]; ring
  have lt : Real.sin (Real.pi / 7) < Real.sin (2 * Real.pi / 7) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have pos : 0 < (ζ + ζ ^ 2 + ζ ^ 4).im := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := 4 * Real.pi / 7) (by linarith) (by linarith)
    rw [e]; linarith
  refine ⟨e, lt, pos, ?_⟩
  have r : ((√7 : ℝ) : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have q : (2 * (ζ + ζ ^ 2 + ζ ^ 4) + 1) ^ 2 = (Complex.I * ((√7 : ℝ) : ℂ)) ^ 2 := by
    rw [mul_pow, r, Complex.I_sq]
    linear_combination 4 * (sum_product hz).2.2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with h | h
  · linear_combination h / 2
  · have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
      at this pos
    have := Real.sqrt_nonneg 7
    linarith

/-- The degree of `η` is 2. -/
theorem degree_eta_two (hz : IsPrimitiveRoot z 7) : finrank ℚ ℚ⟮z + z ^ 2 + z ^ 4⟯ = 2 := by
  have h := (degree_eta hz (units {1, 2, 4})).2.1
  rw [(etas _).1, (etas _).1, images_eta hz] at h
  rw [h]
  refine Set.ncard_pair fun e => ?_
  rw [← (etas _).1, ← (etas _).2.1] at e
  have := congrArg (algebraMap ℚ⟮z⟯ ℂ) e
  simp only [eta, map_sum, map_pow] at this
  have := eta_injective hz this
  exact absurd this (by decide)

/-- The sum `ζ + ζ² + ζ³` has six different images and the degree 6. -/
theorem other (hz : IsPrimitiveRoot z 7) :
    let w := AdjoinSimple.gen ℚ z
    (Set.range fun σ : Gal(ℚ⟮z⟯/ℚ) => σ (w + w ^ 2 + w ^ 3)).ncard = 6 ∧
      finrank ℚ ℚ⟮z + z ^ 2 + z ^ 3⟯ = 6 := by
  intro w
  obtain ⟨-, h1, h2⟩ := degree_eta hz (units {1, 2, 3})
  rw [(etas _).2.2] at h1 h2
  rw [(etas _).2.2] at h1
  have st : MulAction.stabilizer (ZMod 7)ˣ (units {1, 2, 3}) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun k hk => ?_
    have hk := MulAction.mem_stabilizer_iff.mp hk
    rw [smul_units] at hk
    -- The set of the units determines the set of the classes, as 0 is in neither.
    have inj : ∀ S : Finset (ZMod 7), (∃ k : (ZMod 7)ˣ, S = times k {1, 2, 3}) →
        (units S).image Units.val = S := by
      rintro _ ⟨k, rfl⟩; revert k; decide
    have e : times k {1, 2, 3} = times 1 {1, 2, 3} := by
      rw [← inj _ ⟨k, rfl⟩, hk]; decide
    exact Units.ext (sets.2.2 k k.ne_zero 1 (by decide) e)
  rw [st, Subgroup.index_bot, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h2
  have h2 : finrank ℚ ℚ⟮z + z ^ 2 + z ^ 3⟯ = 6 := h2.trans (by decide)
  exact ⟨h1.symm.trans h2, h2⟩

/-! ### Eight corners -/

theorem sqrt_two_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `e^(2πi/8) = (√2 + √2 i)/2`. -/
theorem corner : Complex.exp (2 * Real.pi * Complex.I / 8) =
    (((√2 : ℝ) : ℂ) + ((√2 : ℝ) : ℂ) * Complex.I) / 2 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 8 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

/-- The orbit sums, and `ζ² = i`. -/
theorem sums : let ζ := Complex.exp (2 * Real.pi * Complex.I / 8)
    ζ + ζ ^ 7 = ((√2 : ℝ) : ℂ) ∧ ζ + ζ ^ 3 = Complex.I * ((√2 : ℝ) : ℂ) ∧ ζ + ζ ^ 5 = 0 ∧
      ζ ^ 2 = Complex.I := by
  intro ζ
  have h : ζ = (((√2 : ℝ) : ℂ) + ((√2 : ℝ) : ℂ) * Complex.I) / 2 := corner
  have r := sqrt_two_sq
  have i := Complex.I_sq
  have h2 : ζ ^ 2 = Complex.I := by
    rw [h]
    linear_combination (1 + 2 * Complex.I + Complex.I ^ 2) / 4 * r + i / 2
  have h4 : ζ ^ 4 = -1 := by linear_combination (ζ ^ 2 + Complex.I) * h2 + i
  have h3 : ζ ^ 3 = Complex.I * ζ := by linear_combination ζ * h2
  refine ⟨?_, ?_, by linear_combination ζ * h4, h2⟩
  · have : ζ + ζ ^ 7 = ζ - Complex.I * ζ := by linear_combination ζ ^ 3 * h4 - h3
    rw [this, h]
    linear_combination -((√2 : ℝ) : ℂ) / 2 * i
  · rw [h3, h]
    linear_combination ((√2 : ℝ) : ℂ) / 2 * i

/-- The automorphisms of `ℚ(ζ)` multiply the exponents by 1, 3, 5, 7, each of these occurs once, and
each automorphism has the square 1. So there are three subgroups with two elements. -/
theorem automorphisms (hz : IsPrimitiveRoot z 8) :
    let w := AdjoinSimple.gen ℚ z
    (∀ σ : Gal(ℚ⟮z⟯/ℚ), ∃ k ∈ ({1, 3, 5, 7} : Finset ℕ), σ w = w ^ k) ∧
    (∀ k ∈ ({1, 3, 5, 7} : Finset ℕ), ∃! σ : Gal(ℚ⟮z⟯/ℚ), σ w = w ^ k) ∧
    (∀ σ : Gal(ℚ⟮z⟯/ℚ), σ ^ 2 = 1) ∧
    Nat.card {H : Subgroup Gal(ℚ⟮z⟯/ℚ) // Nat.card H = 2} = 3 ∧
    ∀ σ : Gal(ℚ⟮z⟯/ℚ), σ w = w ^ 5 → σ (w ^ 2) = w ^ 2 := by
  intro w
  obtain ⟨-, -, e, he⟩ := Galois.Cyclotomic.extension hz
  have w8 : w ^ 8 = 1 := Subtype.ext hz.pow_eq_one
  have sq (σ : Gal(ℚ⟮z⟯/ℚ)) : σ ^ 2 = 1 := e.injective (by
    rw [map_pow, map_one]; exact (by decide : ∀ u : (ZMod 8)ˣ, u ^ 2 = 1) _)
  have ext (σ τ : Gal(ℚ⟮z⟯/ℚ)) (h : σ w = τ w) : σ = τ := by
    have : (σ : ℚ⟮z⟯ →ₐ[ℚ] ℚ⟮z⟯) = τ := algHom_ext_of_eq_adjoin ℚ rfl (by
      rintro _ rfl; exact h)
    exact AlgEquiv.ext fun x => DFunLike.congr_fun this x
  refine ⟨fun σ => ⟨_, (by decide : ∀ u : (ZMod 8)ˣ, (u : ZMod 8).val ∈ ({1, 3, 5, 7} : Finset ℕ))
    (e σ), he σ⟩, fun k hk => ?_, sq, three_subgroups ?_ sq, fun σ hσ => ?_⟩
  · obtain ⟨u, hu⟩ := (by decide : ∀ k ∈ ({1, 3, 5, 7} : Finset ℕ),
      ∃ u : (ZMod 8)ˣ, (u : ZMod 8).val = k) k hk
    have h : e.symm u w = w ^ k := by rw [he, e.apply_symm_apply, hu]
    exact ⟨e.symm u, h, fun τ hτ => ext _ _ (hτ.trans h.symm)⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; decide
  · rw [map_pow, hσ]
    linear_combination w ^ 2 * w8

/-- The fields of degree 2 in the field of the octagon. -/
theorem octagon_fields (M : IntermediateField ℚ ℂ) :
    (M ≤ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / 8)⟯ ∧ finrank ℚ M = 2) ↔
      M = ℚ⟮((√2 : ℝ) : ℂ)⟯ ∨ M = ℚ⟮Complex.I * ((√2 : ℝ) : ℂ)⟯ ∨ M = ℚ⟮Complex.I⟯ := by
  have hz : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 8)) 8 := by
    have := Complex.isPrimitiveRoot_exp 8 (by norm_num)
    exact_mod_cast this
  obtain ⟨s1, s2, -, s4⟩ := sums
  have hw := mem_adjoin_simple_self ℚ (Complex.exp (2 * Real.pi * Complex.I / 8))
  have h1 : ((√2 : ℝ) : ℂ) ^ 2 = ((2 : ℚ) : ℂ) := by rw [sqrt_two_sq]; norm_num
  have h2 : (Complex.I * ((√2 : ℝ) : ℂ)) ^ 2 = ((-2 : ℚ) : ℂ) := by
    rw [mul_pow, sqrt_two_sq, Complex.I_sq]; norm_num
  have h3 : Complex.I ^ 2 = ((-1 : ℚ) : ℂ) := by rw [Complex.I_sq]; norm_num
  have n1 : ¬ IsSquare (2 : ℚ) := by norm_num
  have n2 : ¬ IsSquare (-2 : ℚ) := by norm_num
  have n3 : ¬ IsSquare (-1 : ℚ) := by norm_num
  refine three_fields hz (by rw [Nat.card_eq_fintype_card]; decide) (by decide)
    ⟨adjoin_simple_le_iff.mpr ?_, degree_two h1 n1⟩ ⟨adjoin_simple_le_iff.mpr ?_, degree_two h2 n2⟩
    ⟨adjoin_simple_le_iff.mpr ?_, degree_two h3 n3⟩ (field_ne h1 h2 n1 n2 (by norm_num))
    (field_ne h1 h3 n1 n3 (by norm_num)) (field_ne h2 h3 n2 n3 (by norm_num)) M
  · rw [← s1]; exact add_mem hw (pow_mem hw 7)
  · rw [← s2]; exact add_mem hw (pow_mem hw 3)
  · have := pow_mem hw 2
    rwa [s4] at this

/-- The three fields of the octagon are different. -/
theorem octagon_ne : ℚ⟮((√2 : ℝ) : ℂ)⟯ ≠ ℚ⟮Complex.I * ((√2 : ℝ) : ℂ)⟯ ∧
    ℚ⟮((√2 : ℝ) : ℂ)⟯ ≠ ℚ⟮Complex.I⟯ ∧ ℚ⟮Complex.I * ((√2 : ℝ) : ℂ)⟯ ≠ ℚ⟮Complex.I⟯ := by
  have h1 : ((√2 : ℝ) : ℂ) ^ 2 = ((2 : ℚ) : ℂ) := by rw [sqrt_two_sq]; norm_num
  have h2 : (Complex.I * ((√2 : ℝ) : ℂ)) ^ 2 = ((-2 : ℚ) : ℂ) := by
    rw [mul_pow, sqrt_two_sq, Complex.I_sq]; norm_num
  have h3 : Complex.I ^ 2 = ((-1 : ℚ) : ℂ) := by rw [Complex.I_sq]; norm_num
  exact ⟨field_ne h1 h2 (by norm_num) (by norm_num) (by norm_num),
    field_ne h1 h3 (by norm_num) (by norm_num) (by norm_num),
    field_ne h2 h3 (by norm_num) (by norm_num) (by norm_num)⟩

/-- `fld.between.eg-heptagon`. First `ζ = e^(2πi/7)`: the products of the sets of exponents, the two
images of `η = ζ + ζ² + ζ⁴`, the sum and the product of them, the equation and the value of `η` with
the sign, the degree 2, the independence of `ζ, …, ζ⁶`, and the six images and the degree 6 of
`ζ + ζ² + ζ³`. Then `ζ = e^(2πi/8)`: the automorphisms, the three subgroups with two elements, the
orbit sums, `ζ² = i`, and the three fields of degree 2. -/
theorem heptagon :
    (let ζ := Complex.exp (2 * Real.pi * Complex.I / 7)
      let w := AdjoinSimple.gen ℚ ζ
      ((∀ k ∈ ({1, 2, 4} : Finset (ZMod 7)), times k {1, 2, 4} = {1, 2, 4}) ∧
        (∀ k ∈ ({3, 5, 6} : Finset (ZMod 7)), times k {1, 2, 4} = {3, 5, 6}) ∧
        ∀ k ≠ 0, ∀ l ≠ 0, times k {1, 2, 3} = times l {1, 2, 3} → k = l) ∧
      (Set.range fun σ : Gal(ℚ⟮ζ⟯/ℚ) => σ (w + w ^ 2 + w ^ 4)) =
        {w + w ^ 2 + w ^ 4, w ^ 3 + w ^ 5 + w ^ 6} ∧
      ((ζ + ζ ^ 2 + ζ ^ 4) + (ζ ^ 3 + ζ ^ 5 + ζ ^ 6) = -1 ∧
        (ζ + ζ ^ 2 + ζ ^ 4) * (ζ ^ 3 + ζ ^ 5 + ζ ^ 6) = 2 ∧
        (ζ + ζ ^ 2 + ζ ^ 4) ^ 2 + (ζ + ζ ^ 2 + ζ ^ 4) + 2 = 0) ∧
      ((ζ + ζ ^ 2 + ζ ^ 4).im =
          Real.sin (2 * Real.pi / 7) + Real.sin (4 * Real.pi / 7) - Real.sin (Real.pi / 7) ∧
        Real.sin (Real.pi / 7) < Real.sin (2 * Real.pi / 7) ∧ 0 < (ζ + ζ ^ 2 + ζ ^ 4).im ∧
        ζ + ζ ^ 2 + ζ ^ 4 = (-1 + Complex.I * ((√7 : ℝ) : ℂ)) / 2) ∧
      finrank ℚ ℚ⟮ζ + ζ ^ 2 + ζ ^ 4⟯ = 2 ∧
      (LinearIndependent ℚ fun i : Fin 6 => ζ ^ (i.1 + 1)) ∧
      (Set.range fun σ : Gal(ℚ⟮ζ⟯/ℚ) => σ (w + w ^ 2 + w ^ 3)).ncard = 6 ∧
      finrank ℚ ℚ⟮ζ + ζ ^ 2 + ζ ^ 3⟯ = 6) ∧
    (let ζ := Complex.exp (2 * Real.pi * Complex.I / 8)
      let w := AdjoinSimple.gen ℚ ζ
      ((∀ σ : Gal(ℚ⟮ζ⟯/ℚ), ∃ k ∈ ({1, 3, 5, 7} : Finset ℕ), σ w = w ^ k) ∧
        (∀ k ∈ ({1, 3, 5, 7} : Finset ℕ), ∃! σ : Gal(ℚ⟮ζ⟯/ℚ), σ w = w ^ k) ∧
        (∀ σ : Gal(ℚ⟮ζ⟯/ℚ), σ ^ 2 = 1) ∧
        Nat.card {H : Subgroup Gal(ℚ⟮ζ⟯/ℚ) // Nat.card H = 2} = 3 ∧
        ∀ σ : Gal(ℚ⟮ζ⟯/ℚ), σ w = w ^ 5 → σ (w ^ 2) = w ^ 2) ∧
      (ζ + ζ ^ 7 = ((√2 : ℝ) : ℂ) ∧ ζ + ζ ^ 3 = Complex.I * ((√2 : ℝ) : ℂ) ∧ ζ + ζ ^ 5 = 0 ∧
        ζ ^ 2 = Complex.I) ∧
      (∀ M : IntermediateField ℚ ℂ, (M ≤ ℚ⟮ζ⟯ ∧ finrank ℚ M = 2) ↔
        M = ℚ⟮((√2 : ℝ) : ℂ)⟯ ∨ M = ℚ⟮Complex.I * ((√2 : ℝ) : ℂ)⟯ ∨ M = ℚ⟮Complex.I⟯) ∧
      ℚ⟮((√2 : ℝ) : ℂ)⟯ ≠ ℚ⟮Complex.I * ((√2 : ℝ) : ℂ)⟯ ∧
      ℚ⟮((√2 : ℝ) : ℂ)⟯ ≠ ℚ⟮Complex.I⟯ ∧ ℚ⟮Complex.I * ((√2 : ℝ) : ℂ)⟯ ≠ ℚ⟮Complex.I⟯) := by
  have h7 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 7)) 7 := by
    have := Complex.isPrimitiveRoot_exp 7 (by norm_num)
    exact_mod_cast this
  have h8 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 8)) 8 := by
    have := Complex.isPrimitiveRoot_exp 8 (by norm_num)
    exact_mod_cast this
  exact ⟨⟨sets, images_eta h7, sum_product h7, value, degree_eta_two h7, independent h7, other h7⟩,
    automorphisms h8, sums, octagon_fields, octagon_ne⟩

end Arche.Lessons.Next.N3Between.Heptagon
