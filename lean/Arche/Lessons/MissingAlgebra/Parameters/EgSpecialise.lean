import Arche.Lessons.MissingAlgebra.KroneckerWeber.Cubics
import Arche.Lessons.Galois.Cubic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # One family without exceptions and one with many (`fld.parameter.eg-specialise`) -/

namespace Arche.Lessons.MissingAlgebra.Parameters.EgSpecialise

open Polynomial Module

/-! ### Square roots -/

section
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem square_irreducible {t : K} (h : ¬ IsSquare t) : Irreducible (X ^ 2 - C t) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb => h ⟨b, by rw [← hb, sq]⟩

theorem square_group {t : K} (h : ¬ IsSquare t) : Nat.card (X ^ 2 - C t).Gal = 2 := by
  have hirr := square_irreducible h
  rw [Gal.card_of_separable hirr.separable]
  exact finrank_of_isSplittingField_X_pow_sub_C
    ⟨-1, (mem_primitiveRoots two_pos).2 (IsPrimitiveRoot.neg_one 0 (by norm_num))⟩ hirr _

omit [CharZero K] in
theorem split_group {f : K[X]} (h : f.Splits) : Nat.card f.Gal = 1 := by
  have := Gal.uniqueGalOfSplits f h
  exact Nat.card_unique

end

theorem t_not_square : ¬ IsSquare (RatFunc.X : RatFunc ℚ) := by
  rintro ⟨r, hr⟩
  have h0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact RatFunc.X_ne_zero hr
  have := congrArg RatFunc.intDegree hr
  rw [RatFunc.intDegree_X, RatFunc.intDegree_mul h0 h0] at this
  omega

theorem square_reducible {a : ℕ} (ha : 0 < a) :
    ¬ Irreducible (X ^ 2 - C (a : ℚ)) ↔ IsSquare a := by
  constructor
  · intro h
    by_contra hs
    exact h (square_irreducible fun h => hs (by simpa using h))
  · rintro ⟨b, rfl⟩ h
    have h1 : (X ^ 2 - C ((b * b : ℕ) : ℚ)) = (X - C (b : ℚ)) * (X + C (b : ℚ)) := by
      rw [Nat.cast_mul, C_mul]; ring
    rw [h1] at h
    rcases h.isUnit_or_isUnit rfl with h | h
    · exact not_isUnit_X_sub_C _ h
    · rw [← sub_neg_eq_add, ← C_neg] at h; exact not_isUnit_X_sub_C _ h

/-- The number of squares up to `N`. -/
theorem count_squares (N : ℕ) :
    ((Finset.Icc 1 N).filter fun a => IsSquare a).card = Nat.sqrt N := by
  have : (Finset.Icc 1 N).filter (fun a => IsSquare a) =
      (Finset.Icc 1 (Nat.sqrt N)).image fun b => b * b := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, b, rfl⟩
      exact ⟨b, ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h1, Nat.le_sqrt.2 h2⟩, rfl⟩
    · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos h1 h1, Nat.le_sqrt.1 h2⟩, b, rfl⟩
  rw [this, Finset.card_image_of_injective _ fun x y h => Nat.mul_self_inj.1 h]
  simp

/-- No exponent `δ > 1/2` bounds the number of the squares. -/
theorem best_exponent {δ : ℝ} (hδ : 1 / 2 < δ) :
    ¬ ∃ c : ℝ, ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter fun a => IsSquare a).card : ℝ) ≤ c * (N : ℝ) ^ (1 - δ) := by
  rintro ⟨c, hc⟩
  -- at `N = k²` the bound says `k^(2δ - 1) ≤ c`
  have h (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) ^ (2 * δ - 1) ≤ c := by
    have h1 := hc (k ^ 2) (Nat.one_le_pow _ _ hk)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [count_squares, Nat.sqrt_eq', Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le] at h1
    have h2 : (k : ℝ) = k ^ (2 * δ - 1) * k ^ (((2 : ℕ) : ℝ) * (1 - δ)) := by
      rw [← Real.rpow_add hk0]; push_cast; ring_nf; simp
    have h3 : (0 : ℝ) < k ^ (((2 : ℕ) : ℝ) * (1 - δ)) := Real.rpow_pos_of_pos hk0 _
    exact le_of_mul_le_mul_right (h2 ▸ h1) h3
  have ht := (tendsto_rpow_atTop (show 0 < 2 * δ - 1 by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk1, hk⟩ := ((ht.eventually_gt_atTop c).and (Filter.eventually_ge_atTop 1)).exists
  exact absurd (h k hk) (not_le.2 hk1)

/-! ### A cubic family -/

section
variable {K : Type*} [Field K]

/-- The polynomial `x³ - t x² - (t + 3) x - 1`. -/
noncomputable def cub (t : K) : K[X] := X ^ 3 - C t * X ^ 2 - C (t + 3) * X - C 1

theorem cub_eq (t : K) : cub t = C 1 * X ^ 3 + C (-t) * X ^ 2 + C (-(t + 3)) * X + C (-1) := by
  simp only [cub, map_neg, map_one]; ring

theorem cub_deg (t : K) : (cub t).natDegree = 3 := by
  rw [cub_eq]; exact natDegree_cubic one_ne_zero

theorem cub_monic (t : K) : (cub t).Monic := by
  rw [cub_eq]; exact leadingCoeff_cubic one_ne_zero

theorem cub_discr (t : K) : (cub t).discr = (t ^ 2 + 3 * t + 9) ^ 2 := by
  rw [discr_of_degree_eq_three
    ((degree_eq_iff_natDegree_eq (cub_monic t).ne_zero).2 (cub_deg t)), cub_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

/-- If `x³ - t x² - (t + 3) x - 1` is irreducible, its group is cyclic of order `3`, because the
discriminant is a square. -/
theorem cub_group [CharZero K] {t : K} (h : Irreducible (cub t)) :
    Nat.card (cub t).Gal = 3 ∧ IsCyclic (cub t).Gal := by
  let L := (cub t).SplittingField
  have hsep := h.separable
  have hs : ((cub t).map (algebraMap K L)).Splits := SplittingField.splits _
  have hcard : Fintype.card ((cub t).rootSet L) = 3 := by
    rw [card_rootSet_eq_natDegree hsep hs, cub_deg]
  let e : Fin 3 ≃ (cub t).rootSet L := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨D, hD, h1, -⟩ := Galois.Cubic.criterion (L := L) (cub t) h hsep (cub_deg t)
    (cub_monic t) two_ne_zero e
  refine h1 ⟨t ^ 2 + 3 * t + 9, (algebraMap K L).injective ?_⟩
  -- the discriminant of the roots
  have hinj : Function.Injective fun i => (e i : L) := Subtype.val_injective.comp e.injective
  have hr (i) : (e i : L) ^ 3 - algebraMap K L t * (e i : L) ^ 2 -
      (algebraMap K L t + 3) * (e i : L) - 1 = 0 := by
    have := (mem_rootSet.1 (e i).2).2
    simpa [cub, map_ofNat] using this
  have h01 := sub_ne_zero.2 (hinj.ne (show (0 : Fin 3) ≠ 1 by decide))
  have h02 := sub_ne_zero.2 (hinj.ne (show (0 : Fin 3) ≠ 2 by decide))
  have h12 := sub_ne_zero.2 (hinj.ne (show (1 : Fin 3) ≠ 2 by decide))
  rw [hD, Galois.Cubic.delta]
  simp only [map_mul, map_add, map_pow, map_ofNat]
  have r0 := hr 0; have r1 := hr 1; have r2 := hr 2
  generalize (e 0 : L) = x at *
  generalize (e 1 : L) = y at *
  generalize (e 2 : L) = z at *
  generalize algebraMap K L t = s at *
  have k1 : x ^ 2 + x * y + y ^ 2 - s * (x + y) - (s + 3) = 0 :=
    mul_left_cancel₀ h01 (by linear_combination r0 - r1)
  have k2 : x ^ 2 + x * z + z ^ 2 - s * (x + z) - (s + 3) = 0 :=
    mul_left_cancel₀ h02 (by linear_combination r0 - r2)
  have k3 : x + y + z = s := by
    have : x + y + z - s = 0 := mul_left_cancel₀ h12 (by linear_combination k1 - k2)
    linear_combination this
  have k4 : x * y + x * z + y * z = -(s + 3) := by
    subst k3; linear_combination -k1
  have k5 : x * y * z = 1 := by
    linear_combination r0 - x ^ 2 * k3 + x * k4
  have key : ((x - y) * (x - z) * (y - z)) ^ 2 =
      (x + y + z) ^ 2 * (x * y + x * z + y * z) ^ 2 - 4 * (x * y + x * z + y * z) ^ 3 -
        4 * (x + y + z) ^ 3 * (x * y * z) +
        18 * (x + y + z) * (x * y + x * z + y * z) * (x * y * z) - 27 * (x * y * z) ^ 2 := by ring
  rw [key, k3, k4, k5]; ring

end

theorem cub_int (a : ℤ) : cub (a : ℚ) = KroneckerWeber.Cubics.f a := by
  simp [cub, KroneckerWeber.Cubics.f]

/-- Over `ℚ(t)` the polynomial is irreducible too: a root would be a unit of `ℚ[t]`. -/
theorem cub_generic : Irreducible (cub (RatFunc.X : RatFunc ℚ)) := by
  refine (cub_monic _).irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [cub_deg]; norm_num)
    (by rw [cub_deg]) |>.2 ?_
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have h := (mem_roots (cub_monic _).ne_zero).1 hr
  have h : r ^ 3 - RatFunc.X * r ^ 2 - (RatFunc.X + 3) * r - 1 = 0 := by simpa [cub] using h
  have hint : IsIntegral ℚ[X] r := by
    refine ⟨X ^ 3 - C X * X ^ 2 - C (X + 3) * X - C 1, ?_, ?_⟩
    · have : (X ^ 3 - C X * X ^ 2 - C (X + 3) * X - C 1 : ℚ[X][X]) =
          C 1 * X ^ 3 + C (-X) * X ^ 2 + C (-(X + 3)) * X + C (-1) := by
        simp only [map_neg, map_one]; ring
      rw [this]; exact leadingCoeff_cubic one_ne_zero
    · simpa [RatFunc.algebraMap_X, map_ofNat] using h
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hp : p ^ 3 - X * p ^ 2 - (X + 3) * p - 1 = 0 :=
    IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa [RatFunc.algebraMap_X, map_ofNat] using h)
  have hu : IsUnit p := IsUnit.of_mul_eq_one (p ^ 2 - X * p - (X + 3)) (by linear_combination hp)
  obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.1 hu
  have e0 := congrArg (eval 0) hp
  have e1 := congrArg (eval 1) hp
  simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_add, eval_one, eval_zero,
    eval_ofNat] at e0 e1
  have hc : c * (c + 1) = 0 := by linear_combination e0 - e1
  rcases mul_eq_zero.1 hc with rfl | hc
  · norm_num at e0
  · rw [eq_neg_of_add_eq_zero_left hc] at e0; norm_num at e0

/-! ### A caution -/

/-- The splitting field of `x² - a` consists of the numbers `u + v√a`. -/
theorem elements (a : ℚ) : ∃ α : (X ^ 2 - C a).SplittingField, α ^ 2 = algebraMap ℚ _ a ∧
    ∀ β, ∃ u v : ℚ, β = algebraMap ℚ _ u + algebraMap ℚ _ v * α := by
  let L := (X ^ 2 - C a).SplittingField
  have hroot (α : L) : aeval α (X ^ 2 - C a) = 0 ↔ α ^ 2 = algebraMap ℚ L a := by
    simp [sub_eq_zero]
  obtain ⟨α, hα⟩ : ∃ α : L, aeval α (X ^ 2 - C a) = 0 := by
    have h := (SplittingField.splits (X ^ 2 - C a)).exists_eval_eq_zero (by
      rw [degree_map, degree_X_pow_sub_C two_pos]; norm_num)
    obtain ⟨α, h⟩ := h
    exact ⟨α, by rwa [eval_map_algebraMap] at h⟩
  have hα := (hroot α).1 hα
  refine ⟨α, hα, fun β => ?_⟩
  have hβ : β ∈ Algebra.adjoin ℚ ((X ^ 2 - C a).rootSet L) := by
    rw [SplittingField.adjoin_rootSet]; trivial
  induction hβ using Algebra.adjoin_induction with
  | mem β hβ =>
    have h := (hroot β).1 (mem_rootSet.1 hβ).2
    rw [← hα, sq_eq_sq_iff_eq_or_eq_neg] at h
    rcases h with rfl | rfl
    · exact ⟨0, 1, by simp⟩
    · exact ⟨0, -1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨u', v', rfl⟩ := hy
    exact ⟨u + u', v + v', by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨u', v', rfl⟩ := hy
    exact ⟨u * u' + v * v' * a, u * v' + v * u', by
      simp only [map_add, map_mul]; rw [← hα]; ring⟩

theorem square_or {a b : ℕ}
    (φ : (X ^ 2 - C (b : ℚ)).SplittingField →ₐ[ℚ] (X ^ 2 - C (a : ℚ)).SplittingField) :
    IsSquare b ∨ IsSquare (a * b) := by
  obtain ⟨α, hα, hall⟩ := elements (a : ℚ)
  obtain ⟨β, hβ, -⟩ := elements (b : ℚ)
  obtain ⟨u, v, huv⟩ := hall (φ β)
  let L := (X ^ 2 - C (a : ℚ)).SplittingField
  have hinj := (algebraMap ℚ L).injective
  have h1 : (algebraMap ℚ L u + algebraMap ℚ L v * α) ^ 2 = algebraMap ℚ L b := by
    rw [← huv, ← map_pow, hβ, AlgHom.commutes]
  have h2 : algebraMap ℚ L (2 * u * v) * α = algebraMap ℚ L (b - u ^ 2 - v ^ 2 * a) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    rw [← h1, ← hα]; ring
  have key : IsSquare (b : ℚ) ∨ IsSquare ((a * b : ℕ) : ℚ) := by
    by_cases h0 : 2 * u * v = 0
    · rw [h0, map_zero, zero_mul, eq_comm, ← map_zero (algebraMap ℚ L)] at h2
      have h3 := hinj h2
      rcases mul_eq_zero.1 h0 with h0 | rfl
      · have : u = 0 := by linarith
        subst this
        exact Or.inr ⟨v * a, by push_cast; linear_combination (a : ℚ) * h3⟩
      · exact Or.inl ⟨u, by linear_combination h3⟩
    · -- `√a` is rational, and so is `√b`
      have h3 : α = algebraMap ℚ L ((b - u ^ 2 - v ^ 2 * a) / (2 * u * v)) := by
        rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).2 h0), mul_comm, h2]
      refine Or.inl ⟨u + v * ((b - u ^ 2 - v ^ 2 * a) / (2 * u * v)), hinj ?_⟩
      rw [← h1, h3, ← map_mul, ← map_add, ← map_pow]; congr 1; ring
  simpa only [Rat.isSquare_natCast_iff] using key

/-- Different squarefree numbers give different fields. -/
theorem fields_differ {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hab : a ≠ b) :
    IsEmpty ((X ^ 2 - C (a : ℚ)).SplittingField ≃ₐ[ℚ] (X ^ 2 - C (b : ℚ)).SplittingField) := by
  refine ⟨fun φ => hab ?_⟩
  have one {c : ℕ} (hc : Squarefree c) (h : IsSquare c) : c = 1 := by
    obtain ⟨d, rfl⟩ := h
    rw [Nat.isUnit_iff.1 (hc d dvd_rfl)]
  have prod (h : IsSquare (a * b)) : a = b := by
    obtain ⟨c, hc⟩ := h
    obtain ⟨k, rfl⟩ := (ha.dvd_pow_iff_dvd two_ne_zero).1 (show a ∣ c ^ 2 from
      ⟨b, by rw [sq, hc]⟩)
    have h1 : b = a * (k * k) := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha.ne_zero)
      (by rw [hc]; ring)
    have := Nat.isUnit_iff.1 (hb k (h1 ▸ dvd_mul_left _ _))
    rw [h1, this]; ring
  rcases square_or φ.symm.toAlgHom with h | h
  · rcases square_or φ.toAlgHom with h' | h'
    · rw [one ha h', one hb h]
    · rw [mul_comm] at h'; exact prod h'
  · exact prod h

/-! ### All statements -/

/-- The family `x² - t`: irreducible over `ℚ(t)` with a group of two
elements, reducible at `a > 0` exactly if `a` is a square (then the group is trivial, otherwise it
has two elements), `⌊√N⌋` exceptions up to `N`, and no exponent better than `δ = 1/2`. -/
theorem squareRoots :
    (Irreducible (X ^ 2 - C (RatFunc.X : RatFunc ℚ)) ∧
      Nat.card (X ^ 2 - C (RatFunc.X : RatFunc ℚ)).Gal = 2) ∧
    (∀ a : ℕ, 0 < a → (¬ Irreducible (X ^ 2 - C (a : ℚ)) ↔ IsSquare a) ∧
      (IsSquare a → Nat.card (X ^ 2 - C (a : ℚ)).Gal = 1) ∧
      (¬ IsSquare a → Nat.card (X ^ 2 - C (a : ℚ)).Gal = 2)) ∧
    (∀ N : ℕ, ((Finset.Icc 1 N).filter fun a => IsSquare a).card = Nat.sqrt N) ∧
    ∀ δ : ℝ, 1 / 2 < δ → ¬ ∃ c : ℝ, ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter fun a => IsSquare a).card : ℝ) ≤ c * (N : ℝ) ^ (1 - δ) := by
  refine ⟨⟨square_irreducible t_not_square, square_group t_not_square⟩,
    fun a ha => ⟨square_reducible ha, ?_, fun h => square_group fun h' => h (by simpa using h')⟩,
    count_squares, fun δ hδ => best_exponent hδ⟩
  rintro ⟨b, rfl⟩
  have h1 : (X ^ 2 - C ((b * b : ℕ) : ℚ)) = (X - C (b : ℚ)) * (X - C (-b : ℚ)) := by
    rw [Nat.cast_mul, C_mul, C_neg]; ring
  rw [h1]
  exact split_group ((Splits.X_sub_C _).mul (Splits.X_sub_C _))

/-- The family `f = x³ - t x² - (t + 3) x - 1`: its discriminant is
`(t² + 3t + 9)²`; over `ℚ(t)` and at every integer it is irreducible with a cyclic group of order
`3`; at `0` it is `x³ - 3x - 1` with the discriminant `81`; at `-3/2` it has three rational roots
and a trivial group. For different squarefree numbers `x² - a` has different fields. -/
theorem cubicFamily :
    (∀ t : ℚ, (cub t).discr = (t ^ 2 + 3 * t + 9) ^ 2) ∧
    (cub (RatFunc.X : RatFunc ℚ)).discr = (RatFunc.X ^ 2 + 3 * RatFunc.X + 9) ^ 2 ∧
    (Irreducible (cub (RatFunc.X : RatFunc ℚ)) ∧ Nat.card (cub (RatFunc.X : RatFunc ℚ)).Gal = 3 ∧
      IsCyclic (cub (RatFunc.X : RatFunc ℚ)).Gal) ∧
    (∀ a : ℤ, Irreducible (cub (a : ℚ)) ∧ Nat.card (cub (a : ℚ)).Gal = 3 ∧
      IsCyclic (cub (a : ℚ)).Gal) ∧
    (cub (0 : ℚ) = X ^ 3 - C 3 * X - C 1 ∧ (cub (0 : ℚ)).discr = 81) ∧
    (cub (-3 / 2 : ℚ) = X ^ 3 + C (3 / 2) * X ^ 2 - C (3 / 2) * X - 1 ∧
      cub (-3 / 2 : ℚ) = (X - C 1) * (X + C 2) * (X + C (1 / 2)) ∧
      Nat.card (cub (-3 / 2 : ℚ)).Gal = 1) ∧
    ∀ a b : ℕ, Squarefree a → Squarefree b → a ≠ b →
      IsEmpty ((X ^ 2 - C (a : ℚ)).SplittingField ≃ₐ[ℚ] (X ^ 2 - C (b : ℚ)).SplittingField) := by
  have hf : cub (-3 / 2 : ℚ) = (X - C 1) * (X + C 2) * (X + C (1 / 2)) := by
    have h1 : (C (-3 / 2) : ℚ[X]) = -1 - C (1 / 2) := by rw [← C_1, ← C_neg, ← C_sub]; norm_num
    have h2 : (C (-3 / 2 + 3) : ℚ[X]) = 1 + C (1 / 2) := by rw [← C_1, ← C_add]; norm_num
    have h3 : (2 * C (1 / 2) : ℚ[X]) = 1 := by
      rw [show (2 : ℚ[X]) = C 2 from rfl, ← C_mul]; norm_num
    rw [cub, h1, h2, C_1, show (C 2 : ℚ[X]) = 2 from rfl]
    linear_combination (1 - X) * h3
  refine ⟨cub_discr, cub_discr _, ⟨cub_generic, cub_group cub_generic⟩, fun a => ?_,
    ⟨by simp [cub], by rw [cub_discr]; norm_num⟩, ⟨?_, hf, ?_⟩,
    fun a b ha hb hab => fields_differ ha hb hab⟩
  · have h : Irreducible (cub (a : ℚ)) := cub_int a ▸ KroneckerWeber.Cubics.f_irreducible a
    exact ⟨h, cub_group h⟩
  · rw [cub, show (-3 / 2 : ℚ) = -(3 / 2) by norm_num, C_neg,
      show (-(3 / 2) + 3 : ℚ) = 3 / 2 by norm_num, C_1]
    ring
  · rw [hf]
    refine split_group (((Splits.X_sub_C _).mul ?_).mul ?_)
    · rw [← sub_neg_eq_add, ← C_neg]; exact Splits.X_sub_C _
    · rw [← sub_neg_eq_add, ← C_neg]; exact Splits.X_sub_C _

/-- `fld.parameter.eg-specialise`: the statements of `squareRoots` and of `cubicFamily`. -/
theorem egSpecialise :
    ((Irreducible (X ^ 2 - C (RatFunc.X : RatFunc ℚ)) ∧
      Nat.card (X ^ 2 - C (RatFunc.X : RatFunc ℚ)).Gal = 2) ∧
    (∀ a : ℕ, 0 < a → (¬ Irreducible (X ^ 2 - C (a : ℚ)) ↔ IsSquare a) ∧
      (IsSquare a → Nat.card (X ^ 2 - C (a : ℚ)).Gal = 1) ∧
      (¬ IsSquare a → Nat.card (X ^ 2 - C (a : ℚ)).Gal = 2)) ∧
    (∀ N : ℕ, ((Finset.Icc 1 N).filter fun a => IsSquare a).card = Nat.sqrt N) ∧
    ∀ δ : ℝ, 1 / 2 < δ → ¬ ∃ c : ℝ, ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter fun a => IsSquare a).card : ℝ) ≤ c * (N : ℝ) ^ (1 - δ)) ∧
    (∀ t : ℚ, (cub t).discr = (t ^ 2 + 3 * t + 9) ^ 2) ∧
    (cub (RatFunc.X : RatFunc ℚ)).discr = (RatFunc.X ^ 2 + 3 * RatFunc.X + 9) ^ 2 ∧
    (Irreducible (cub (RatFunc.X : RatFunc ℚ)) ∧ Nat.card (cub (RatFunc.X : RatFunc ℚ)).Gal = 3 ∧
      IsCyclic (cub (RatFunc.X : RatFunc ℚ)).Gal) ∧
    (∀ a : ℤ, Irreducible (cub (a : ℚ)) ∧ Nat.card (cub (a : ℚ)).Gal = 3 ∧
      IsCyclic (cub (a : ℚ)).Gal) ∧
    (cub (0 : ℚ) = X ^ 3 - C 3 * X - C 1 ∧ (cub (0 : ℚ)).discr = 81) ∧
    (cub (-3 / 2 : ℚ) = X ^ 3 + C (3 / 2) * X ^ 2 - C (3 / 2) * X - 1 ∧
      cub (-3 / 2 : ℚ) = (X - C 1) * (X + C 2) * (X + C (1 / 2)) ∧
      Nat.card (cub (-3 / 2 : ℚ)).Gal = 1) ∧
    ∀ a b : ℕ, Squarefree a → Squarefree b → a ≠ b →
      IsEmpty ((X ^ 2 - C (a : ℚ)).SplittingField ≃ₐ[ℚ] (X ^ 2 - C (b : ℚ)).SplittingField) :=
  ⟨squareRoots, cubicFamily⟩

end Arche.Lessons.MissingAlgebra.Parameters.EgSpecialise
