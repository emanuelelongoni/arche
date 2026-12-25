import Arche.Lessons.Next.N1Circle.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A real trigonometric polynomial is known by its zeros

Certifies `ring.circle.zeros.proof`, by reflection in the unit circle.
-/

namespace Arche.Lessons.Next.N1Circle.Zeros

open scoped Polynomial LaurentPolynomial ComplexConjugate
open Polynomial hiding C map_ne_zero
open LaurentPolynomial Degree

noncomputable section

/-- The reflection `a ↦ 1/ā` in the unit circle. -/
def refl (a : ℂ) : ℂ := 1 / conj a

theorem refl_refl (a : ℂ) : refl (refl a) = a := by simp [refl]

theorem refl_ne_zero {a : ℂ} (ha : a ≠ 0) : refl a ≠ 0 := by simpa [refl] using ha

theorem norm_refl (a : ℂ) : ‖refl a‖ = ‖a‖⁻¹ := by simp [refl]

theorem refl_injective : Function.Injective refl :=
  Function.LeftInverse.injective refl_refl

/-! ## Step 1 -/

/-- `(u - a)* = -ā u⁻¹ (u - 1/ā)`. -/
theorem bar_linear {a : ℂ} (ha : a ≠ 0) :
    bar (T 1 - C a) = (T 1 - C (refl a)) * (C (-conj a) * T (-1)) := by
  have h1 : (C (refl a) * C (-conj a) : A) = -1 := by
    have : refl a * -conj a = -1 := by
      have : conj a ≠ 0 := by simpa using ha
      rw [refl]
      field_simp
    rw [← map_mul, this, map_neg, map_one]
  have h2 : (T 1 * T (-1) : A) = 1 := by rw [← T_add]; simp
  rw [map_sub, bar_T, bar_C]
  linear_combination C (conj a) * h2 + T (-1) * h1 - T 1 * T (-1) * (map_neg C (conj a))

theorem ord_le {f : A} (hf : f ∈ Trig) (h0 : f ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    ord a f ≤ ord (refl a) f := by
  obtain ⟨h, hh⟩ := (pow_dvd_iff ha h0 (ord a f)).mpr le_rfl
  rw [← pow_dvd_iff (refl_ne_zero ha) h0]
  refine ⟨(C (-conj a) * T (-1)) ^ ord a f * bar h, ?_⟩
  conv_lhs => rw [← mem_trig_iff_bar.mp hf, hh, map_mul, map_pow, bar_linear ha, mul_pow, mul_assoc]

/-- Step 1. The orders of `f ∈ T` at `a` and at `1/ā` are equal. -/
theorem ord_refl {f : A} (hf : f ∈ Trig) (h0 : f ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    ord a f = ord (refl a) f :=
  le_antisymm (ord_le hf h0 ha) (by simpa [refl_refl] using ord_le hf h0 (refl_ne_zero ha))

/-! ## Step 2 -/

/-- The polynomial `uⁿ f` in `u`, for `n` the degree of `f`. -/
def poly (f : A) : ℂ[X] :=
  ∑ k ∈ Finset.range (2 * deg f + 1), monomial k (f.coeff ((k : ℤ) - deg f))

theorem poly_coeff (f : A) (k : ℕ) : (poly f).coeff k =
    if k < 2 * deg f + 1 then f.coeff ((k : ℤ) - deg f) else 0 := by
  rw [poly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_range]

theorem toLaurent_poly (f : A) : toLaurent (poly f) = f * T (deg f) := by
  conv_rhs => rw [eq_ofCoeff f, ofCoeff, Finset.sum_mul, ← ofCoeff, ← eq_ofCoeff f]
  rw [poly, map_sum]
  refine Finset.sum_nbij' (fun k : ℕ => (k : ℤ) - deg f) (fun k : ℤ => (k + deg f).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k _
    simp
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro k _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, toLaurent_C_mul_X_pow, mul_assoc, ← T_add,
      sub_add_cancel]

/-- Step 2. `uⁿ f` has the degree `2n`, the constant term is not zero, and so `uⁿ f` is a constant
times a product of `2n` factors `u - a` with `a ≠ 0`; the number of factors with a given `a` is the
order of `f` at `a`. -/
theorem product {f : A} (hf : f ∈ Trig) (h0 : f ≠ 0) : ∃ (c : ℂ) (Z : Multiset ℂ), c ≠ 0 ∧
    IsZeros f Z ∧ Z.card = 2 * deg f ∧ f * T (deg f) = C c * (Z.map fun a => T 1 - C a).prod := by
  have hlow : (poly f).coeff 0 ≠ 0 := by
    rw [poly_coeff, ite_eq_left (by omega)]
    simpa using coeff_neg_deg hf h0
  have hp0 : poly f ≠ 0 := by
    intro h
    rw [h] at hlow
    exact hlow rfl
  have hdeg : (poly f).natDegree = 2 * deg f := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [poly_coeff, ite_eq_right (by omega)]
    · rw [poly_coeff, ite_eq_left (by omega)]
      have : ((2 * deg f : ℕ) : ℤ) - deg f = deg f := by push_cast; ring
      rw [this]
      exact coeff_deg hf h0
  have hs := IsAlgClosed.splits (poly f)
  refine ⟨(poly f).leadingCoeff, (poly f).roots, Polynomial.leadingCoeff_ne_zero.mpr hp0,
    ⟨fun h => hlow ?_, fun a ha => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.isRoot_of_mem_roots h
  · rw [Polynomial.count_roots, ord_eq_rootMultiplicity ha h0 hp0 (toLaurent_poly f)]
  · rw [← hs.natDegree_eq_card_roots, hdeg]
  · conv_lhs => rw [← toLaurent_poly, hs.eq_prod_roots]
    rw [map_mul, toLaurent_C, map_multiset_prod, Multiset.map_map]
    simp

/-- A list of numbers is symmetric if `a` and `1/ā` occur equally often. -/
def Symm (Z : Multiset ℂ) : Prop := ∀ a, a ≠ 0 → Z.count a = Z.count (refl a)

theorem IsZeros.symm {f : A} (hf : f ∈ Trig) (h0 : f ≠ 0) {Z : Multiset ℂ} (hZ : IsZeros f Z) :
    Symm Z := fun a ha => by
  rw [hZ.2 a ha, hZ.2 _ (refl_ne_zero ha), ord_refl hf h0 ha]

/-- The numbers with `|a| ≠ 1` in a symmetric list come in pairs `a ≠ 1/ā`: those outside of the
circle are the reflections of those inside. -/
theorem pairs {Z : Multiset ℂ} (h0 : 0 ∉ Z) (hZ : Symm Z) :
    Z = Z.filter (fun a => ‖a‖ < 1) + (Z.filter fun a => ‖a‖ < 1).map refl +
      Z.filter fun a => ‖a‖ = 1 := by
  ext a
  by_cases ha : a = 0
  · subst ha
    have h1 : (0 : ℂ) ∉ (Z.filter fun a => ‖a‖ < 1).map refl := by
      rw [Multiset.mem_map]
      rintro ⟨b, hb, h⟩
      refine refl_ne_zero (fun hb0 => h0 ?_) h
      rw [← hb0]
      exact (Multiset.mem_filter.mp hb).1
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero_of_notMem h0,
      Multiset.count_eq_zero_of_notMem h1, Multiset.count_filter, Multiset.count_filter]
    simp [Multiset.count_eq_zero_of_notMem h0]
  · have h1 : ((Z.filter fun a => ‖a‖ < 1).map refl).count a =
        (Z.filter fun a => ‖a‖ < 1).count (refl a) := by
      conv_lhs => rw [← refl_refl a]
      exact Multiset.count_map_eq_count' _ _ refl_injective _
    have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [Multiset.count_add, Multiset.count_add, h1, Multiset.count_filter, Multiset.count_filter,
      Multiset.count_filter, norm_refl, ← hZ a ha]
    simp only [inv_lt_one₀ hn]
    rcases lt_trichotomy ‖a‖ 1 with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']

theorem even_circle {Z : Multiset ℂ} (h0 : 0 ∉ Z) (hZ : Symm Z) {n : ℕ} (hn : Z.card = 2 * n) :
    ∃ m, (Z.filter fun a => ‖a‖ = 1).card = 2 * m ∧ (Z.filter fun a => ‖a‖ < 1).card + m = n := by
  have h := congrArg Multiset.card (pairs h0 hZ)
  rw [Multiset.card_add, Multiset.card_add, Multiset.card_map] at h
  exact ⟨n - (Z.filter fun a => ‖a‖ < 1).card, by omega, by omega⟩

/-! ## Step 3 -/

theorem IsZeros.mul {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) {Z W : Multiset ℂ} (hZ : IsZeros f Z)
    (hW : IsZeros g W) : IsZeros (f * g) (Z + W) :=
  ⟨fun h => (Multiset.mem_add.mp h).elim hZ.1 hW.1, fun a ha => by
    rw [Multiset.count_add, hZ.2 a ha, hW.2 a ha, ord_mul ha hf hg]⟩

theorem isZeros_linear {a : ℂ} (ha : a ≠ 0) : IsZeros (T 1 - C a) {a} := by
  refine ⟨by simpa using ha.symm, fun b hb => ?_⟩
  rw [ord_eq_rootMultiplicity hb (linear_prime ha).ne_zero (Polynomial.X_sub_C_ne_zero a) (n := 0)
    (by rw [← linear_eq]; simp), Polynomial.rootMultiplicity_X_sub_C, Multiset.count_singleton]

theorem unit_ne_zero {c : ℂ} (hc : c ≠ 0) (k : ℤ) : (C c * T k : A) ≠ 0 :=
  (((isUnit_iff_ne_zero.mpr hc).map C).mul (isUnit_T k)).ne_zero

theorem isZeros_unit {c : ℂ} (hc : c ≠ 0) (k : ℤ) : IsZeros (C c * T k) 0 := by
  refine ⟨by simp, fun a ha => ?_⟩
  have h : ¬ 0 < ord a (C c * T k) := by
    rw [ord_pos_iff ha (unit_ne_zero hc k), map_mul, ev_C, ev_T]
    exact mul_ne_zero hc (zpow_ne_zero _ ha)
  rw [Multiset.count_zero]
  omega

/-- The right side of the two formulas shows the zeros. -/
theorem two_zeros (g : Trig) {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : (g : A) = C c * T (-1) * (T 1 - C a) * (T 1 - C b)) :
    g ≠ 0 ∧ deg g = 1 ∧ IsZeros g {a, b} := by
  have h1 := unit_ne_zero hc (-1)
  have h2 := (linear_prime ha).ne_zero
  have h3 := (linear_prime hb).ne_zero
  have h4 : (g : A) ≠ 0 := by rw [h]; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hz : IsZeros g {a, b} := by
    have := IsZeros.mul (mul_ne_zero h1 h2) h3
      (IsZeros.mul h1 h2 (isZeros_unit hc _) (isZeros_linear ha)) (isZeros_linear hb)
    rw [h]
    rwa [zero_add] at this
  obtain ⟨_, Z, _, hZ, hcard, _⟩ := product g.2 h4
  rw [hZ.unique hz] at hcard
  refine ⟨fun h0 => h4 (by rw [h0]; rfl), ?_, hz⟩
  simp at hcard
  omega

/-- Step 3, first formula: `cos((α-β)/2) - cos(t - (α+β)/2)` is
`-(u-a)(u-b) / (2 e^{i(α+β)/2} u)` for `a = e^{iα}` and `b = e^{iβ}`. -/
theorem on_circle (α β : ℝ) :
    (∀ t, val t (line (Real.cos ((α - β) / 2)) (-Real.cos ((α + β) / 2))
      (-Real.sin ((α + β) / 2))) =
        ((Real.cos ((α - β) / 2) - Real.cos (t - (α + β) / 2) : ℝ) : ℂ)) ∧
    (line (Real.cos ((α - β) / 2)) (-Real.cos ((α + β) / 2)) (-Real.sin ((α + β) / 2)) : A) =
      C (-1 / (2 * Complex.exp (((α + β) / 2 : ℝ) * Complex.I))) * T (-1) *
        (T 1 - C (Complex.exp (α * Complex.I))) * (T 1 - C (Complex.exp (β * Complex.I))) := by
  have key (t : ℝ) : val t (line (Real.cos ((α - β) / 2)) (-Real.cos ((α + β) / 2))
      (-Real.sin ((α + β) / 2))) =
        ((Real.cos ((α - β) / 2) - Real.cos (t - (α + β) / 2) : ℝ) : ℂ) := by
    rw [val_line, Real.cos_sub t]
    congr 1
    ring
  refine ⟨key, val_ext fun t => ?_⟩
  rw [key]
  simp only [map_mul, map_sub, val_C, val_T]
  set θ := (α + β) / 2 with hθ
  set δ := (α - β) / 2 with hδ
  have h1 : Complex.exp (α * Complex.I) =
      Complex.exp (θ * Complex.I) * Complex.exp (δ * Complex.I) := by
    rw [← Complex.exp_add, hθ, hδ]
    push_cast
    ring_nf
  have h2 : Complex.exp (β * Complex.I) =
      Complex.exp (θ * Complex.I) * (Complex.exp (δ * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add, hθ, hδ]
    push_cast
    ring_nf
  have h3 : ((Real.cos δ : ℝ) : ℂ) =
      (Complex.exp (δ * Complex.I) + (Complex.exp (δ * Complex.I))⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg, neg_mul]
  have h4 : ((Real.cos (t - θ) : ℝ) : ℂ) =
      (Complex.exp (t * Complex.I) * (Complex.exp (θ * Complex.I))⁻¹ +
        (Complex.exp (t * Complex.I))⁻¹ * Complex.exp (θ * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add]
    push_cast
    ring_nf
  have h5 : Complex.exp (((-1 : ℤ) : ℂ) * t * Complex.I) = (Complex.exp (t * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  have h6 : Complex.exp (((1 : ℤ) : ℂ) * t * Complex.I) = Complex.exp (t * Complex.I) := by
    push_cast
    ring_nf
  rw [Complex.ofReal_sub, h1, h2, h3, h4, h5, h6]
  have e1 := Complex.exp_ne_zero (θ * Complex.I)
  have e2 := Complex.exp_ne_zero (δ * Complex.I)
  have e3 := Complex.exp_ne_zero (t * Complex.I)
  field_simp
  ring

/-- Step 3, second formula: the function `1 + |a|² - ā u - a u⁻¹`. -/
def off (a : ℂ) : Trig :=
  ⟨C (1 + (‖a‖ : ℂ) ^ 2) - C (conj a) * T 1 - C a * T (-1), mem_trig_iff_bar.mpr (by
    simp only [map_sub, map_mul, bar_C, bar_T, map_add, map_one, map_pow, Complex.conj_ofReal,
      Complex.conj_conj, neg_neg]
    ring)⟩

/-- It is `-(ā/u) (u - a)(u - 1/ā)`. -/
theorem off_eq {a : ℂ} (ha : a ≠ 0) :
    (off a : A) = C (-conj a) * T (-1) * (T 1 - C a) * (T 1 - C (refl a)) := by
  have h1 : (C (-conj a) * C (refl a) : A) = -1 := by
    have : -conj a * refl a = -1 := by
      have : conj a ≠ 0 := by simpa using ha
      rw [refl]
      field_simp
    rw [← map_mul, this, map_neg, map_one]
  have h2 : (T 1 * T (-1) : A) = 1 := by rw [← T_add]; simp
  have h3 : (C (1 + (‖a‖ : ℂ) ^ 2) : A) = 1 - C a * C (-conj a) := by
    rw [← map_mul, ← map_one C, ← map_sub, ← Complex.mul_conj']
    congr 1
    ring
  have h4 : (C (conj a) : A) = -C (-conj a) := by rw [map_neg, neg_neg]
  change C (1 + (‖a‖ : ℂ) ^ 2) - C (conj a) * T 1 - C a * T (-1) = _
  rw [h3, h4]
  linear_combination (-(C (-conj a)) * T 1 + C a * C (-conj a) + C (-conj a) * C (refl a)) * h2 +
    (1 - C a * T (-1)) * h1

/-- Step 3. Two numbers on the circle are the zeros of an element of degree `1`. -/
theorem exists_on {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ g : Trig, g ≠ 0 ∧ deg g = 1 ∧ IsZeros g {a, b} := by
  have h (z : ℂ) (hz : ‖z‖ = 1) : Complex.exp (z.arg * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  have h1 := (on_circle a.arg b.arg).2
  rw [h a ha, h b hb] at h1
  exact ⟨_, two_zeros _ (norm_ne_zero_iff.mp (by simp [ha])) (norm_ne_zero_iff.mp (by simp [hb]))
    (div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))) h1⟩

/-- Step 3. `a` and `1/ā` are the zeros of an element of degree `1`. -/
theorem exists_off {a : ℂ} (ha : a ≠ 0) :
    ∃ g : Trig, g ≠ 0 ∧ deg g = 1 ∧ IsZeros g {a, refl a} :=
  ⟨off a, two_zeros _ ha (refl_ne_zero ha) (by simpa using ha) (off_eq ha)⟩

/-! ## Step 4 -/

/-- Step 4. `f` divides `g` in `T` if and only if the order of `f` is nowhere larger. -/
theorem dvd_iff {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) :
    f ∣ g ↔ ∀ a, a ≠ 0 → ord a f ≤ ord a g := by
  have hf0 := coe_ne_zero hf
  have hg0 := coe_ne_zero hg
  constructor
  · rintro ⟨h, rfl⟩ a ha
    rw [Subalgebra.coe_mul, ord_mul ha hf0 (coe_ne_zero (right_ne_zero_of_mul hg))]
    omega
  · intro h
    obtain ⟨c, Z, hc, hZ, _, hfZ⟩ := product f.2 hf0
    obtain ⟨d, W, _, hW, _, hgW⟩ := product g.2 hg0
    have hle : Z ≤ W := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a = 0
      · rw [ha, Multiset.count_eq_zero_of_notMem hZ.1]
        omega
      · rw [hZ.2 a ha, hW.2 a ha]
        exact h a ha
    have h1 : (f : A) ∣ g := by
      rw [← (isUnit_T (R := ℂ) (deg f : ℤ)).mul_right_dvd,
        ← (isUnit_T (R := ℂ) (deg g : ℤ)).dvd_mul_right, hfZ, hgW,
        ((isUnit_iff_ne_zero.mpr hc).map C).mul_left_dvd]
      exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).mul_left _
    obtain ⟨k, hk⟩ := h1
    have h2 : bar k = k := by
      have h3 := congrArg bar hk
      rw [map_mul, mem_trig_iff_bar.mp f.2, mem_trig_iff_bar.mp g.2, hk] at h3
      exact (mul_left_cancel₀ hf0 h3).symm
    exact ⟨⟨k, mem_trig_iff_bar.mpr h2⟩, Subtype.ext hk⟩

/-! ## Step 5 -/

theorem mul_zeros {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) {n m : ℕ} (hn : deg f = n)
    (hm : deg g = m) {Z W : Multiset ℂ} (hZ : IsZeros f Z) (hW : IsZeros g W) :
    ∃ h : Trig, h ≠ 0 ∧ deg h = n + m ∧ IsZeros h (Z + W) :=
  ⟨f * g, (mul_deg hf hg).1, by rw [(mul_deg hf hg).2, hn, hm],
    IsZeros.mul (coe_ne_zero hf) (coe_ne_zero hg) hZ hW⟩

theorem exists_one : ∃ h : Trig, h ≠ 0 ∧ deg h = 0 ∧ IsZeros h 0 := by
  refine ⟨1, one_ne_zero, ?_, ?_⟩
  · rw [← map_one (algebraMap ℝ Trig), deg_const]
  · simpa using isZeros_unit one_ne_zero 0

/-- The numbers on the circle are joined in pairs in any way. -/
theorem exists_circle (m : ℕ) : ∀ S : Multiset ℂ, (∀ a ∈ S, ‖a‖ = 1) → S.card = 2 * m →
    ∃ h : Trig, h ≠ 0 ∧ deg h = m ∧ IsZeros h S := by
  induction m with
  | zero =>
    intro S _ hS
    rw [Multiset.card_eq_zero.mp hS]
    exact exists_one
  | succ m ih =>
    intro S h1 hS
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S.card)
    obtain ⟨S₁, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.card_cons] at hS
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S₁.card)
    obtain ⟨S₂, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.card_cons] at hS
    obtain ⟨g, hg, hgd, hgz⟩ := exists_on (h1 a (by simp)) (h1 b (by simp))
    obtain ⟨f, hf, hfd, hfz⟩ := ih S₂ (fun x hx => h1 x (by simp [hx])) (by omega)
    obtain ⟨h, h2, h3, h4⟩ := mul_zeros hf hg hfd hgd hfz hgz
    refine ⟨h, h2, h3, ?_⟩
    have : S₂ + {a, b} = a ::ₘ b ::ₘ S₂ := by
      rw [add_comm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
    rwa [this] at h4

/-- The numbers inside the circle and their reflections. -/
theorem exists_inside (I : Multiset ℂ) : (∀ a ∈ I, a ≠ 0) →
    ∃ h : Trig, h ≠ 0 ∧ deg h = I.card ∧ IsZeros h (I + I.map refl) := by
  induction I using Multiset.induction_on with
  | empty => exact fun _ => by simpa using exists_one
  | cons a I ih =>
    intro h1
    obtain ⟨g, hg, hgd, hgz⟩ := exists_off (h1 a (by simp))
    obtain ⟨f, hf, hfd, hfz⟩ := ih fun x hx => h1 x (by simp [hx])
    obtain ⟨h, h2, h3, h4⟩ := mul_zeros hf hg hfd hgd hfz hgz
    refine ⟨h, h2, by rw [h3, Multiset.card_cons], ?_⟩
    have : I + I.map refl + {a, refl a} = a ::ₘ I + (a ::ₘ I).map refl := by
      rw [Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add (refl a),
        Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    rwa [this] at h4

/-- Step 5, existence. -/
theorem exists_of_symm {Z : Multiset ℂ} {n : ℕ} (h0 : 0 ∉ Z) (hn : Z.card = 2 * n) (hZ : Symm Z) :
    ∃ f : Trig, f ≠ 0 ∧ deg f = n ∧ IsZeros f Z := by
  obtain ⟨m, hm, hmn⟩ := even_circle h0 hZ hn
  obtain ⟨f, hf, hfd, hfz⟩ := exists_inside (Z.filter fun a => ‖a‖ < 1) fun a ha h =>
    h0 (h ▸ (Multiset.mem_filter.mp ha).1)
  obtain ⟨g, hg, hgd, hgz⟩ := exists_circle m (Z.filter fun a => ‖a‖ = 1)
    (fun a ha => (Multiset.mem_filter.mp ha).2) hm
  obtain ⟨h, h1, h2, h3⟩ := mul_zeros hf hg hfd hgd hfz hgz
  rw [← pairs h0 hZ] at h3
  exact ⟨h, h1, h2.trans hmn, h3⟩

/-- Step 5, uniqueness: each divides the other, and the quotient is a constant. -/
theorem unique {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) {Z : Multiset ℂ} (hfZ : IsZeros f Z)
    (hgZ : IsZeros g Z) : ∃ r : ℝ, r ≠ 0 ∧ g = r • f :=
  proportional (associated_of_dvd_dvd
    ((dvd_iff hf hg).mpr fun a ha => by rw [← hfZ.2 a ha, hgZ.2 a ha])
    ((dvd_iff hg hf).mpr fun a ha => by rw [← hfZ.2 a ha, hgZ.2 a ha]))

/-- Certifies `ring.circle.zeros.proof`. `ord a f` is the order of `f` at `a`, and `IsZeros f Z`
says that `Z` is the list of the zeros of `f` in `ℂ ∖ {0}`, counted with their orders.
(a) An `f` of degree `n` has `2n` zeros, the orders at `a` and `1/ā` are equal, and the number of
zeros on the unit circle is even. (b) A symmetric list of `2n` numbers is the list of the zeros of
an `f` of degree `n`, unique up to a constant factor. (c) Divisibility is comparison of orders. -/
theorem zeros :
    (∀ (f : Trig) (a : ℂ), f ≠ 0 → a ≠ 0 →
      IsGreatest {m : ℕ | ∃ h : A, (f : A) = (u - C a) ^ m * h} (ord a f)) ∧
    (∀ f : Trig, f ≠ 0 →
      (∃ Z, IsZeros f Z ∧ Z.card = 2 * deg f ∧ Even (Z.filter fun a => ‖a‖ = 1).card) ∧
      ∀ a, a ≠ 0 → ord a f = ord (1 / conj a) f) ∧
    (∀ (n : ℕ) (Z : Multiset ℂ), 0 ∉ Z → Z.card = 2 * n →
      (∀ a, a ≠ 0 → Z.count a = Z.count (1 / conj a)) →
      ∃ f : Trig, (f ≠ 0 ∧ deg f = n ∧ IsZeros f Z) ∧
        ∀ g : Trig, g ≠ 0 → IsZeros g Z → ∃ r : ℝ, r ≠ 0 ∧ g = r • f) ∧
    (∀ f g : Trig, f ≠ 0 → g ≠ 0 → (f ∣ g ↔ ∀ a, a ≠ 0 → ord a f ≤ ord a g)) := by
  refine ⟨fun f a hf ha => ?_, fun f hf => ⟨?_, fun a ha => ord_refl f.2 (coe_ne_zero hf) ha⟩,
    fun n Z h0 hn hZ => ?_, fun f g => dvd_iff⟩
  · exact ⟨(pow_dvd_iff ha (coe_ne_zero hf) _).mpr le_rfl,
      fun m hm => (pow_dvd_iff ha (coe_ne_zero hf) m).mp hm⟩
  · obtain ⟨_, Z, _, hZ, hcard, _⟩ := product f.2 (coe_ne_zero hf)
    obtain ⟨m, hm, _⟩ := even_circle hZ.1 (IsZeros.symm f.2 (coe_ne_zero hf) hZ) hcard
    exact ⟨Z, hZ, hcard, by rw [hm]; exact even_two_mul m⟩
  · obtain ⟨f, hf, hd, hz⟩ := exists_of_symm h0 hn hZ
    exact ⟨f, ⟨hf, hd, hz⟩, fun g hg hgz => unique hf hg hz hgz⟩

end

end Arche.Lessons.Next.N1Circle.Zeros
