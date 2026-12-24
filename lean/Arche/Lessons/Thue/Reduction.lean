import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-!
# Binary forms, and Thue's reduction to approximation

A form `F(x, y) = c_n x^n + ⋯ + c_0 y^n` is given by its coefficients. The first part shows that
the form is irreducible over `ℚ` exactly if `F(t, 1)` is and `c_n ≠ 0`. The second part is the
theorem nt.diophantine.thue with its proof: a lower bound for the approximation of the real zeros
gives finitely many solutions of `F(x, y) = m`.
-/

namespace Arche.Lessons.Thue.Reduction

open Finset

/-- The form `∑ c_i x^i y^(n-i)` as a polynomial in two variables over `ℚ`. -/
noncomputable def form (n : ℕ) (c : ℕ → ℤ) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ range (n + 1), .C (c i : ℚ) * (.X 0 ^ i * .X 1 ^ (n - i))

/-- The polynomial `F(t, 1)`. -/
noncomputable def atOne (n : ℕ) (c : ℕ → ℤ) : Polynomial ℚ :=
  ∑ i ∈ range (n + 1), .C (c i : ℚ) * .X ^ i

/-- The value of the form at two integers. -/
def formValue (n : ℕ) (c : ℕ → ℤ) (x y : ℤ) : ℤ :=
  ∑ i ∈ range (n + 1), c i * (x ^ i * y ^ (n - i))

/-- The value is that of the polynomial in two variables. -/
theorem eval_form (n : ℕ) (c : ℕ → ℤ) (x y : ℤ) :
    MvPolynomial.eval ![(x : ℚ), (y : ℚ)] (form n c) = formValue n c x y := by
  simp [form, formValue]

/-! ### Irreducibility of the form and of `F(t, 1)` -/

section
open Polynomial

variable {n : ℕ} {c : ℕ → ℤ}

lemma coeff_atOne (n : ℕ) (c : ℕ → ℤ) (i : ℕ) :
    (atOne n c).coeff i = if i ≤ n then (c i : ℚ) else 0 := by
  simp [atOne, coeff_X_pow]

lemma natDegree_atOne_le (n : ℕ) (c : ℕ → ℤ) : (atOne n c).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_atOne]
  simp [not_le.mpr hi]

lemma natDegree_atOne (hc : c n ≠ 0) : (atOne n c).natDegree = n :=
  le_antisymm (natDegree_atOne_le n c)
    (le_natDegree_of_ne_zero (by rw [coeff_atOne]; simpa using hc))

lemma form_eq (n : ℕ) (c : ℕ → ℤ) : form n c = (atOne n c).homogenize n := by
  rw [atOne, homogenize_finsetSum, form]
  refine sum_congr rfl fun i hi => ?_
  rw [homogenize_C_mul, homogenize_X_pow (Nat.lt_succ_iff.mp (mem_range.mp hi))]

/-- If the form is irreducible, `c_n ≠ 0`, since otherwise `y` divides the form. -/
lemma leading_ne_zero (hn : 2 ≤ n) (h : Irreducible (form n c)) : c n ≠ 0 := by
  intro h0
  have hdeg : (atOne n c).natDegree ≤ n - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_atOne]
    split_ifs with h1
    · rw [show i = n by omega, h0, Int.cast_zero]
    · rfl
  have hf : form n c = (atOne n c).homogenize (n - 1) * .X 1 := by
    have := homogenize_mul (atOne n c) (1 : ℚ[X]) (n := 1) hdeg (by simp)
    rwa [mul_one, Nat.sub_add_cancel (by omega), ← form_eq, homogenize_one, pow_one] at this
  -- a unit does not vanish at the origin
  have hunit (P : MvPolynomial (Fin 2) ℚ) (hP : IsUnit P) :
      MvPolynomial.eval (fun _ => 0) P ≠ 0 :=
    (hP.map (MvPolynomial.eval fun _ => (0 : ℚ))).ne_zero
  rcases h.isUnit_or_isUnit hf with h1 | h1
  · apply hunit _ h1
    rw [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq]
    exact (isHomogeneous_homogenize (atOne n c)).coeff_eq_zero (by simp; omega)
  · exact hunit _ h1 (by simp)

/-- A factorisation of `F(t, 1)` gives one of `F`. -/
lemma irreducible_atOne (hn : 2 ≤ n) (h : Irreducible (form n c)) : Irreducible (atOne n c) := by
  have hdeg := natDegree_atOne (leading_ne_zero hn h)
  refine ⟨fun hu => ?_, fun g k hgk => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hne : atOne n c ≠ 0 := by rintro h0; rw [h0, natDegree_zero] at hdeg; omega
    rw [hgk] at hne
    have hsum : g.natDegree + k.natDegree = n := by
      rw [← natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), ← hgk, hdeg]
    have hf : form n c = g.homogenize g.natDegree * k.homogenize k.natDegree := by
      rw [← homogenize_mul g k le_rfl le_rfl, ← hgk, hsum, form_eq]
    have back (p : ℚ[X]) (hp : IsUnit (p.homogenize p.natDegree)) : IsUnit p := by
      have := hp.map (MvPolynomial.aeval ![(X : ℚ[X]), 1])
      rwa [aeval_homogenize_X_one p le_rfl] at this
    exact (h.isUnit_or_isUnit hf).imp (back g) (back k)

/-- Conversely, a factorisation of `F` gives one of `F(t, 1)`. Here `F` is read as a polynomial in
`x` whose leading coefficient is the constant `c_n`. -/
lemma irreducible_form (hn : 1 ≤ n) (hc : c n ≠ 0) (h : Irreducible (atOne n c)) :
    Irreducible (form n c) := by
  let e := MvPolynomial.finSuccEquiv ℚ 1
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  change Irreducible (e (form n c))
  have he : e (form n c) = ∑ i ∈ range (n + 1),
      C (.C (c i : ℚ) * .X 0 ^ (n - i) : MvPolynomial (Fin 1) ℚ) * X ^ i := by
    rw [form, map_sum]
    refine sum_congr rfl fun i _ => ?_
    have h0 : e (.X 0) = X := MvPolynomial.finSuccEquiv_X_zero
    have h1 : e (.X 1) = C (.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
    have h2 (q : ℚ) : e (.C q) = C (.C q) := by simp [e, MvPolynomial.finSuccEquiv_apply]
    rw [map_mul, map_mul, map_pow, map_pow, h0, h1, h2, C_mul, C_pow]
    ring
  have hcoeff (i : ℕ) : (e (form n c)).coeff i =
      if i ≤ n then (.C (c i : ℚ) * .X 0 ^ (n - i) : MvPolynomial (Fin 1) ℚ) else 0 := by
    rw [he, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    simp
  have hcn : (.C (c n : ℚ) : MvPolynomial (Fin 1) ℚ) ≠ 0 := by simpa using hc
  have hdeg : (e (form n c)).natDegree = n := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [hcoeff]; simp [not_le.mpr hi]
    · rw [hcoeff]; simpa using hc
  have hlead : IsUnit (e (form n c)).leadingCoeff := by
    rw [leadingCoeff, hdeg, hcoeff]
    simpa using (IsUnit.mk0 (c n : ℚ) (by exact_mod_cast hc)).map
      (MvPolynomial.C (σ := Fin 1))
  let s : MvPolynomial (Fin 1) ℚ →+* ℚ := MvPolynomial.eval fun _ => 1
  have hs : (e (form n c)).map s = atOne n c := by
    rw [he, Polynomial.map_sum, atOne]
    exact sum_congr rfl fun i _ => by simp [s]
  refine ⟨fun hu => ?_, fun g k hgk => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · rw [hgk, leadingCoeff_mul] at hlead
    rw [hgk, Polynomial.map_mul] at hs
    have back (p : (MvPolynomial (Fin 1) ℚ)[X]) (h1 : IsUnit p.leadingCoeff)
        (h2 : IsUnit (p.map s)) : IsUnit p := by
      have h3 := natDegree_eq_zero_of_isUnit h2
      rw [natDegree_map_of_leadingCoeff_ne_zero s (h1.map s).ne_zero] at h3
      rw [eq_C_of_natDegree_eq_zero h3, isUnit_C, ← h3]
      exact h1
    exact (h.isUnit_or_isUnit hs.symm).imp (back g (isUnit_of_mul_isUnit_left hlead))
      (back k (isUnit_of_mul_isUnit_right hlead))

/-- The two ways to say that the form is irreducible. -/
theorem irreducible_form_iff (hn : 2 ≤ n) :
    Irreducible (form n c) ↔ c n ≠ 0 ∧ Irreducible (atOne n c) :=
  ⟨fun h => ⟨leading_ne_zero hn h, irreducible_atOne hn h⟩,
    fun h => irreducible_form (by omega) h.1 h.2⟩

end

/-! ### The reduction -/

variable {n : ℕ} {c : ℕ → ℤ}

/-- `F(x, y) = y^n F(x/y, 1)`. -/
lemma formValue_eq (x y : ℤ) (hy : y ≠ 0) :
    ((formValue n c x y : ℤ) : ℂ) =
      (y : ℂ) ^ n * Polynomial.aeval ((x : ℂ) / y) (atOne n c) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  rw [formValue, atOne, map_sum, mul_sum]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h1 : (y : ℂ) ^ n = y ^ (n - i) * y ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast, Rat.cast_intCast]
  rw [h1, div_pow]
  field_simp

/-- A finite set of complex numbers has a smallest distance. -/
lemma separation (s : Finset ℂ) : ∃ δ > 0, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → δ ≤ ‖a - b‖ := by
  rcases s.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun a ha b hb hab => ?_⟩
    have : (a, b) ∈ s.offDiag := mem_offDiag.mpr ⟨ha, hb, hab⟩
    rw [h] at this
    exact absurd this (notMem_empty _)
  · obtain ⟨⟨a, b⟩, hab, hmin⟩ := exists_min_image _ (fun p : ℂ × ℂ => ‖p.1 - p.2‖) h
    exact ⟨‖a - b‖, norm_pos_iff.mpr (sub_ne_zero.mpr (mem_offDiag.mp hab).2.2),
      fun x hx y hy hxy => hmin (x, y) (mem_offDiag.mpr ⟨hx, hy, hxy⟩)⟩

/-- The zeros of `F(t, 1)` in `ℂ`. -/
noncomputable def zeros (n : ℕ) (c : ℕ → ℤ) : Finset ℂ := ((atOne n c).aroots ℂ).toFinset

lemma mem_zeros (hc : c n ≠ 0) {θ : ℂ} :
    θ ∈ zeros n c ↔ Polynomial.aeval θ (atOne n c) = 0 := by
  have h : atOne n c ≠ 0 := by
    intro h
    have := coeff_atOne n c n
    rw [h, Polynomial.coeff_zero, ite_eq_left le_rfl] at this
    exact hc (by exact_mod_cast this.symm)
  rw [zeros, Multiset.mem_toFinset, Polynomial.mem_aroots, and_iff_right h]

/-- The factorisation of `F(t, 1)` over `ℂ`, with different zeros. -/
lemma factorisation (hc : c n ≠ 0) (h : Irreducible (atOne n c)) (z : ℂ) :
    Polynomial.aeval z (atOne n c) = (c n : ℂ) * ∏ θ ∈ zeros n c, (z - θ) ∧
      (zeros n c).card = n := by
  set f := (atOne n c).map (algebraMap ℚ ℂ) with hf
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hnodup : f.roots.Nodup :=
    Polynomial.nodup_roots ((h.separable).map (f := algebraMap ℚ ℂ))
  have hdeg : f.natDegree = n := by rw [hf, Polynomial.natDegree_map, natDegree_atOne hc]
  have hlead : f.leadingCoeff = c n := by
    rw [Polynomial.leadingCoeff, hdeg, hf, Polynomial.coeff_map, coeff_atOne]; simp
  have hz : (zeros n c).val = f.roots := by
    rw [zeros, Polynomial.aroots, ← hf, Multiset.toFinset_val, hnodup.dedup]
  constructor
  · rw [← Polynomial.eval_map_algebraMap, ← hf, hsplit.eval_eq_prod_roots, hlead, Finset.prod, hz]
  · rw [card, hz, ← hsplit.natDegree_eq_card_roots, hdeg]

/-- Step 1: a solution with `y ≠ 0` gives a zero very close to `x / y`. -/
lemma close_zero (hn : 3 ≤ n) (hc : c n ≠ 0) (h : Irreducible (atOne n c)) (m : ℤ) :
    ∃ K : ℝ, ∀ x y : ℤ, y ≠ 0 → formValue n c x y = m →
      ∃ θ ∈ zeros n c, ‖(x : ℂ) / y - θ‖ * |(y : ℝ)| ^ n ≤ K := by
  obtain ⟨δ, hδ, hsep⟩ := separation (zeros n c)
  have hcR : (0 : ℝ) < |(c n : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  refine ⟨|(m : ℝ)| / |(c n : ℝ)| * (2 / δ) ^ (n - 1), fun x y hy hxy => ?_⟩
  set z : ℂ := (x : ℂ) / y with hz
  obtain ⟨hfac, hcard⟩ := factorisation hc h z
  obtain ⟨θ, hθ, hmin⟩ := exists_min_image (zeros n c) (fun θ => ‖z - θ‖)
    (card_pos.mp (by omega))
  refine ⟨θ, hθ, ?_⟩
  -- the other zeros have at least the distance `δ / 2`
  have hother : (δ / 2) ^ (n - 1) ≤ ∏ η ∈ (zeros n c).erase θ, ‖z - η‖ := by
    have hk : ((zeros n c).erase θ).card = n - 1 := by rw [card_erase_of_mem hθ, hcard]
    rw [← hk, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => (half_pos hδ).le) fun η hη => ?_
    have h1 := hsep η (mem_of_mem_erase hη) θ hθ (ne_of_mem_erase hη)
    have h2 := hmin η (mem_of_mem_erase hη)
    have h3 : ‖η - θ‖ ≤ ‖z - θ‖ + ‖z - η‖ := by
      have := norm_sub_le (z - θ) (z - η)
      rwa [sub_sub_sub_cancel_left] at this
    linarith
  have hprod : |(m : ℝ)| = |(y : ℝ)| ^ n * (|(c n : ℝ)| *
      (‖z - θ‖ * ∏ η ∈ (zeros n c).erase θ, ‖z - η‖)) := by
    have := congrArg norm (formValue_eq (n := n) (c := c) x y hy)
    rw [hxy, ← hz, hfac, norm_mul, norm_mul, norm_pow, norm_prod, ← mul_prod_erase _ _ hθ] at this
    simpa using this
  have hE : (2 / δ) ^ (n - 1) * (δ / 2) ^ (n - 1) = 1 := by
    rw [← mul_pow]; field_simp; simp
  rw [hprod]
  have h4 := mul_le_mul_of_nonneg_left hother
    (by positivity : 0 ≤ ‖z - θ‖ * |(y : ℝ)| ^ n * (2 / δ) ^ (n - 1))
  calc ‖z - θ‖ * |(y : ℝ)| ^ n
      = ‖z - θ‖ * |(y : ℝ)| ^ n * (2 / δ) ^ (n - 1) * (δ / 2) ^ (n - 1) := by
        rw [mul_assoc _ ((2 / δ) ^ (n - 1)), hE, mul_one]
    _ ≤ _ := h4
    _ = _ := by field_simp

/-- A fraction can be written with the denominator `|y|`. -/
lemma div_abs (x : ℤ) {y : ℤ} (hy : y ≠ 0) :
    ((x * y.sign : ℤ) : ℝ) / ((|y| : ℤ) : ℝ) = x / y := by
  rcases lt_or_gt_of_ne hy with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]
    push_cast
    rw [mul_neg_one, neg_div_neg_eq]
  · rw [Int.sign_eq_one_of_pos h, abs_of_pos h, mul_one]

/-- Step 2, for one zero: the numbers `y` are bounded. -/
lemma bounded_near (hn : 3 ≤ n) (θ : ℂ) {K : ℝ}
    (happ : ∀ t : ℝ, (t : ℂ) = θ → ∃ κ < (n : ℝ), ∃ C > 0, ∀ p q : ℤ, 1 ≤ q →
      C / (q : ℝ) ^ κ ≤ |t - p / q|) :
    ∃ B : ℝ, ∀ x y : ℤ, y ≠ 0 → ‖(x : ℂ) / y - θ‖ * |(y : ℝ)| ^ n ≤ K → |(y : ℝ)| ≤ B := by
  have hone (y : ℤ) (hy : y ≠ 0) : 1 ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  by_cases him : θ.im = 0
  · obtain ⟨κ, hκ, C, hC, hbound⟩ := happ θ.re (Complex.ext rfl (by simp [him]))
    refine ⟨(K / C) ^ (1 / (n - κ)), fun x y hy hxy => ?_⟩
    have hy1 := hone y hy
    have hy0 : 0 < |(y : ℝ)| := by linarith
    -- write the fraction with the denominator `|y|`
    have hfrac : C / |(y : ℝ)| ^ κ ≤ ‖(x : ℂ) / y - θ‖ := by
      have h1 := hbound (x * y.sign) |y| (Int.one_le_abs hy)
      rw [div_abs x hy, Int.cast_abs, abs_sub_comm] at h1
      refine h1.trans (le_of_eq ?_)
      have h3 : (x : ℂ) / y - θ = (((x : ℝ) / y - θ.re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [← Complex.ofReal_intCast, ← Complex.ofReal_div]
        · simp [← Complex.ofReal_intCast, ← Complex.ofReal_div, him]
      rw [h3, Complex.norm_real, Real.norm_eq_abs]
    have h4 : |(y : ℝ)| ^ ((n : ℝ) - κ) ≤ K / C := by
      rw [Real.rpow_sub hy0, Real.rpow_natCast, le_div_iff₀ hC]
      have := (mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ |(y : ℝ)| ^ n)).trans hxy
      calc _ = C / |(y : ℝ)| ^ κ * |(y : ℝ)| ^ n := by ring
        _ ≤ K := this
    have h5 := Real.rpow_le_rpow (by positivity) h4 (z := 1 / ((n : ℝ) - κ))
      (one_div_nonneg.mpr (by linarith))
    rwa [← Real.rpow_mul hy0.le, mul_one_div_cancel (by linarith), Real.rpow_one] at h5
  · have hpos : 0 < |θ.im| := abs_pos.mpr him
    refine ⟨K / |θ.im|, fun x y hy hxy => ?_⟩
    have hy1 := hone y hy
    have h1 : |θ.im| ≤ ‖(x : ℂ) / y - θ‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) / y - θ)
      have h2 : ((x : ℂ) / y - θ).im = -θ.im := by
        simp [← Complex.ofReal_intCast, ← Complex.ofReal_div]
      rwa [h2, abs_neg] at this
    rw [le_div_iff₀ hpos]
    have h3 : |(y : ℝ)| ≤ |(y : ℝ)| ^ n := le_self_pow₀ hy1 (by omega)
    calc |(y : ℝ)| * |θ.im| ≤ |(y : ℝ)| ^ n * ‖(x : ℂ) / y - θ‖ :=
          mul_le_mul h3 h1 hpos.le (by positivity)
      _ ≤ K := by linarith

/-- For each `y` there are finitely many `x`. -/
lemma finite_x (hn : 1 ≤ n) (hc : c n ≠ 0) (m y : ℤ) : {x : ℤ | formValue n c x y = m}.Finite := by
  let P : Polynomial ℤ := ∑ i ∈ range (n + 1), .C (c i * y ^ (n - i)) * .X ^ i - .C m
  have hP : P ≠ 0 := by
    intro h
    have := congrArg (fun p : Polynomial ℤ => p.coeff n) h
    simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, show n ≠ 0 by omega] at this
    simp at this
    exact hc this
  refine (P.roots.toFinset.finite_toSet).subset fun x hx => ?_
  have hx' : formValue n c x y = m := hx
  simp only [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, P,
    Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hx', formValue, sub_eq_zero]
  exact sum_congr rfl fun i _ => by ring

/-- nt.diophantine.thue.proof. If the real zeros of `F(t, 1)` are not approximated too well, the
equation `F(x, y) = m` has only finitely many solutions. -/
theorem reduction (hn : 3 ≤ n) (hF : Irreducible (form n c)) {m : ℤ} (_hm : m ≠ 0)
    (happ : ∀ θ : ℝ, Polynomial.aeval θ (atOne n c) = 0 → ∃ κ < (n : ℝ), ∃ C > 0,
      ∀ p q : ℤ, 1 ≤ q → C / (q : ℝ) ^ κ ≤ |θ - p / q|) :
    {s : ℤ × ℤ | formValue n c s.1 s.2 = m}.Finite := by
  obtain ⟨hc, h⟩ := (irreducible_form_iff (by omega)).mp hF
  obtain ⟨K, hclose⟩ := close_zero hn hc h m
  have hB (θ : ℂ) (hθ : θ ∈ zeros n c) := bounded_near hn θ (K := K) fun t ht => happ t (by
    have h1 := (mem_zeros hc).mp hθ
    rw [← ht] at h1
    have h2 := Polynomial.aeval_algebraMap_apply ℂ t (atOne n c)
    rw [Complex.coe_algebraMap, h1] at h2
    exact_mod_cast h2.symm)
  choose! B hB using hB
  obtain ⟨M, hM⟩ := ((zeros n c).image B).exists_le
  let N : ℤ := ⌈max M 0⌉
  have hfin : (⋃ y ∈ (Finset.Icc (-N) N : Set ℤ),
      (fun x => (x, y)) '' {x : ℤ | formValue n c x y = m}).Finite :=
    (Finset.finite_toSet _).biUnion fun y _ => (finite_x (by omega) hc m y).image _
  refine hfin.subset ?_
  rintro ⟨x, y⟩ hxy
  simp only [Set.mem_iUnion]
  refine ⟨y, ?_, x, hxy, rfl⟩
  have hy : |(y : ℝ)| ≤ N := by
    refine le_trans ?_ (Int.le_ceil _)
    by_cases hy : y = 0
    · simp [hy]
    · obtain ⟨θ, hθ, h1⟩ := hclose x y hy hxy
      exact ((hB θ hθ x y hy h1).trans (hM _ (mem_image_of_mem B hθ))).trans (le_max_left _ _)
  rw [mem_coe, mem_Icc, ← abs_le]
  exact_mod_cast hy

end Arche.Lessons.Thue.Reduction
