import Arche.Lessons.Knots.Shared
import Mathlib.Algebra.Field.ZMod

/-! Helper: the bracket as a polynomial in `A` and `A⁻¹` with integer coefficients, its exponents,
and the span of a polynomial. -/

namespace Arche.Lessons.Knots.Exponents
open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb LaurentPolynomial

/-- The polynomials in `A` and `A⁻¹` with integer coefficients. -/
abbrev Poly := ℤ[T;T⁻¹]

/-- The variable `A` as a unit. -/
noncomputable def A : Polyˣ := ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

theorem A_zpow (k : ℤ) : ((A ^ k : Polyˣ) : Poly) = T k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, T_add]; rfl
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add]; rfl

/-- The bracket of a diagram in `ℤ[A, A⁻¹]`. -/
noncomputable def bracket {n : ℕ} (D : PDCode n) : Poly := D.kauffmanBracket A

/-- The difference of the largest and the smallest exponent of a polynomial that is not `0`; the
value for `0` has no meaning. -/
noncomputable def span (f : Poly) : ℤ :=
  if h : f.coeff.support.Nonempty then f.coeff.support.max' h - f.coeff.support.min' h else 0

/-- All exponents lie between `l` and `u`. -/
def Within (f : Poly) (l u : ℤ) : Prop := ∀ k, f.coeff k ≠ 0 → l ≤ k ∧ k ≤ u

theorem Within.mono {f : Poly} {l u l' u' : ℤ} (h : Within f l u) (hl : l' ≤ l) (hu : u ≤ u') :
    Within f l' u' := fun k hk => ⟨hl.trans (h k hk).1, (h k hk).2.trans hu⟩

theorem Within.sum {ι : Type*} (s : Finset ι) (f : ι → Poly) {l u : ℤ}
    (h : ∀ i ∈ s, Within (f i) l u) : Within (∑ i ∈ s, f i) l u := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sum, sum_apply] at hk
  obtain ⟨i, hi, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  exact h i hi k h'

theorem support_nonempty {f : Poly} (hf : f ≠ 0) : f.coeff.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  intro h
  exact hf (LaurentPolynomial.ext fun a => by rw [h]; simp)

theorem span_le {f : Poly} (hf : f ≠ 0) {l u : ℤ} (h : Within f l u) : span f ≤ u - l := by
  have hs := support_nonempty hf
  rw [span, dite_eq_left hs]
  have h1 := h _ (Finsupp.mem_support_iff.mp (f.coeff.support.max'_mem hs))
  have h2 := h _ (Finsupp.mem_support_iff.mp (f.coeff.support.min'_mem hs))
  omega

theorem span_eq {f : Poly} {l u : ℤ} (h : Within f l u) (hl : f.coeff l ≠ 0) (hu : f.coeff u ≠ 0) :
    span f = u - l := by
  have hf : f ≠ 0 := by rintro rfl; simp at hl
  apply le_antisymm (span_le hf h)
  rw [span, dite_eq_left (support_nonempty hf)]
  have h1 := f.coeff.support.le_max' u (Finsupp.mem_support_iff.mpr hu)
  have h2 := f.coeff.support.min'_le l (Finsupp.mem_support_iff.mpr hl)
  omega

/-- A polynomial that is not `0` has a largest and a smallest exponent. -/
theorem exists_ends {f : Poly} (hf : f ≠ 0) :
    ∃ l u, Within f l u ∧ f.coeff l ≠ 0 ∧ f.coeff u ≠ 0 :=
  have hs := support_nonempty hf
  ⟨_, _, fun k hk => ⟨f.coeff.support.min'_le k (Finsupp.mem_support_iff.mpr hk),
      f.coeff.support.le_max' k (Finsupp.mem_support_iff.mpr hk)⟩,
    Finsupp.mem_support_iff.mp (f.coeff.support.min'_mem hs),
    Finsupp.mem_support_iff.mp (f.coeff.support.max'_mem hs)⟩

theorem coeff_T_mul (k : ℤ) (f : Poly) (j : ℤ) : (T k * f).coeff j = f.coeff (j - k) := by
  have h := AddMonoidAlgebra.coeff_single_mul_add f (1 : ℤ) k (j - k)
  rw [add_sub_cancel, one_mul] at h
  exact h

theorem coeff_C_mul (e : ℤ) (f : Poly) (j : ℤ) : (C e * f).coeff j = e * f.coeff j := by
  have h := AddMonoidAlgebra.coeff_single_mul_add f e 0 j
  rw [zero_add] at h
  exact h

/-- A factor `± A ^ k` does not change the span. -/
theorem span_shift {e : ℤ} (he : e = 1 ∨ e = -1) (k : ℤ) {f : Poly} (hf : f ≠ 0) :
    span (C e * (T k * f)) = span f := by
  obtain ⟨l, u, h, hl, hu⟩ := exists_ends hf
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> decide
  have c : ∀ j, (C e * (T k * f)).coeff j = e * f.coeff (j - k) := fun j => by
    rw [coeff_C_mul, coeff_T_mul]
  rw [span_eq h hl hu, span_eq (l := l + k) (u := u + k)]
  · ring
  · intro j hj
    rw [c] at hj
    have := h _ (right_ne_zero_of_mul hj)
    omega
  · rw [c, add_sub_cancel_right]; exact mul_ne_zero he0 hl
  · rw [c, add_sub_cancel_right]; exact mul_ne_zero he0 hu

/-- The powers of `- A ^ 3` are the polynomials `± A ^ (3 k)`. -/
theorem factor (k : ℤ) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
    (((-A ^ 3) ^ k : Polyˣ) : Poly) = C e * T (3 * k) := by
  have h3 : ((A ^ 3) ^ k : Polyˣ) = A ^ (3 * k) := by rw [zpow_mul]; norm_cast
  rcases Int.even_or_odd k with h | h
  · exact ⟨1, .inl rfl, by rw [h.neg_zpow, h3, A_zpow]; simp⟩
  · exact ⟨-1, .inr rfl, by rw [h.neg_zpow, h3, Units.val_neg, A_zpow]; simp⟩

/-! ### The powers of `δ` -/

theorem delta : jonesDelta A = -(T 2 + T (-2) : Poly) := by
  have h1 : ((A : Polyˣ) : Poly) = T 1 := rfl
  have h2 : ((A⁻¹ : Polyˣ) : Poly) = T (-1) := rfl
  rw [jonesDelta_def, h1, h2, T_pow, T_pow]
  norm_num

theorem coeff_delta_mul (f : Poly) (j : ℤ) :
    (jonesDelta A * f).coeff j = -(f.coeff (j - 2) + f.coeff (j + 2)) := by
  rw [delta, neg_mul, add_mul]
  simp only [AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_add, neg_apply,
    add_apply, coeff_T_mul, sub_neg_eq_add]

/-- The exponents of `δ ^ m` lie between `-2m` and `2m`. -/
theorem delta_within (m : ℕ) : Within (jonesDelta A ^ m) (-(2 * m)) (2 * m) := by
  induction m with
  | zero =>
    intro k hk
    have : k = 0 := by
      by_contra h
      apply hk
      rw [pow_zero, ← T_zero, T_apply, ite_eq_right h]
    subst this; simp
  | succ m ih =>
    intro k hk
    rw [pow_succ', coeff_delta_mul] at hk
    have h : (jonesDelta A ^ m : Poly).coeff (k - 2) ≠ 0 ∨
        (jonesDelta A ^ m : Poly).coeff (k + 2) ≠ 0 := by
      by_contra h
      push Not at h
      apply hk
      rw [h.1, h.2]; rfl
    push_cast
    rcases h with h | h <;> have := ih _ h <;> constructor <;> omega

/-- The two extreme coefficients of `δ ^ m` are `(-1) ^ m`. -/
theorem delta_ends (m : ℕ) : (jonesDelta A ^ m : Poly).coeff (2 * m) = (-1) ^ m ∧
    (jonesDelta A ^ m : Poly).coeff (-(2 * m)) = (-1) ^ m := by
  induction m with
  | zero => simp [← T_zero]
  | succ m ih =>
    have z1 : (jonesDelta A ^ m : Poly).coeff (2 * ((m + 1 : ℕ) : ℤ) + 2) = 0 := by
      by_contra h
      have := delta_within m _ h
      push_cast at this
      omega
    have z2 : (jonesDelta A ^ m : Poly).coeff (-(2 * ((m + 1 : ℕ) : ℤ)) - 2) = 0 := by
      by_contra h
      have := delta_within m _ h
      push_cast at this
      omega
    rw [pow_succ', coeff_delta_mul, coeff_delta_mul, z1, z2,
      show 2 * ((m + 1 : ℕ) : ℤ) - 2 = 2 * m by push_cast; ring,
      show -(2 * ((m + 1 : ℕ) : ℤ)) + 2 = -(2 * m) by push_cast; ring, ih.1, ih.2]
    constructor <;> ring

/-! ### The contribution of a state -/

/-- `a(s) - b(s)`. -/
def balance {n : ℕ} (s : Fin n → Bool) : ℤ :=
  ((Finset.univ.filter fun i => s i = true).card : ℤ) -
    (Finset.univ.filter fun i => s i = false).card

/-- The bracket is the sum of the terms `A ^ (a(s) - b(s)) * δ ^ (|s| - 1)`. -/
theorem bracket_sum {n : ℕ} (D : PDCode n) :
    bracket D = ∑ s : Fin n → Bool, T (balance s) * jonesDelta A ^ (D.stateLoopCount s - 1) := by
  rw [bracket, kauffmanBracket_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Shared.weight_eq, A_zpow]
  rfl

theorem term_within (k : ℤ) (m : ℕ) :
    Within (T k * jonesDelta A ^ m) (k - 2 * m) (k + 2 * m) := by
  intro j hj
  rw [coeff_T_mul] at hj
  have := delta_within m _ hj
  omega

theorem term_top (k : ℤ) (m : ℕ) :
    (T k * jonesDelta A ^ m : Poly).coeff (k + 2 * m) = (-1) ^ m := by
  rw [coeff_T_mul, add_sub_cancel_left, (delta_ends m).1]

theorem term_bottom (k : ℤ) (m : ℕ) :
    (T k * jonesDelta A ^ m : Poly).coeff (k - 2 * m) = (-1) ^ m := by
  rw [coeff_T_mul, show k - 2 * (m : ℤ) - k = -(2 * m) by ring, (delta_ends m).2]

/-- top.knots.alternating.proof, step 1: the bracket is never `0`. For `A = 1` the factor `δ` is
`-2`, which is `1` modulo `3`, so the bracket becomes `2 ^ c` modulo `3`. -/
theorem bracket_ne_zero {n : ℕ} (D : PDCode n) : bracket D ≠ 0 := by
  intro h
  let φ : Poly →+* ZMod 3 := eval₂ (Int.castRingHom (ZMod 3)) 1
  have hT : ∀ k, φ (T k) = 1 := fun k => by simp [φ]
  have hδ : φ (jonesDelta A) = 1 := by
    rw [delta, map_neg, map_add, hT, hT]; decide
  have e := congrArg φ h
  rw [bracket_sum, map_sum, map_zero] at e
  simp only [map_mul, map_pow, hT, hδ, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at e
  push_cast at e
  exact pow_ne_zero n (by decide : (2 : ZMod 3) ≠ 0) e

end Arche.Lessons.Knots.Exponents
