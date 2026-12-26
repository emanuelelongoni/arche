import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

/-!
# Two, two, and three

Certificate for `x.ring.climb.two-of-infinitely-many.solution`.
-/

set_option autoImplicit false

open Polynomial

namespace Arche.Lessons.Next.N9Climb.ShortLists

/-! ### Step 1: sums of powers -/

/-- Two pairs with the same sum and the same sum of squares are equal as unordered pairs: they are the
roots of the same polynomial `t² - (x + y) t + x y`. -/
theorem same_pair {K : Type*} [Field K] [NeZero (2 : K)] {x y z w : K} (h1 : x + y = z + w)
    (h2 : x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2) : (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have hp : x * y = z * w := by
    have : 2 * (x * y) = 2 * (z * w) := by
      linear_combination (x + y + z + w) * h1 - h2
    exact mul_left_cancel₀ two_ne_zero this
  -- `x` is a root of `(t - z)(t - w) = t² - (x + y) t + x y`
  have root : (x - z) * (x - w) = 0 := by linear_combination x * h1 - hp
  rcases mul_eq_zero.mp root with h | h
  · have hx : x = z := sub_eq_zero.mp h
    exact .inl ⟨hx, by rw [hx] at h1; exact add_left_cancel h1⟩
  · have hx : x = w := sub_eq_zero.mp h
    exact .inr ⟨hx, by rw [hx, add_comm z] at h1; exact add_left_cancel h1⟩

theorem all_powers {K : Type*} [Field K] [NeZero (2 : K)] {x y z w : K} (h1 : x + y = z + w)
    (h2 : x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2) (n : ℕ) : x ^ n + y ^ n = z ^ n + w ^ n := by
  rcases same_pair h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

/-! ### Step 2: only one pair -/

theorem only_one {x y : ℂ} (h1 : x + y = 2) (h2 : x ^ 2 + y ^ 2 = 2) : x = 1 ∧ y = 1 := by
  have hp : x * y = 1 := by linear_combination (x + y + 2) / 2 * h1 - h2 / 2
  have hx : (x - 1) ^ 2 = 0 := by linear_combination x * h1 - hp
  have hy : (y - 1) ^ 2 = 0 := by linear_combination y * h1 - hp
  exact ⟨sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hx),
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hy)⟩

/-- No single equation is enough: `(0, y)` with `yⁿ = 2` solves the equation for `n`. -/
theorem one_is_not_enough {n : ℕ} (hn : 1 ≤ n) :
    ∃ x y : ℂ, x ^ n + y ^ n = 2 ∧ ¬ (x = 1 ∧ y = 1) := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) hn
  exact ⟨0, y, by rw [zero_pow (by omega), hy, zero_add], fun h => zero_ne_one h.1⟩

/-! ### Step 3: the ideal and its list -/

/-- The polynomials in which `4` divides `c₀` and `2` divides `c₁`. -/
def J : Ideal ℤ[X] where
  carrier := {f | 4 ∣ f.coeff 0 ∧ 2 ∣ f.coeff 1}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨h0, h1⟩ ⟨k0, k1⟩
    exact ⟨by rw [coeff_add]; exact dvd_add h0 k0, by rw [coeff_add]; exact dvd_add h1 k1⟩
  smul_mem' := by
    rintro p f ⟨h0, h1⟩
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, mul_coeff_zero]
      exact h0.mul_left _
    · rw [smul_eq_mul, mul_coeff_one]
      exact dvd_add (h1.mul_left _) (((show (2 : ℤ) ∣ 4 by norm_num).trans h0).mul_left _)

theorem mem_J (f : ℤ[X]) : f ∈ J ↔ 4 ∣ f.coeff 0 ∧ 2 ∣ f.coeff 1 := Iff.rfl

/-- A polynomial is its constant term, its linear term and `X²` times a polynomial. -/
theorem split (f : ℤ[X]) : ∃ q : ℤ[X], f = C (f.coeff 0) + C (f.coeff 1) * X + X ^ 2 * q := by
  refine ⟨f.divX.divX, ?_⟩
  have h1 := divX_mul_X_add f
  have h2 := divX_mul_X_add f.divX
  rw [coeff_divX] at h2
  linear_combination -h1 - X * h2

theorem J_eq : J = Ideal.span {4, 2 * X, X ^ 2} := by
  apply le_antisymm
  · rintro f ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨q, hq⟩ := split f
    rw [hu, hv] at hq
    have : f = C u * 4 + C v * (2 * X) + q * X ^ 2 := by
      rw [hq]
      simp only [map_mul, map_ofNat]
      ring
    rw [this]
    exact add_mem (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · refine Ideal.span_le.mpr ?_
    rintro f (rfl | rfl | rfl)
    · simp [mem_J]
    · simp [mem_J, coeff_ofNat_mul, coeff_X_zero, coeff_X_one]
    · simp [mem_J, coeff_X_pow]

/-! ### Step 4: two elements are not enough -/

/-- The ideal `M = (2, X)`. -/
noncomputable def M : Ideal ℤ[X] := Ideal.span {2, X}

/-- `ℤ[X]/M` has the two elements `0` and `1`: a polynomial or its difference to `1` lies in `M`. -/
theorem two_classes (p : ℤ[X]) : ∃ ε : Bool, p - (if ε then 1 else 0) ∈ M := by
  have h2 : (2 : ℤ[X]) ∈ M := Ideal.subset_span (by simp)
  have hX : (X : ℤ[X]) ∈ M := Ideal.subset_span (by simp)
  have hp := divX_mul_X_add p
  rcases Int.even_or_odd' (p.coeff 0) with ⟨k, hk | hk⟩
  · refine ⟨false, ?_⟩
    have : p - (if false then 1 else 0) = p.divX * X + C k * 2 := by
      rw [hk] at hp
      simp only [map_mul, map_ofNat] at hp
      simp only [Bool.false_eq_true, ite_false]
      linear_combination -hp
    rw [this]
    exact add_mem (M.mul_mem_left _ hX) (M.mul_mem_left _ h2)
  · refine ⟨true, ?_⟩
    have : p - (if true then 1 else 0) = p.divX * X + C k * 2 := by
      rw [hk] at hp
      simp only [map_mul, map_ofNat, map_add, map_one] at hp
      simp only [ite_true]
      linear_combination -hp
    rw [this]
    exact add_mem (M.mul_mem_left _ hX) (M.mul_mem_left _ h2)

/-- `M J = (8, 4X, 2X², X³)`. -/
theorem MJ_eq : M * J = Ideal.span {8, 4 * X, 2 * X ^ 2, X ^ 3} := by
  rw [M, J_eq, Ideal.span_mul_span]
  congr 1
  ext f
  simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left]
  rw [show (2 * 4 : ℤ[X]) = 8 by norm_num, show (2 * (2 * X) : ℤ[X]) = 4 * X by ring,
    show (X * 4 : ℤ[X]) = 4 * X by ring, show (X * (2 * X) : ℤ[X]) = 2 * X ^ 2 by ring,
    show (X * X ^ 2 : ℤ[X]) = X ^ 3 by ring]
  simp only [eq_comm (b := f)]
  tauto

/-- In `M J` the first three coefficients are divisible by `8`, `4` and `2`. -/
theorem MJ_coeff {f : ℤ[X]} (hf : f ∈ M * J) : 8 ∣ f.coeff 0 ∧ 4 ∣ f.coeff 1 ∧ 2 ∣ f.coeff 2 := by
  rw [MJ_eq] at hf
  simp only [Ideal.mem_span_insert, Ideal.mem_span_singleton'] at hf
  obtain ⟨p, _, ⟨q, _, ⟨r, _, ⟨s, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hf
  have e : p * 8 + (q * (4 * X) + (r * (2 * X ^ 2) + s * X ^ 3)) =
      C 8 * p + (C 4 * (q * X) + (C 2 * (r * X ^ 2) + s * X ^ 3)) := by
    simp only [map_ofNat]
    ring
  rw [e]
  simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow', coeff_mul_X_zero, coeff_mul_X]
  norm_num
  omega

/-- The eight elements `4u + 2vX + wX²` with `u, v, w ∈ {0, 1}`. -/
noncomputable def eight (t : Bool × Bool × Bool) : ℤ[X] :=
  C (if t.1 then 4 else 0) + C (if t.2.1 then 2 else 0) * X + C (if t.2.2 then 1 else 0) * X ^ 2

theorem eight_coeff (t : Bool × Bool × Bool) : (eight t).coeff 0 = (if t.1 then 4 else 0) ∧
    (eight t).coeff 1 = (if t.2.1 then 2 else 0) ∧ (eight t).coeff 2 = (if t.2.2 then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [eight, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num

theorem eight_mem (t : Bool × Bool × Bool) : eight t ∈ J := by
  rw [mem_J, (eight_coeff t).1, (eight_coeff t).2.1]
  constructor <;> split_ifs <;> norm_num

/-- They lie in eight different classes modulo `M J`. -/
theorem eight_classes {s t : Bool × Bool × Bool} (h : eight s - eight t ∈ M * J) : s = t := by
  obtain ⟨h0, h1, h2⟩ := MJ_coeff h
  rw [coeff_sub, (eight_coeff s).1, (eight_coeff t).1] at h0
  rw [coeff_sub, (eight_coeff s).2.1, (eight_coeff t).2.1] at h1
  rw [coeff_sub, (eight_coeff s).2.2, (eight_coeff t).2.2] at h2
  clear h
  revert h0 h1 h2
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨t1, t2, t3⟩ := t
  revert s1 s2 s3 t1 t2 t3
  decide

/-- If `f` and `g` generate `J`, the classes of `J` modulo `M J` are those of `0`, `f`, `g`, `f + g`. -/
theorem four_classes {f g : ℤ[X]} (h : J = Ideal.span {f, g}) {x : ℤ[X]} (hx : x ∈ J) :
    ∃ e : Bool × Bool, x - ((if e.1 then 1 else 0) * f + (if e.2 then 1 else 0) * g) ∈ M * J := by
  have hf : f ∈ J := h ▸ Ideal.subset_span (by simp)
  have hg : g ∈ J := h ▸ Ideal.subset_span (by simp)
  rw [h] at hx
  obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp hx
  obtain ⟨ε, hε⟩ := two_classes p
  obtain ⟨δ, hδ⟩ := two_classes q
  refine ⟨(ε, δ), ?_⟩
  have := add_mem (Ideal.mul_mem_mul hε hf) (Ideal.mul_mem_mul hδ hg)
  convert this using 1
  ring

/-- No two elements generate `J`: eight classes do not fit into four. -/
theorem not_two (f g : ℤ[X]) : J ≠ Ideal.span {f, g} := by
  intro h
  choose e he using fun t => four_classes h (eight_mem t)
  have inj : Function.Injective e := by
    intro s t hst
    apply eight_classes
    have := sub_mem (he s) (he t)
    rw [hst] at this
    convert this using 1
    ring
  have := Fintype.card_le_of_injective e inj
  simp at this

/-- `x.ring.climb.two-of-infinitely-many.solution`. -/
theorem solution :
    -- (a) both equations together are enough, the pairs are equal, and neither equation is enough
    ((∀ x y z w : ℚ, x + y = z + w → x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2 →
        ((x = z ∧ y = w) ∨ (x = w ∧ y = z)) ∧ ∀ n : ℕ, 1 ≤ n → x ^ n + y ^ n = z ^ n + w ^ n) ∧
      ((1 : ℚ) + 4 = 2 + 3 ∧ (1 : ℚ) ^ 2 + 4 ^ 2 ≠ 2 ^ 2 + 3 ^ 2) ∧
      ((1 : ℚ) ^ 2 + 7 ^ 2 = 5 ^ 2 + 5 ^ 2 ∧ (1 : ℚ) + 7 ≠ 5 + 5)) ∧
    -- (b) only `(1, 1)`; the first two equations are enough, and no single one is
    ((∀ x y : ℂ, (∀ n : ℕ, 1 ≤ n → x ^ n + y ^ n = 2) ↔ x = 1 ∧ y = 1) ∧
      (∀ x y : ℂ, x + y = 2 → x ^ 2 + y ^ 2 = 2 → x = 1 ∧ y = 1) ∧
      (0 : ℂ) + 2 = 2 ∧
      ∀ n : ℕ, 1 ≤ n → ∃ x y : ℂ, x ^ n + y ^ n = 2 ∧ ¬ (x = 1 ∧ y = 1)) ∧
    -- (c) the set is an ideal with a list of three generators, and there is no list of two
    ∃ I : Ideal ℤ[X], (I : Set ℤ[X]) = {f | 4 ∣ f.coeff 0 ∧ 2 ∣ f.coeff 1} ∧
      I = Ideal.span {4, 2 * X, X ^ 2} ∧ ∀ f g : ℤ[X], I ≠ Ideal.span {f, g} := by
  refine ⟨⟨fun x y z w h1 h2 => ⟨same_pair h1 h2, fun n _ => all_powers h1 h2 n⟩, by norm_num,
    by norm_num⟩, ⟨fun x y => ⟨fun h => ?_, ?_⟩, fun x y => only_one, by norm_num,
    fun n => one_is_not_enough⟩, J, rfl, J_eq, not_two⟩
  · exact only_one (by simpa using h 1 le_rfl) (h 2 (by norm_num))
  · rintro ⟨rfl, rfl⟩ n _
    norm_num

end Arche.Lessons.Next.N9Climb.ShortLists
