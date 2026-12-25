import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Semifield

set_option autoImplicit false

namespace Arche.Developments.NameForEveryNumber.Claim2

/-!
Certificate for the claim `m2` of `dev.nt.approx.convergents.name-for-every-number`, stated in the
section "A rectangle that never ends".
-/

noncomputable section

/-- The number of squares that are cut from a strip with the sides `s.1 ≥ s.2`: as many squares of
side `s.2` as fit. -/
def squares (s : ℝ × ℝ) : ℤ := ⌊s.1 / s.2⌋

/-- The strip that is left when these squares are cut off, the longer side first. -/
def cut (s : ℝ × ℝ) : ℝ × ℝ := (s.2, s.1 - squares s * s.2)

/-- The strip after `n` steps, for a rectangle with the sides `a` and `b`. The longer side is
written first. If the second side of a strip is `0`, nothing is left and the cutting has ended. -/
def strip (a b : ℝ) (n : ℕ) : ℝ × ℝ := cut^[n] (max a b, min a b)

/-- After some number of steps nothing is left. -/
def Ends (a b : ℝ) : Prop := ∃ n, (strip a b n).2 = 0

lemma strip_succ (a b : ℝ) (n : ℕ) : strip a b (n + 1) = cut (strip a b n) :=
  Function.iterate_succ_apply' _ _ _

/-- What a cut does to a strip with the sides `a ≥ b > 0`: at least one square is cut off, the
squares fit, no further square fits, and the longer side of the rest is `b`. -/
lemma cut_facts {s : ℝ × ℝ} (h0 : 0 < s.2) (h : s.2 ≤ s.1) :
    1 ≤ squares s ∧ (cut s).1 = s.2 ∧ 0 ≤ (cut s).2 ∧ (cut s).2 < s.2 := by
  have l : (squares s : ℝ) ≤ s.1 / s.2 := Int.floor_le _
  have u : s.1 / s.2 < squares s + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h0] at l
  rw [div_lt_iff₀ h0] at u
  refine ⟨Int.le_floor.mpr ?_, rfl, ?_, ?_⟩
  · rw [Int.cast_one, one_le_div h0]; exact h
  · change 0 ≤ s.1 - squares s * s.2; linarith
  · change s.1 - squares s * s.2 < s.2; linarith

/-- Euclid's algorithm: if both sides are whole multiples of `g`, the cutting ends. -/
lemma ends_multiples {g : ℝ} (hg : 0 < g) (n : ℕ) :
    ∀ m : ℕ, ∃ k, (cut^[k] ((m : ℝ) * g, (n : ℝ) * g)).2 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp⟩
    · obtain ⟨k, hk⟩ := ih _ (Nat.mod_lt m hn) n
      refine ⟨k + 1, ?_⟩
      have e : cut ((m : ℝ) * g, (n : ℝ) * g) = ((n : ℝ) * g, ((m % n : ℕ) : ℝ) * g) := by
        have f : squares ((m : ℝ) * g, (n : ℝ) * g) = ((m / n : ℕ) : ℤ) := by
          unfold squares
          simp only
          rw [mul_div_mul_right _ _ hg.ne', ← Nat.floor_div_eq_div (K := ℝ) m n,
            Int.natCast_floor_eq_floor (by positivity)]
        have d : (m : ℝ) = n * (m / n : ℕ) + (m % n : ℕ) := by
          exact_mod_cast (Nat.div_add_mod m n).symm
        unfold cut
        rw [f]
        refine Prod.ext rfl ?_
        simp only [Int.cast_natCast]
        linear_combination g * d
      rw [Function.iterate_succ_apply, e]
      exact hk

/-- A rational ratio: the cutting ends. -/
lemma ends_of_rational {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ¬ Irrational (a / b)) :
    Ends a b := by
  obtain ⟨r, hr⟩ : ∃ r : ℚ, (r : ℝ) = a / b := by simpa [Irrational] using h
  have r0 : (0 : ℝ) < r := hr ▸ div_pos ha hb
  have r0' : 0 < r := by exact_mod_cast r0
  have d0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have g0 : 0 < b / r.den := div_pos hb d0
  have eb : b = (r.den : ℝ) * (b / r.den) := by field_simp
  have ea : a = (r.num.toNat : ℝ) * (b / r.den) := by
    have n : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr r0').le
    have c : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
    rw [n, mul_div_assoc', mul_comm, mul_div_assoc, ← c, hr]
    field_simp
  unfold Ends strip
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_left hab]
    have := ends_multiples g0 r.num.toNat r.den
    rwa [← ea, ← eb] at this
  · rw [max_eq_left hab, min_eq_right hab]
    have := ends_multiples g0 r.den r.num.toNat
    rwa [← ea, ← eb] at this

/-- An irrational ratio stays irrational, so there is always something left. -/
lemma never_ends {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Irrational (a / b)) (n : ℕ) :
    0 < (strip a b n).2 ∧ (strip a b n).2 ≤ (strip a b n).1 ∧
      Irrational ((strip a b n).1 / (strip a b n).2) := by
  induction n with
  | zero =>
    refine ⟨lt_min ha hb, min_le_max, ?_⟩
    change Irrational (max a b / min a b)
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, min_eq_left hab, ← inv_div]; exact h.inv
    · rw [max_eq_left hab, min_eq_right hab]; exact h
  | succ n ih =>
    obtain ⟨p, l, i⟩ := ih
    rw [strip_succ]
    generalize strip a b n = s at p l i
    obtain ⟨-, -, c0, c1⟩ := cut_facts p l
    have e : (cut s).2 = (s.1 / s.2 - squares s) * s.2 := by
      change s.1 - squares s * s.2 = _
      field_simp
    have j : Irrational (s.1 / s.2 - squares s) := i.sub_intCast _
    have ne : (cut s).2 ≠ 0 := by rw [e]; exact mul_ne_zero j.ne_zero p.ne'
    refine ⟨lt_of_le_of_ne c0 ne.symm, c1.le, ?_⟩
    have : (cut s).1 / (cut s).2 = (s.1 / s.2 - squares s)⁻¹ := by
      rw [e]
      change s.2 / _ = _
      rw [div_mul_cancel_right₀ p.ne']
    rw [this]
    exact j.inv

lemma root_bounds : √2 ^ 2 = 2 ∧ 1.4 < √2 ∧ √2 < 1.5 :=
  ⟨Real.sq_sqrt (by norm_num), Real.lt_sqrt_of_sq_lt (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- For the sides `√2` and `1`: after the first step the ratio of the sides is always `√2 + 1`. -/
lemma root_ratio (n : ℕ) : (strip √2 1 (n + 1)).1 / (strip √2 1 (n + 1)).2 = √2 + 1 := by
  obtain ⟨S, l, u⟩ := root_bounds
  have i : Irrational (√2 / 1) := by rw [div_one]; exact irrational_sqrt_two
  induction n with
  | zero =>
    have f : squares (√2, 1) = 1 := by
      unfold squares
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have : strip √2 1 (0 + 1) = (1, √2 - 1) := by
      change cut (max √2 1, min √2 1) = _
      rw [max_eq_left (by linarith), min_eq_right (by linarith), cut, f]
      norm_num
    rw [this, div_eq_iff (by simp only; linarith)]
    linarith
  | succ n ih =>
    have p := (never_ends (by linarith) one_pos i (n + 1)).1
    rw [strip_succ]
    generalize strip √2 1 (n + 1) = s at p ih
    have f : squares s = 2 := by
      unfold squares
      rw [ih, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have s1 : s.1 = (√2 + 1) * s.2 := (div_eq_iff p.ne').mp ih
    have e : cut s = (s.2, (√2 - 1) * s.2) := by
      rw [cut, f, s1]
      refine Prod.ext rfl ?_
      push_cast
      ring
    rw [e, div_eq_iff (mul_pos (by linarith) p).ne']
    linear_combination (-s.2) * S

/-- The claim `m2`. -/
theorem certificate :
    -- the ratio of the first strip lies between 2 and 3
    (1 / (√2 - 1) = √2 + 1 ∧ 2 < √2 + 1 ∧ √2 + 1 < 3) ∧
    -- and after two squares it comes back
    1 / ((√2 + 1) - 2) = √2 + 1 ∧
    -- the rule of the cutting: from a strip with the sides a ≥ b > 0 at least one square is cut,
    -- the rest has the sides b and a - ⌊a/b⌋ b, and no further square of side b fits
    (∀ a b : ℝ, 0 < b → b ≤ a → 1 ≤ squares (a, b) ∧ cut (a, b) = (b, a - ⌊a / b⌋ * b) ∧
      0 ≤ a - ⌊a / b⌋ * b ∧ a - ⌊a / b⌋ * b < b) ∧
    -- positive sides with a rational ratio: the cutting ends
    (∀ a b : ℝ, 0 < a → 0 < b → (∃ r : ℚ, a / b = r) → Ends a b) ∧
    -- positive sides with an irrational ratio: it does not end
    (∀ a b : ℝ, 0 < a → 0 < b → Irrational (a / b) → ¬ Ends a b) ∧
    -- for √2 and 1 it does not end, and the numbers of squares are 1, 2, 2, 2, …
    (¬ Ends √2 1 ∧ squares (strip √2 1 0) = 1 ∧ ∀ n, squares (strip √2 1 (n + 1)) = 2) := by
  obtain ⟨S, l, u⟩ := root_bounds
  have E : 1 / (√2 - 1) = √2 + 1 := by
    rw [div_eq_iff (by linarith)]; linear_combination -S
  have no {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Irrational (a / b)) : ¬ Ends a b :=
    fun ⟨n, hn⟩ => (never_ends ha hb h n).1.ne' hn
  refine ⟨⟨E, by linarith, by linarith⟩, ?_, fun a b hb hab => ?_, fun a b ha hb ⟨r, hr⟩ => ?_,
    fun a b => no, no (by linarith) one_pos ?_, ?_, fun n => ?_⟩
  · rw [show √2 + 1 - 2 = √2 - 1 by ring, E]
  · obtain ⟨h1, -, h2, h3⟩ := cut_facts (s := (a, b)) hb hab
    exact ⟨h1, rfl, h2, h3⟩
  · exact ends_of_rational ha hb fun h => h ⟨r, hr.symm⟩
  · rw [div_one]; exact irrational_sqrt_two
  · change ⌊max √2 1 / min √2 1⌋ = 1
    rw [max_eq_left (by linarith), min_eq_right (by linarith), Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · unfold squares
    rw [root_ratio, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

end

end Arche.Developments.NameForEveryNumber.Claim2
