import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic

noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace Arche.Lessons.FiniteEquations.Kloosterman

variable (p : ℕ) [Fact p.Prime]

/-- `K(a, b) = ∑ e(ax + bx⁻¹)` over the nonzero remainders `x`, with `e(t) = e^{2πit/p}`. -/
def K (a b : ZMod p) : ℂ := ∑ x : (ZMod p)ˣ, ZMod.stdAddChar (a * x + b * (x⁻¹ : (ZMod p)ˣ) : ZMod p)

/-- The sum of the statement, for integers `a` and `b`. -/
def sum (a b : ℤ) : ℂ := ∑ x ∈ Icc 1 (p - 1),
  Complex.exp (2 * Real.pi * Complex.I * (a * x + b * ((x : ZMod p)⁻¹).val) / p)

/-- The number `E` of the `(x, y, z, w)` with nonzero entries, `x + y = z + w` and
`x⁻¹ + y⁻¹ = z⁻¹ + w⁻¹`. -/
def solutions : Finset (((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ)) :=
  univ.filter fun v => (v.1.1 + v.1.2 : ZMod p) = v.2.1 + v.2.2 ∧
    ((v.1.1⁻¹ : (ZMod p)ˣ) + (v.1.2⁻¹ : (ZMod p)ˣ) : ZMod p) = (v.2.1⁻¹ : (ZMod p)ˣ) + (v.2.2⁻¹ : (ZMod p)ˣ)

variable {p}

lemma sum_eq (a b : ℤ) : sum p a b = K p a b := by
  have pp : p.Prime := Fact.out
  have term (x : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (a * x + b * ((x : ZMod p)⁻¹).val) / p) =
      ZMod.stdAddChar ((a : ZMod p) * x + b * (x : ZMod p)⁻¹ : ZMod p) := by
    have h := ZMod.stdAddChar_coe (N := p) (a * x + b * ((x : ZMod p)⁻¹).val)
    push_cast at h
    rw [ZMod.natCast_zmod_val] at h
    exact h.symm
  rw [sum, sum_congr rfl fun x _ => term x, K]
  have zero {x : ℕ} (hx : x ∈ Icc 1 (p - 1)) : (x : ZMod p) ≠ 0 := by
    have := mem_Icc.mp hx
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => by have := Nat.le_of_dvd (by omega) d; have := pp.pos; omega
  refine sum_bij' (fun x hx => Units.mk0 (x : ZMod p) (zero hx)) (fun u _ => (u : ZMod p).val)
    (fun _ _ => mem_univ _) (fun u _ => ?_) (fun x hx => ?_) (fun u _ => ?_) fun x hx => ?_
  · have := ZMod.val_lt (u : ZMod p)
    have : (u : ZMod p).val ≠ 0 := (ZMod.val_ne_zero _).mpr u.ne_zero
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · have := mem_Icc.mp hx
    exact ZMod.val_cast_of_lt (by have := pp.pos; omega)
  · ext; simp
  · simp

/-- The sum of a character over all remainders. -/
lemma orth (t : ZMod p) : ∑ a : ZMod p, (ZMod.stdAddChar (a * t) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have := AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p)
  rw [this, ZMod.card]
  push_cast
  rfl

/-- Step 1. `|K|⁴ = K²K̄²` is a sum of terms `e(a(x+y-z-w) + b(x⁻¹+y⁻¹-z⁻¹-w⁻¹))`. -/
lemma expand (a b : ZMod p) : ((‖K p a b‖ ^ 4 : ℝ) : ℂ) =
    ∑ v : ((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod p)ˣ × (ZMod p)ˣ),
      ZMod.stdAddChar (a * (v.1.1 + v.1.2 - (v.2.1 + v.2.2)) : ZMod p) *
        ZMod.stdAddChar (b * ((v.1.1⁻¹ : (ZMod p)ˣ) + (v.1.2⁻¹ : (ZMod p)ˣ) -
          ((v.2.1⁻¹ : (ZMod p)ˣ) + (v.2.2⁻¹ : (ZMod p)ˣ))) : ZMod p) := by
  have n : ((‖K p a b‖ ^ 4 : ℝ) : ℂ) = (K p a b * K p a b) * (conj (K p a b) * conj (K p a b)) := by
    have := Complex.mul_conj (K p a b)
    rw [Complex.normSq_eq_norm_sq] at this
    push_cast at this ⊢
    linear_combination -(K p a b * conj (K p a b) + ‖K p a b‖ ^ 2) * this
  have c : conj (K p a b) = ∑ x : (ZMod p)ˣ, ZMod.stdAddChar (-(a * x + b * (x⁻¹ : (ZMod p)ˣ)) : ZMod p) := by
    rw [K, map_sum]
    exact sum_congr rfl fun x _ => (AddChar.map_neg_eq_conj _ _).symm
  rw [n, c, K, sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product', sum_mul_sum, ← sum_product']
  refine sum_congr rfl fun v _ => ?_
  simp only [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Step 1. `∑ |K(a, b)|⁴ = p²E`, over all remainders `a` and `b`. -/
lemma moment : ∑ a : ZMod p, ∑ b : ZMod p, ‖K p a b‖ ^ 4 = (p : ℝ) ^ 2 * (solutions p).card := by
  have : ((∑ a : ZMod p, ∑ b : ZMod p, ‖K p a b‖ ^ 4 : ℝ) : ℂ) = (p : ℂ) ^ 2 * (solutions p).card := by
    simp only [Complex.ofReal_sum, expand]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    simp only [← mul_sum, ← sum_mul, orth, sub_eq_zero]
    rw [solutions, card_filter]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> first | tauto | ring
  exact_mod_cast this

/-- Step 2. For `x + y ≠ 0` divide: `xy = (x + y)/(x⁻¹ + y⁻¹) = zw`, so `{z, w} = {x, y}`. -/
lemma pairs {x y z w : (ZMod p)ˣ} (s : (x + y : ZMod p) = z + w)
    (i : ((x⁻¹ : (ZMod p)ˣ) + (y⁻¹ : (ZMod p)ˣ) : ZMod p) = (z⁻¹ : (ZMod p)ˣ) + (w⁻¹ : (ZMod p)ˣ))
    (h : (x + y : ZMod p) ≠ 0) : (z = x ∧ w = y) ∨ (z = y ∧ w = x) := by
  have quot (x y : (ZMod p)ˣ) (h : (x + y : ZMod p) ≠ 0) :
      (x * y : ZMod p) = (x + y) / ((x⁻¹ : (ZMod p)ˣ) + (y⁻¹ : (ZMod p)ˣ)) := by
    have e : ((x⁻¹ : (ZMod p)ˣ) + (y⁻¹ : (ZMod p)ˣ) : ZMod p) = (x + y) / (x * y) := by
      have := x.ne_zero; have := y.ne_zero
      push_cast; field_simp; ring
    rw [e, div_div_cancel₀ h]
  have prod : (x * y : ZMod p) = z * w := by rw [quot x y h, quot z w (s ▸ h), s, i]
  have r : ((z : ZMod p) - x) * (z - y) = 0 := by linear_combination prod - (z : ZMod p) * s
  rcases mul_eq_zero.mp r with r | r
  · have zx := sub_eq_zero.mp r
    exact Or.inl ⟨Units.ext zx, Units.ext (by linear_combination -s - zx)⟩
  · have zy := sub_eq_zero.mp r
    exact Or.inr ⟨Units.ext zy, Units.ext (by linear_combination -s - zy)⟩

/-- Step 2. `E ≤ 3(p - 1)²`. -/
lemma few : (solutions p).card ≤ 3 * (p - 1) ^ 2 := by
  have c : (univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card = (p - 1) ^ 2 := by
    rw [card_univ, Fintype.card_prod, ZMod.card_units, sq]
  have sub : solutions p ⊆ (univ.image fun u : (ZMod p)ˣ × (ZMod p)ˣ => ((u.1, -u.1), (u.2, -u.2))) ∪
      (univ.image fun u : (ZMod p)ˣ × (ZMod p)ˣ => (u, u)) ∪
      univ.image fun u : (ZMod p)ˣ × (ZMod p)ˣ => (u, (u.2, u.1)) := by
    rintro ⟨⟨x, y⟩, z, w⟩ hv
    obtain ⟨-, s, i⟩ := mem_filter.mp hv
    change (x + y : ZMod p) = z + w at s
    simp only [mem_union, mem_image, mem_univ, true_and, Prod.ext_iff, Prod.exists]
    by_cases h : (x + y : ZMod p) = 0
    · have h' : (z + w : ZMod p) = 0 := s ▸ h
      refine Or.inl (Or.inl ⟨x, z, ⟨rfl, Units.ext ?_⟩, rfl, Units.ext ?_⟩) <;> push_cast
      · exact (eq_neg_of_add_eq_zero_right h).symm
      · exact (eq_neg_of_add_eq_zero_right h').symm
    · rcases pairs s i h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨z, w, ⟨rfl, rfl⟩, rfl, rfl⟩)
      · exact Or.inr ⟨w, z, ⟨rfl, rfl⟩, rfl, rfl⟩
  have h₁ := card_le_card sub
  have h₂ := card_union_le ((univ.image fun u : (ZMod p)ˣ × (ZMod p)ˣ => ((u.1, -u.1), (u.2, -u.2))) ∪
      (univ.image fun u : (ZMod p)ˣ × (ZMod p)ˣ => (u, u)))
      (univ.image fun u : (ZMod p)ˣ × (ZMod p)ˣ => (u, (u.2, u.1)))
  have h₃ := card_union_le (univ.image fun u : (ZMod p)ˣ × (ZMod p)ˣ => ((u.1, -u.1), (u.2, -u.2)))
      (univ.image fun u : (ZMod p)ˣ × (ZMod p)ˣ => (u, u))
  have i₁ := card_image_le (s := (univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ))) (f := fun u => ((u.1, -u.1), (u.2, -u.2)))
  have i₂ := card_image_le (s := (univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ))) (f := fun u => (u, u))
  have i₃ := card_image_le (s := (univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ))) (f := fun u => (u, (u.2, u.1)))
  rw [c] at i₁ i₂ i₃
  omega

/-- Step 3. Replacing `x` by `tx` gives `K(a, b) = K(at, bt⁻¹)`. -/
lemma shift (a b : ZMod p) (t : (ZMod p)ˣ) : K p (a * t) (b * (t⁻¹ : (ZMod p)ˣ)) = K p a b := by
  unfold K
  rw [← Equiv.sum_comp (Equiv.mulLeft t) fun x : (ZMod p)ˣ =>
    ZMod.stdAddChar (a * x + b * (x⁻¹ : (ZMod p)ˣ) : ZMod p)]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.coe_mulLeft, mul_inv, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]

/-- Step 3. The `p - 1` pairs `(at, bt⁻¹)` are different. -/
lemma repetition {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    ((p : ℝ) - 1) * ‖K p a b‖ ^ 4 ≤ ∑ a : ZMod p, ∑ b : ZMod p, ‖K p a b‖ ^ 4 := by
  have one : 1 ≤ p := (Fact.out : p.Prime).one_le
  let f (t : (ZMod p)ˣ) : ZMod p × ZMod p := (a * t, b * (t⁻¹ : (ZMod p)ˣ))
  have inj : Function.Injective f := fun s t h =>
    Units.ext (mul_left_cancel₀ ha (congrArg Prod.fst h))
  calc ((p : ℝ) - 1) * ‖K p a b‖ ^ 4 = ∑ t : (ZMod p)ˣ, ‖K p (f t).1 (f t).2‖ ^ 4 := by
        rw [sum_congr rfl fun t _ => by rw [shift a b t], sum_const, card_univ, ZMod.card_units,
          nsmul_eq_mul, Nat.cast_sub one, Nat.cast_one]
    _ = ∑ v ∈ univ.image f, ‖K p v.1 v.2‖ ^ 4 :=
        (sum_image (f := fun v : ZMod p × ZMod p => ‖K p v.1 v.2‖ ^ 4) fun _ _ _ _ h => inj h).symm
    _ ≤ ∑ v : ZMod p × ZMod p, ‖K p v.1 v.2‖ ^ 4 :=
        sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = _ := Fintype.sum_prod_type _

/-- Step 3. `|K(a, b)|⁴ < 3p³`. -/
lemma fourth {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) : ‖K p a b‖ ^ 4 < 3 * (p : ℝ) ^ 3 := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : ((solutions p).card : ℝ) ≤ 3 * ((p : ℝ) - 1) ^ 2 := by
    have : ((solutions p).card : ℝ) ≤ ((3 * (p - 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast few
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by exact_mod_cast (by linarith : (1 : ℝ) ≤ p)),
      Nat.cast_one, Nat.cast_ofNat] at this
  have h : ((p : ℝ) - 1) * ‖K p a b‖ ^ 4 ≤ ((p : ℝ) - 1) * (3 * p ^ 2 * (p - 1)) := by
    refine ((repetition ha b).trans_eq moment).trans ?_
    refine (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (by ring)
  have := le_of_mul_le_mul_left h (by linarith)
  nlinarith [sq_nonneg (p : ℝ), (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)]

/-- nt.finite-equations.kloosterman.proof. For every prime `p` and integers `a`, `b`, both not divisible
by `p`, the sum `K(a, b)` has absolute value less than `2p^{3/4}`. -/
theorem kloosterman (p : ℕ) (hp : p.Prime) (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (_hb : ¬ (p : ℤ) ∣ b) :
    ‖∑ x ∈ Icc 1 (p - 1),
      Complex.exp (2 * Real.pi * Complex.I * (a * x + b * ((x : ZMod p)⁻¹).val) / p)‖ <
      2 * (p : ℝ) ^ (3 / 4 : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have a0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ‖sum p a b‖ < _
  rw [sum_eq]
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ((fourth a0 b).trans ?_)
  have e : (2 * (p : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 16 * (p : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul p0.le,
      ← Real.rpow_natCast (p : ℝ) 3]
    norm_num
  rw [e]
  nlinarith [pow_pos p0 3]

end Arche.Lessons.FiniteEquations.Kloosterman
