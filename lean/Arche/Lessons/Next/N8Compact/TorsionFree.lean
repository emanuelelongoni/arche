import Arche.Lessons.Next.N8Compact.Signs
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.MinimalAxioms

namespace Arche.Lessons.Next.N8Compact.TorsionFree

open Signs
universe u

/-- The set of pairs of integers. -/
@[ext] structure Pairs where
  i : ℤ
  j : ℤ
deriving DecidableEq

/-- `(-1)^k` for an integer `k`. -/
def sgn (k : ℤ) : ℤ := (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ)

theorem sgn_add (k m : ℤ) : sgn (k + m) = sgn k * sgn m := by simp [sgn, zpow_add]
theorem sgn_neg (k : ℤ) : sgn (-k) = sgn k := by
  rw [sgn, zpow_neg, ← inv_zpow]; rfl
theorem sgn_zero : sgn 0 = 1 := rfl
theorem sgn_one : sgn 1 = -1 := rfl
theorem sgn_sq (k : ℤ) : sgn k * sgn k = 1 := by
  rw [sgn, ← Units.val_mul, Int.units_mul_self]; rfl

namespace Pairs

instance : Mul Pairs := ⟨fun p q => ⟨p.i + q.i, sgn q.i * p.j + q.j⟩⟩
instance : One Pairs := ⟨⟨0, 0⟩⟩
instance : Inv Pairs := ⟨fun p => ⟨-p.i, -(sgn p.i * p.j)⟩⟩

theorem mul_def (i j k l : ℤ) : (⟨i, j⟩ * ⟨k, l⟩ : Pairs) = ⟨i + k, sgn k * j + l⟩ := rfl
theorem one_def : (1 : Pairs) = ⟨0, 0⟩ := rfl
theorem inv_def (i j : ℤ) : (⟨i, j⟩ : Pairs)⁻¹ = ⟨-i, -(sgn i * j)⟩ := rfl

/-- Step 1, both ways to set the brackets. -/
theorem triple (i j k l m n : ℤ) :
    ((⟨i, j⟩ * ⟨k, l⟩) * ⟨m, n⟩ : Pairs) = ⟨i + k + m, sgn (k + m) * j + sgn m * l + n⟩ ∧
    (⟨i, j⟩ * (⟨k, l⟩ * ⟨m, n⟩) : Pairs) = ⟨i + k + m, sgn (k + m) * j + sgn m * l + n⟩ := by
  simp only [mul_def, sgn_add, Pairs.mk.injEq]
  refine ⟨⟨trivial, by ring⟩, by ring, by ring⟩

/-- Step 1: this is a group. -/
instance : Group Pairs :=
  Group.ofLeftAxioms
    (fun p q r => (triple p.i p.j q.i q.j r.i r.j).1.trans (triple p.i p.j q.i q.j r.i r.j).2.symm)
    (fun ⟨i, j⟩ => by simp [one_def, mul_def])
    (fun ⟨i, j⟩ => by
      rw [inv_def, mul_def, one_def, mul_neg, ← mul_assoc, sgn_sq]; simp)

/-- Step 2: the powers. -/
theorem pow_i (p : Pairs) (n : ℕ) : (p ^ n).i = n * p.i := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ]
    change (p ^ n).i + p.i = _
    rw [ih]; push_cast; ring

theorem pow_zero_left (j : ℤ) (n : ℕ) : (⟨0, j⟩ : Pairs) ^ n = ⟨0, n * j⟩ := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ, ih, mul_def, sgn_zero]
    congr 1; push_cast; ring

/-- Step 2: no element except `(0,0)` has finite order. -/
theorem torsion_free (p : Pairs) (hp : p ≠ 1) (n : ℕ) (hn : 1 ≤ n) : p ^ n ≠ 1 := by
  intro h
  have n0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hi : p.i = 0 := by
    have := (pow_i p n).symm.trans (congrArg Pairs.i h)
    exact (mul_eq_zero.mp this).resolve_left n0
  obtain ⟨i, j⟩ := p
  obtain rfl : i = 0 := hi
  rw [pow_zero_left] at h
  have : (n : ℤ) * j = 0 := congrArg Pairs.j h
  exact hp (by rw [(mul_eq_zero.mp this).resolve_left n0]; rfl)

/-- The two elements `a = (1,0)` and `b = (0,1)`. -/
def a : Pairs := ⟨1, 0⟩
def b : Pairs := ⟨0, 1⟩

theorem a_mul_b : a * b = ⟨1, 1⟩ := by decide
theorem b_inv_mul_a : b⁻¹ * a = ⟨1, 1⟩ := by decide

/-- Step 3: `a b a⁻¹ = b⁻¹`. -/
theorem turns : a * b * a⁻¹ = b⁻¹ := by
  rw [a_mul_b, ← b_inv_mul_a, mul_inv_cancel_right]

end Pairs

open Pairs

section
variable {G : Type u} [Group G]

/-- If `b > 1`, then `a b a⁻¹ = b⁻¹` is impossible. -/
theorem no_turn [LinearOrder G] (hG : Compatible G) {a b : G} (h : a * b * a⁻¹ = b⁻¹) :
    ¬ 1 < b := by
  intro pos
  have h1 : 1 < b⁻¹ := by
    have := (hG a⁻¹ _ _ (hG a _ _ pos).1).2
    rwa [mul_one, mul_inv_cancel, h] at this
  have h2 : b < b * b⁻¹ := by simpa using (hG b _ _ h1).1
  rw [mul_inv_cancel] at h2
  exact lt_irrefl _ (pos.trans h2)

/-- All signs turned round: the opposite order is compatible too. -/
theorem reverse [lo : LinearOrder G] (hG : Compatible G) :
    @Compatible G _ (inferInstanceAs (LinearOrder Gᵒᵈ)) := fun g x y h => hG g y x h

/-- "What is true": no product of conjugates of an element `≠ 1` is `1`. -/
theorem no_product (hG : Orderable G) {g : G} (hg : g ≠ 1) : 1 ∉ P fun _ : Unit => g := by
  obtain ⟨lo, hG⟩ := hG
  intro h1
  rcases lt_or_gt_of_ne hg with h | h
  · exact lt_irrefl _
      (@one_lt_of_mem_P G _ (inferInstanceAs (LinearOrder Gᵒᵈ)) (reverse hG) _ _ (fun _ => h) _ h1)
  · exact lt_irrefl _ (one_lt_of_mem_P hG (fun _ => h) h1)

/-- "What is true": no element except `1` has finite order. -/
theorem no_finite_order (hG : Orderable G) {g : G} (hg : g ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    g ^ n ≠ 1 := by
  intro h
  refine no_product hG hg ⟨List.replicate n (1, ()), ?_, ?_⟩
  · simpa using (by omega : n ≠ 0)
  · simp [word, h]
end

/-- "What is true": the comparison of the first and then of the second entries is preserved by
multiplication on the left. -/
theorem left_order : ∃ _ : LinearOrder Pairs,
    (∀ p q : Pairs, p < q ↔ p.i < q.i ∨ p.i = q.i ∧ p.j < q.j) ∧
    ∀ g x y : Pairs, x < y → g * x < g * y := by
  let f : Pairs → ℤ ×ₗ ℤ := fun p => toLex (p.i, p.j)
  have inj : Function.Injective f := fun p q h => by
    have := toLex.injective h
    exact Pairs.ext (congrArg Prod.fst this) (congrArg Prod.snd this)
  let lo : LinearOrder Pairs := LinearOrder.lift' f inj
  have lt (p q : Pairs) : p < q ↔ p.i < q.i ∨ p.i = q.i ∧ p.j < q.j :=
    Prod.Lex.toLex_lt_toLex
  refine ⟨lo, lt, fun g x y h => ?_⟩
  rw [lt] at h ⊢
  change g.i + x.i < g.i + y.i ∨ g.i + x.i = g.i + y.i ∧
    sgn x.i * g.j + x.j < sgn y.i * g.j + y.j
  rcases h with h | ⟨h, h'⟩
  · exact .inl (by omega)
  · exact .inr ⟨by omega, by rw [h]; omega⟩

/-- logic.compact.false-torsion-free.witness. The group of pairs with
`(i,j)(k,l) = (i+k, (-1)^k j + l)` has no element `≠ 1` of finite order and cannot be ordered.
The last four parts are the paragraph "What is true". -/
theorem false_torsion_free :
    (∀ i j k l : ℤ, (⟨i, j⟩ * ⟨k, l⟩ : Pairs) = ⟨i + k, ((-1 : ℤˣ) ^ k : ℤˣ) * j + l⟩) ∧
    (∀ p : Pairs, p ≠ 1 → ∀ n : ℕ, 1 ≤ n → p ^ n ≠ 1) ∧
    ¬ Orderable Pairs ∧
    (∀ (G : Type u) [Group G], Orderable G → ∀ g : G, g ≠ 1 →
      (∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1) ∧ 1 ∉ P fun _ : Unit => g) ∧
    b ≠ 1 ∧ b * (a * b * a⁻¹) = 1 ∧
    ∃ _ : LinearOrder Pairs,
      (∀ p q : Pairs, p < q ↔ p.i < q.i ∨ p.i = q.i ∧ p.j < q.j) ∧
      ∀ g x y : Pairs, x < y → g * x < g * y := by
  have b1 : b ≠ 1 := fun h => one_ne_zero (congrArg Pairs.j h : (1 : ℤ) = 0)
  refine ⟨mul_def, torsion_free, ?_, fun G _ hG g hg =>
    ⟨no_finite_order hG hg, no_product hG hg⟩, b1, by rw [turns, mul_inv_cancel], left_order⟩
  rintro ⟨lo, hG⟩
  rcases lt_or_gt_of_ne b1 with h | h
  · exact @no_turn Pairs _ (inferInstanceAs (LinearOrder Pairsᵒᵈ)) (reverse hG) _ _ turns h
  · exact no_turn hG turns h

end Arche.Lessons.Next.N8Compact.TorsionFree
