import Arche.Developments.ThreeBooks.Claim5
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.ThreeBooks.Claim4

/-!
Certificate for the claim `m4` of `dev.set.numbers.unique.three-books`, stated in the section "Can two
numbers change places?".
-/

universe u

/-- The laws of an ordered field for a relation `lt` on a field, as the page lists them: of two
different elements exactly one is the smaller (and none is smaller than itself), the relation is
transitive, and one may add the same element on both sides, or multiply both by the same positive
one. -/
structure IsFieldOrder {F : Type u} [Field F] (lt : F → F → Prop) : Prop where
  irrefl : ∀ x, ¬ lt x x
  one_smaller : ∀ x y, x ≠ y → (lt x y ∧ ¬ lt y x) ∨ (lt y x ∧ ¬ lt x y)
  trans : ∀ x y z, lt x y → lt y z → lt x z
  add : ∀ x y z, lt x y → lt (x + z) (y + z)
  mul : ∀ x y z, lt 0 z → lt x y → lt (x * z) (y * z)

/-- The order of an ordered field in Mathlib's sense satisfies these laws. -/
theorem usual {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    IsFieldOrder (fun x y : F => x < y) where
  irrefl := lt_irrefl
  one_smaller _ _ h := (lt_or_gt_of_ne h).imp (fun h => ⟨h, h.asymm⟩) fun h => ⟨h, h.asymm⟩
  trans _ _ _ := lt_trans
  add _ _ z h := add_lt_add_left h z
  mul _ _ _ hz h := mul_lt_mul_of_pos_right h hz

/-- An order that one gets by comparing the images under a map that respects sums and products. -/
theorem IsFieldOrder.comap {F : Type u} [Field F] {lt : F → F → Prop} (h : IsFieldOrder lt)
    (e : F ≃+* F) : IsFieldOrder fun x y => lt (e x) (e y) where
  irrefl x := h.irrefl _
  one_smaller x y hne := h.one_smaller _ _ (e.injective.ne hne)
  trans _ _ _ := h.trans _ _ _
  add x y z hxy := by simpa only [map_add] using h.add _ _ (e z) hxy
  mul x y z hz hxy := by
    rw [map_zero] at hz
    simpa only [map_mul] using h.mul _ _ _ hz hxy

theorem sqrt_sq : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- `a + b √2 = 0` with fractions `a`, `b` only for `a = b = 0`. -/
theorem eq_zero {a b : ℚ} (h : (a : ℝ) + b * √2 = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    have hb' : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.2 hb
    refine irrational_sqrt_two ⟨-a / b, ?_⟩
    push_cast
    field_simp
    linarith
  subst hb
  exact ⟨by simpa using h, rfl⟩

theorem coords {a b c d : ℚ} (h : (a : ℝ) + b * √2 = c + d * √2) : a = c ∧ b = d := by
  have h1 := eq_zero (a := a - c) (b := b - d) (by push_cast; linarith)
  exact ⟨sub_eq_zero.1 h1.1, sub_eq_zero.1 h1.2⟩

/-- The margin note: `(a + b √2) (a - b √2) = a² - 2 b²` is `0` only if `a = b = 0`. -/
theorem norm_ne {a b : ℚ} (h : ¬ (a = 0 ∧ b = 0)) : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
  intro h0
  have h1 : ((a : ℝ) + b * √2) * (a + (-b : ℚ) * √2) = 0 := by
    have h2 : (a : ℝ) ^ 2 - 2 * b ^ 2 = 0 := by exact_mod_cast h0
    push_cast
    linear_combination h2 - (b : ℝ) ^ 2 * sqrt_sq
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact h (eq_zero h2)
  · have h3 := eq_zero h2
    exact h ⟨h3.1, neg_eq_zero.1 h3.2⟩

/-- The field of all numbers `a + b √2` with fractions `a` and `b`. -/
def Small : Subfield ℝ where
  carrier := {x | ∃ a b : ℚ, x = a + b * √2}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c + 2 * b * d, a * d + b * c, by
      push_cast; linear_combination (b : ℝ) * d * sqrt_sq⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    by_cases h : a = 0 ∧ b = 0
    · exact ⟨0, 0, by simp [h.1, h.2]⟩
    · have h1 : (a : ℝ) ^ 2 - 2 * b ^ 2 ≠ 0 := by exact_mod_cast norm_ne h
      refine ⟨a / (a ^ 2 - 2 * b ^ 2), -b / (a ^ 2 - 2 * b ^ 2), ?_⟩
      refine inv_eq_of_mul_eq_one_right ?_
      push_cast
      have e : ((a : ℝ) + b * √2) * (a / (a ^ 2 - 2 * b ^ 2) + -b / (a ^ 2 - 2 * b ^ 2) * √2)
          = (a ^ 2 - √2 * √2 * b ^ 2) / (a ^ 2 - 2 * b ^ 2) := by ring
      rw [e, sqrt_sq, div_self h1]

/-- The element `a + b √2` of the small world. -/
noncomputable def el (a b : ℚ) : Small := ⟨a + b * √2, a, b, rfl⟩

theorem el_surj (x : Small) : ∃ a b, x = el a b := by
  obtain ⟨_, a, b, rfl⟩ := x
  exact ⟨a, b, rfl⟩

theorem el_inj {a b c d : ℚ} (h : el a b = el c d) : a = c ∧ b = d := coords (Subtype.ext_iff.1 h)

theorem el_add (a b c d : ℚ) : el a b + el c d = el (a + c) (b + d) :=
  Subtype.ext (by simp only [el, Subfield.coe_add]; push_cast; ring)

theorem el_mul (a b c d : ℚ) : el a b * el c d = el (a * c + 2 * b * d) (a * d + b * c) :=
  Subtype.ext (by
    simp only [el, Subfield.coe_mul]; push_cast; linear_combination (b : ℝ) * d * sqrt_sq)

theorem el_rat (q : ℚ) : el q 0 = (q : Small) := Subtype.ext (by simp [el])

/-- The exchange `a + b √2 ↦ a - b √2`, defined by any fractions `a`, `b` that belong to `x`. -/
noncomputable def swap (x : Small) : Small :=
  el (el_surj x).choose (-(el_surj x).choose_spec.choose)

/-- It is well defined: other fractions give the same. -/
theorem swap_el (a b : ℚ) : swap (el a b) = el a (-b) := by
  have h := el_inj (el_surj (el a b)).choose_spec.choose_spec
  exact congrArg₂ (fun c d => el c (-d)) h.1.symm h.2.symm

theorem swap_swap (x : Small) : swap (swap x) = x := by
  obtain ⟨a, b, rfl⟩ := el_surj x
  rw [swap_el, swap_el, neg_neg]

/-- The exchange respects sums and products. -/
noncomputable def tau : Small ≃+* Small where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap
  map_add' x y := by
    obtain ⟨a, b, rfl⟩ := el_surj x
    obtain ⟨c, d, rfl⟩ := el_surj y
    simp only [el_add, swap_el, neg_add]
  map_mul' x y := by
    obtain ⟨a, b, rfl⟩ := el_surj x
    obtain ⟨c, d, rfl⟩ := el_surj y
    simp only [el_mul, swap_el]
    congr 1 <;> ring

theorem tau_el (a b : ℚ) : tau (el a b) = el a (-b) := swap_el a b

theorem tau_tau (x : Small) : tau (tau x) = x := swap_swap x

/-- The number `√2` of the small world. -/
noncomputable def root : Small := el 0 1

theorem root_coe : (root : ℝ) = √2 := by simp [root, el]

theorem tau_root : tau root = -root := by
  rw [root, tau_el]
  exact Subtype.ext (by simp [el])

theorem root_pos : 0 < root := by
  rw [← Subtype.coe_lt_coe, root_coe]
  exact Real.sqrt_pos.2 two_pos

/-- The second order: `x` is called smaller than `y` if `τ x < τ y`. -/
def Second (x y : Small) : Prop := tau x < tau y

theorem second_order : IsFieldOrder Second := usual.comap tau

theorem second_root : Second root 0 := by
  rw [Second, tau_root, map_zero]
  exact neg_neg_of_pos root_pos

/-- The claim `m4`. -/
theorem certificate :
    -- the numbers `a + b √2` with fractions `a`, `b` form a field (inside the real numbers)
    (Small : Set ℝ) = {x | ∃ a b : ℚ, x = a + b * √2} ∧
    -- the exchange is well defined: there is exactly one map with this rule
    (∃! t : Small → Small, ∀ a b : ℚ, ((t (el a b) : Small) : ℝ) = a - b * √2) ∧
    -- it is `tau`, a bijection that respects sums and products and exchanges `√2` and `-√2`
    ((∀ a b : ℚ, ((el a b : Small) : ℝ) = a + b * √2 ∧ ((tau (el a b) : Small) : ℝ) = a - b * √2) ∧
      Function.Bijective tau ∧ (∀ x y, tau (x + y) = tau x + tau y) ∧
      (∀ x y, tau (x * y) = tau x * tau y) ∧
      (root : ℝ) = √2 ∧ tau root = -root ∧ tau (-root) = root) ∧
    -- the usual order and the one by `tau` satisfy the laws, and in the second one `√2` is negative
    (IsFieldOrder (fun x y : Small => x < y) ∧ 0 < root ∧
      IsFieldOrder (fun x y : Small => tau x < tau y) ∧
      tau root < tau 0) ∧
    -- among the real numbers `√2` is a square and `-√2` is not
    ((∃ z : ℝ, √2 = z ^ 2) ∧ ¬ ∃ z : ℝ, -√2 = z ^ 2) ∧
    -- the identity is the only bijection of the real numbers that respects sums and products
    ∀ f : ℝ → ℝ, (Function.Bijective f ∧ (∀ x y, f (x + y) = f x + f y) ∧
      ∀ x y, f (x * y) = f x * f y) ↔ f = id := by
  have rule (a b : ℚ) : ((tau (el a b) : Small) : ℝ) = a - b * √2 := by
    rw [tau_el]; simp [el, sub_eq_add_neg]
  have h2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
  refine ⟨rfl, ⟨tau, rule, fun t ht => ?_⟩, ⟨fun a b => ⟨rfl, rule a b⟩, tau.bijective, map_add tau,
    map_mul tau, root_coe, tau_root, by rw [map_neg, tau_root, neg_neg]⟩,
    ⟨usual, root_pos, second_order, second_root⟩, ⟨⟨√√2, (Real.sq_sqrt h2.le).symm⟩, ?_⟩, fun f => ?_⟩
  · funext x
    obtain ⟨a, b, rfl⟩ := el_surj x
    exact Subtype.ext ((ht a b).trans (rule a b).symm)
  · rintro ⟨z, hz⟩
    linarith [sq_nonneg z]
  · constructor
    · rintro ⟨bij, add, mul⟩
      have zero : f 0 = 0 := by simpa using add 0 0
      have h1 : f 1 ≠ 0 := fun h => one_ne_zero (bij.1 (h.trans zero.symm))
      have one : f 1 = 1 := by
        have h := mul 1 1
        rw [mul_one] at h
        exact (mul_eq_left₀ h1).1 h.symm
      exact funext (Claim5.certificate f one add mul)
    · rintro rfl
      exact ⟨Function.bijective_id, fun _ _ => rfl, fun _ _ => rfl⟩

end Arche.Developments.ThreeBooks.Claim4
