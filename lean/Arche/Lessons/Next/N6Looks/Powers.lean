import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# The elements and their powers do not determine a group

`cat.looks.false-powers.witness`. `Heis` is the set of triples over `ℤ/3` with the product
`(a,b,c)(a',b',c') = (a+a', b+b', c+c'+ab')`. The second group is the additive group of all triples,
written multiplicatively, so "`n` times `f x`" is there `f x ^ n`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Looks.Powers

/-- The triples `(a, b, c)` over `ℤ/3`. -/
@[ext] structure Heis where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3

instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

theorem mul_def (x y : Heis) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl
theorem one_def : (1 : Heis) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (x : Heis) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

instance : Group Heis := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp only [mul_def] <;> ring)
  (fun x => by ext <;> simp [mul_def, one_def])
  (fun x => by ext <;> simp [mul_def, one_def, inv_def])

/-- The same triples with addition entry by entry. -/
abbrev Triples : Type := Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)

/-- `f(a, b, c) = (a, b, c + ab)`; `c` can be found from `a`, `b` and `c + ab`. -/
def f : Heis ≃ Triples where
  toFun x := .ofAdd (x.a, x.b, x.c + x.a * x.b)
  invFun y := ⟨y.toAdd.1, y.toAdd.2.1, y.toAdd.2.2 - y.toAdd.1 * y.toAdd.2.1⟩
  left_inv x := by ext <;> simp
  right_inv y := by
    refine Multiplicative.toAdd.injective ?_
    simp

/-! ### Step 1 -/

/-- The formula for powers: `(a,b,c)^n = (na, nb, nc + (n choose 2) ab)`. -/
theorem pow_formula (x : Heis) (n : ℕ) :
    x ^ n = ⟨n * x.a, n * x.b, n * x.c + (n.choose 2 : ℕ) * (x.a * x.b)⟩ := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ, ih, mul_def]
    have h : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    ext <;> simp only [h] <;> push_cast <;> ring

/-- `(n choose 2) + n² - n = 3 (n choose 2)`, which is `0` in `ℤ/3`. -/
theorem difference (n : ℕ) : ((n.choose 2 : ℕ) : ZMod 3) + (n : ZMod 3) ^ 2 - n = 0 := by
  have two : 2 * n.choose 2 + n = n ^ 2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
      linarith
  have two' : 2 * ((n.choose 2 : ℕ) : ZMod 3) + n = (n : ZMod 3) ^ 2 := by
    have h := congrArg (Nat.cast : ℕ → ZMod 3) two
    push_cast at h
    exact h
  have three : (3 : ZMod 3) = 0 := rfl
  calc ((n.choose 2 : ℕ) : ZMod 3) + (n : ZMod 3) ^ 2 - n
      = 3 * ((n.choose 2 : ℕ) : ZMod 3) := by rw [← two']; ring
    _ = 0 := by rw [three, zero_mul]

/-- Step 1 for `n ≥ 0`: the difference of the third entries is `((n choose 2) + n² - n) ab`. -/
theorem f_pow (x : Heis) (n : ℕ) : f (x ^ n) = f x ^ n := by
  rw [pow_formula]
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_pow]
  change ((n : ZMod 3) * x.a, (n : ZMod 3) * x.b,
      (n : ZMod 3) * x.c + (n.choose 2 : ℕ) * (x.a * x.b) + (n * x.a) * (n * x.b)) =
    n • (x.a, x.b, x.c + x.a * x.b)
  simp only [Prod.smul_mk, nsmul_eq_mul, Prod.mk.injEq, true_and]
  linear_combination (x.a * x.b) * difference n

/-- The case `n = 3`: three times an element of the second group is `0`, so `x³ = 1`. -/
theorem triples_cube (y : Triples) : y ^ 3 = 1 := by
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_pow]
  have three : ∀ t : ZMod 3, 3 • t = 0 := by decide
  ext <;> exact three _

theorem heis_cube (x : Heis) : x ^ 3 = 1 := f.injective (by
  rw [f_pow, triples_cube]
  exact Multiplicative.toAdd.injective (by simp [f, one_def]; rfl))

/-- Step 1: both sides depend only on the remainder of `n` modulo `3`. -/
theorem f_zpow (x : Heis) (n : ℤ) : f (x ^ n) = f x ^ n := by
  have rem : ∀ {K : Type} [Group K] (y : K), y ^ 3 = 1 → y ^ n = y ^ (n % 3).toNat := by
    intro K _ y hy
    have h0 : 0 ≤ n % 3 := Int.emod_nonneg _ (by norm_num)
    have hy' : y ^ (3 : ℤ) = 1 := by exact_mod_cast hy
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
    conv_lhs => rw [← Int.emod_add_mul_ediv n 3, zpow_add, zpow_mul, hy', one_zpow, mul_one]
  rw [rem x (heis_cube x), rem (f x) (triples_cube _), f_pow]

/-! ### Step 2 -/

theorem products : (⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ : Heis) = ⟨1, 1, 1⟩ ∧
    (⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ : Heis) = ⟨1, 1, 0⟩ := by
  constructor <;> ext <;> simp [mul_def]

theorem not_isomorphic : ¬ Nonempty (Heis ≃* Triples) := by
  rintro ⟨e⟩
  have comm : (⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ : Heis) = ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ :=
    e.injective (by rw [map_mul, map_mul, mul_comm])
  rw [products.1, products.2] at comm
  exact one_ne_zero (congrArg Heis.c comm)

/-! ### Remark -/

/-- `f(xy) - f(x) - f(y) = (0, 0, a'b - ab')`. -/
theorem defect (x y : Heis) : (f (x * y)).toAdd - (f x).toAdd - (f y).toAdd =
    (0, 0, y.a * x.b - x.a * y.b) := by
  have three : (3 : ZMod 3) = 0 := rfl
  change ((x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b + (x.a + y.a) * (x.b + y.b)) :
      ZMod 3 × ZMod 3 × ZMod 3) - (x.a, x.b, x.c + x.a * x.b) - (y.a, y.b, y.c + y.a * y.b) = _
  simp only [Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_⟩
  linear_combination (x.a * y.b) * three

theorem defect_zero_iff (x y : Heis) : y.a * x.b - x.a * y.b = 0 ↔ x * y = y * x := by
  rw [mul_def, mul_def, Heis.mk.injEq]
  constructor
  · intro h
    exact ⟨add_comm _ _, add_comm _ _, by linear_combination -h⟩
  · rintro ⟨-, -, h⟩
    linear_combination -h

/-- `cat.looks.false-powers.witness`. Two groups with 27 elements and a bijection `f` between them that
keeps all powers with integer exponents; one group is commutative, the other is not, and they are not
isomorphic. So the claim is false. Last, the remark: `f(xy) - f(x) - f(y) = (0, 0, a'b - ab')`, and this
is `0` exactly if `xy = yx`. -/
theorem powers_do_not_determine :
    (Nat.card Heis = 27 ∧ Nat.card Triples = 27) ∧
    (∀ (x : Heis) (n : ℤ), f (x ^ n) = f x ^ n) ∧
    (∃ x y : Heis, x * y ≠ y * x) ∧ (∀ x y : Triples, x * y = y * x) ∧
    ¬ Nonempty (Heis ≃* Triples) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] (f : G ≃ H),
      (∀ (x : G) (n : ℤ), f (x ^ n) = f x ^ n) → Nonempty (G ≃* H)) ∧
    ∀ x y : Heis, (f (x * y)).toAdd - (f x).toAdd - (f y).toAdd = (0, 0, y.a * x.b - x.a * y.b) ∧
      (y.a * x.b - x.a * y.b = 0 ↔ x * y = y * x) := by
  have card : Nat.card Triples = 27 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  refine ⟨⟨(Nat.card_congr f).trans card, card⟩, f_zpow, ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, fun h => ?_⟩, mul_comm,
    not_isomorphic, fun claim => not_isomorphic (claim Heis Triples f f_zpow),
    fun x y => ⟨defect x y, defect_zero_iff x y⟩⟩
  rw [products.1, products.2] at h
  exact one_ne_zero (congrArg Heis.c h)

end Arche.Lessons.Next.N6Looks.Powers
