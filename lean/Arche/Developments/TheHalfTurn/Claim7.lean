import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheHalfTurn.Claim7

/-!
All products on the rational numbers and on the integers that fit the usual addition.
-/

/-- Both distributive laws hold for the operation `m`. -/
def Distributes {A : Type*} [Add A] (m : A → A → A) : Prop :=
  (∀ x y z, m x (y + z) = m x y + m x z) ∧ ∀ x y z, m (x + y) z = m x z + m y z

/-- `e` is a one for the operation `m`, on both sides. -/
def IsOne {A : Type*} (m : A → A → A) (e : A) : Prop := ∀ y, m e y = y ∧ m y e = y

/-- A whole number can be taken out of both factors. -/
theorem move {A : Type*} [AddCommGroup A] {m : A → A → A} (h : Distributes m) (k l : ℤ) (x y : A) :
    m (k • x) (l • y) = (k * l) • m x y := by
  let L (y : A) : A →+ A := AddMonoidHom.mk' (fun x => m x y) fun a b => h.2 a b y
  let R (x : A) : A →+ A := AddMonoidHom.mk' (fun y => m x y) fun a b => h.1 x a b
  calc m (k • x) (l • y) = k • m x (l • y) := map_zsmul (L (l • y)) k x
    _ = k • l • m x y := congrArg (k • ·) (map_zsmul (R x) l y)
    _ = (k * l) • m x y := (mul_zsmul _ _ _).symm

/-- On the fractions the product is determined by `1 * 1`. -/
theorem fractions {m : ℚ → ℚ → ℚ} (h : Distributes m) (x y : ℚ) : m x y = m 1 1 * x * y := by
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have h1 := move h x.den y.den x y
  have h2 := move h x.num y.num 1 1
  have ex : ((x.den : ℤ) • x) = x.num • (1 : ℚ) := by simp [zsmul_eq_mul, Rat.den_mul_eq_num]
  have ey : ((y.den : ℤ) • y) = y.num • (1 : ℚ) := by simp [zsmul_eq_mul, Rat.den_mul_eq_num]
  rw [ex, ey, h2, zsmul_eq_mul, zsmul_eq_mul] at h1
  push_cast at h1
  have hx' := Rat.den_mul_eq_num x
  have hy' := Rat.den_mul_eq_num y
  rw [← hx', ← hy'] at h1
  apply mul_left_cancel₀ (mul_ne_zero hx hy)
  linear_combination -h1

/-- On the integers the product is determined by `1 * 1`. -/
theorem integers {m : ℤ → ℤ → ℤ} (h : Distributes m) (x y : ℤ) : m x y = m 1 1 * x * y := by
  have := move h x y 1 1
  simp only [smul_eq_mul, mul_one] at this
  rw [this]; ring

/-- On the rational numbers with their usual addition the operations with both distributive laws are
exactly `x * y = c x y` with `c` rational; all of them are associative. Such an operation has a one if
and only if `c ≠ 0`, also if the one is asked for on the left side only; the one is then `1 / c`. And
then `x ↦ c x` is a bijection that respects sums, takes the new product to the usual one, and takes the
one to `1`. On the integers the operations with both distributive laws are `x * y = c x y` with `c` an
integer, and those with a one are exactly `x y` and `- x y`. For the second the one is `-1`, and
`x ↦ -x` is an isomorphism to the usual ring. -/
theorem certificate :
    (∀ m : ℚ → ℚ → ℚ, Distributes m ↔ ∃ c : ℚ, ∀ x y, m x y = c * x * y) ∧
    (∀ (c : ℚ) (m : ℚ → ℚ → ℚ), (∀ x y, m x y = c * x * y) →
      (∀ x y z, m (m x y) z = m x (m y z)) ∧
      ((∃ e, IsOne m e) ↔ c ≠ 0) ∧ ((∃ e, ∀ y, m e y = y) ↔ c ≠ 0) ∧
      (c ≠ 0 → IsOne m (1 / c) ∧ Function.Bijective (fun x => c * x) ∧
        (∀ x y, c * (x + y) = c * x + c * y) ∧ (∀ x y, c * m x y = (c * x) * (c * y)) ∧
        c * (1 / c) = 1)) ∧
    (∀ m : ℤ → ℤ → ℤ, Distributes m ↔ ∃ c : ℤ, ∀ x y, m x y = c * x * y) ∧
    (∀ m : ℤ → ℤ → ℤ, (Distributes m ∧ ∃ e, IsOne m e) ↔
      (∀ x y, m x y = x * y) ∨ ∀ x y, m x y = -(x * y)) ∧
    ∀ m : ℤ → ℤ → ℤ, (∀ x y, m x y = -(x * y)) →
      (∀ x y z, m (m x y) z = m x (m y z)) ∧ IsOne m (-1) ∧
      Function.Bijective (fun x : ℤ => -x) ∧ (∀ x y : ℤ, -(x + y) = -x + -y) ∧
      ∀ x y, -(m x y) = (-x) * (-y) := by
  refine ⟨fun m => ⟨fun h => ⟨m 1 1, fractions h⟩, ?_⟩, ?_,
    fun m => ⟨fun h => ⟨m 1 1, integers h⟩, ?_⟩, fun m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, h⟩
    exact ⟨fun x y z => by simp only [h]; ring, fun x y z => by simp only [h]; ring⟩
  · intro c m h
    have one : c ≠ 0 → IsOne m (1 / c) := fun hc y =>
      ⟨by rw [h]; field_simp, by rw [h]; field_simp⟩
    have ne : (∃ e, ∀ y, m e y = y) → c ≠ 0 := by
      rintro ⟨e, he⟩ rfl
      have := he 1
      rw [h] at this
      norm_num at this
    exact ⟨fun x y z => by simp only [h]; ring,
      ⟨fun ⟨e, he⟩ => ne ⟨e, fun y => (he y).1⟩, fun hc => ⟨_, one hc⟩⟩,
      ⟨ne, fun hc => ⟨_, fun y => (one hc y).1⟩⟩,
      fun hc => ⟨one hc, mulLeft_bijective₀ c hc, fun x y => mul_add c x y,
        fun x y => by rw [h]; ring, mul_one_div_cancel hc⟩⟩
  · rintro ⟨c, h⟩
    exact ⟨fun x y z => by simp only [h]; ring, fun x y z => by simp only [h]; ring⟩
  · rintro ⟨h, e, he⟩
    have h1 := (he 1).1
    rw [integers h, mul_one] at h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with hc | hc
    · exact Or.inl fun x y => by rw [integers h, hc, one_mul]
    · exact Or.inr fun x y => by rw [integers h, hc]; ring
  · rintro (h | h)
    · exact ⟨⟨fun x y z => by simp only [h]; ring, fun x y z => by simp only [h]; ring⟩, 1,
        fun y => by simp [h]⟩
    · exact ⟨⟨fun x y z => by simp only [h]; ring, fun x y z => by simp only [h]; ring⟩, -1,
        fun y => by simp [h]⟩
  · intro m h
    exact ⟨fun x y z => by simp only [h]; ring, fun y => by simp [h], neg_bijective,
      fun x y => by ring, fun x y => by rw [h]; ring⟩

end Arche.Developments.TheHalfTurn.Claim7
