import Arche.Lessons.GroupProofs.FreePresentations1.Dicyclic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement

/-!
# The dicyclic presentation: a model as a quotient of `C₂ₙ ⋊ C₄`
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations1.DicyclicQuotient

open FreePresentations2.Shared Shared Dicyclic SemidirectProduct

/-- The cyclic group of order `m`, written multiplicatively. -/
abbrev Cyc (m : ℕ) : Type := Multiplicative (ZMod m)

/-- The generator of the cyclic group of order `m`. -/
def g₁ (m : ℕ) : Cyc m := Multiplicative.ofAdd 1

lemma g₁_pow (m k : ℕ) : g₁ m ^ k = Multiplicative.ofAdd (k : ZMod m) := by
  rw [g₁, ← ofAdd_nsmul, nsmul_one]

lemma g₁_pow_self (m : ℕ) : g₁ m ^ m = 1 := by simp [g₁_pow]

lemma exists_pow {m : ℕ} [NeZero m] (g : Cyc m) : ∃ k : ℕ, g = g₁ m ^ k :=
  ⟨g.toAdd.val, by rw [g₁_pow, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩

/-- The action of `C₄` on `C₂ₙ` in which the generator acts by inversion. -/
def act (n : ℕ) : Cyc 4 →* MulAut (Cyc (2 * n)) :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift 4 ⟨zmultiplesHom _ (Additive.ofMul (MulEquiv.inv _)), by
    have : (MulEquiv.inv (Cyc (2 * n)) : MulAut (Cyc (2 * n))) ^ 4 = 1 := by
      ext g; simp [pow_succ]
    simpa [← ofMul_zpow] using congrArg Additive.ofMul this⟩)

lemma act_gen (n : ℕ) (g : Cyc (2 * n)) : act n (g₁ 4) g = g⁻¹ := by
  have : act n (g₁ 4) = MulEquiv.inv _ := by
    have h := ZMod.lift_coe 4 (⟨zmultiplesHom _ (Additive.ofMul (MulEquiv.inv (Cyc (2 * n)))), by
      have : (MulEquiv.inv (Cyc (2 * n)) : MulAut (Cyc (2 * n))) ^ 4 = 1 := by
        ext g; simp [pow_succ]
      simpa [← ofMul_zpow] using congrArg Additive.ofMul this⟩ :
        {f : ℤ →+ Additive (MulAut (Cyc (2 * n))) // f 4 = 0}) 1
    simp only [Int.cast_one, zmultiplesHom_apply, one_zsmul] at h
    exact congrArg Additive.toMul h
  rw [this]; rfl

/-- `K = C₂ₙ ⋊ C₄`. -/
abbrev K (n : ℕ) : Type := Cyc (2 * n) ⋊[act n] Cyc 4

/-- The generator `x` of `C₂ₙ` in `K`. -/
def x (n : ℕ) : K n := inl (g₁ (2 * n))

/-- The generator `y` of `C₄` in `K`. -/
def y (n : ℕ) : K n := inr (g₁ 4)

variable (n : ℕ)

lemma x_pow : x n ^ (2 * n) = 1 := by rw [x, ← map_pow, g₁_pow_self, map_one]

lemma y_pow : y n ^ 4 = 1 := by rw [y, ← map_pow, g₁_pow_self, map_one]

/-- `y x y⁻¹ = x⁻¹`. -/
lemma conj_x : y n * x n * (y n)⁻¹ = (x n)⁻¹ := by
  rw [x, y, ← map_inv inr, ← inl_aut, act_gen, map_inv]

/-- `K` has `8n` elements. -/
lemma card_K : Nat.card (K n) = 8 * n := by
  rw [SemidirectProduct.card]
  simp [Cyc, Nat.card_congr Multiplicative.toAdd]
  ring

/-- Every element of `K` is `xⁱ yʲ`. -/
lemma exists_form (hn : 1 ≤ n) (k : K n) : ∃ i j : ℕ, k = x n ^ i * y n ^ j := by
  have : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨i, hi⟩ := exists_pow k.left
  obtain ⟨j, hj⟩ := exists_pow k.right
  exact ⟨i, j, by rw [← inl_left_mul_inr_right k, hi, hj, map_pow, map_pow]; rfl⟩

/-- `z = xⁿ y²`. -/
def z : K n := x n ^ n * y n ^ 2

/-- `y` commutes with `xⁿ`, because `x⁻ⁿ = xⁿ`. -/
lemma y_comm : Commute (y n) (x n ^ n) := by
  have h : y n * x n ^ n * (y n)⁻¹ = x n ^ n := by
    rw [← conj_pow, conj_x, inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, ← two_mul, x_pow]
  exact mul_inv_eq_iff_eq_mul.1 h

/-- `x` commutes with `y²`, because conjugating by `y` twice inverts twice. -/
lemma x_comm : Commute (x n) (y n ^ 2) := by
  have h : y n ^ 2 * x n * (y n ^ 2)⁻¹ = x n := by
    calc y n ^ 2 * x n * (y n ^ 2)⁻¹ = y n * (y n * x n * (y n)⁻¹) * (y n)⁻¹ := by
          simp only [pow_two, mul_inv_rev, mul_assoc]
      _ = (y n * x n * (y n)⁻¹)⁻¹ := by rw [conj_x, ← conj_inv, conj_x]
      _ = x n := by rw [conj_x, inv_inv]
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

/-- `z` is central. -/
lemma z_central (hn : 1 ≤ n) (k : K n) : Commute k (z n) := by
  obtain ⟨i, j, rfl⟩ := exists_form n hn k
  have hx : Commute (x n) (z n) := ((Commute.refl _).pow_right n).mul_right (x_comm n)
  have hy : Commute (y n) (z n) := (y_comm n).mul_right ((Commute.refl _).pow_right 2)
  exact (hx.pow_left i).mul_left (hy.pow_left j)

/-- `z` has order `2`. -/
lemma order_z : orderOf (z n) = 2 := by
  refine orderOf_eq_prime ?_ fun h => ?_
  · have : Commute (x n ^ n) (y n ^ 2) := (x_comm n).pow_left n
    rw [z, this.mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2, x_pow, y_pow, one_mul]
  · have h := congrArg SemidirectProduct.right h
    rw [z, x, y, ← map_pow, ← map_pow, mul_right, right_inl, right_inr, one_mul, one_right,
      g₁_pow] at h
    exact absurd (Multiplicative.ofAdd.injective h) (by decide)

/-- The central subgroup `Z = {e, z}`. -/
def Z : Subgroup (K n) := Subgroup.zpowers (z n)

lemma Z_normal (hn : 1 ≤ n) : (Z n).Normal := by
  refine ⟨fun k hk g => ?_⟩
  obtain ⟨m, rfl⟩ := hk
  have : g * z n ^ m * g⁻¹ = z n ^ m := by
    rw [((z_central n hn g).zpow_right m).eq, mul_inv_cancel_right]
  dsimp only
  rw [this]
  exact ⟨m, rfl⟩

/-- `K/Z` has `4n` elements. -/
lemma card_quotient : Nat.card (K n ⧸ Z n) = 4 * n := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z n)
  have h₂ : Nat.card (Z n) = 2 := (Nat.card_zpowers (z n)).trans (order_z n)
  rw [card_K, h₂] at h
  omega

/-- grp.free.dicyclic-presentation.proof-quotient-of-a-semidirect-product.
For `n ≥ 1` the group `G = ⟨a, b | a²ⁿ, aⁿ b⁻², b a b⁻¹ a⟩` has order `4n`, every element is `aⁱ bʲ` for
exactly one pair `(i, j)` with `0 ≤ i < 2n` and `j ∈ {0, 1}`, and `a`, `b` have orders `2n` and `4`.
Moreover, with `K = C₂ₙ ⋊ C₄`, in which `y` inverts `x`, and `Z` the central subgroup generated by
`z = xⁿ y²`, there is an isomorphism from `G` onto `K/Z` with `a ↦ xZ`, `b ↦ yZ`. -/
theorem order_and_forms {n : ℕ} (hn : 1 ≤ n) :
    OrderAndForms n ∧ (∀ k : K n, k * z n = z n * k) ∧ orderOf (z n) = 2 ∧
      ∃ (_ : (Z n).Normal) (e : Pres (dic n) ≃* K n ⧸ Z n),
        e (gen _ 0) = (x n : K n ⧸ Z n) ∧ e (gen _ 1) = (y n : K n ⧸ Z n) := by
  have normal := Z_normal n hn
  let π : K n →* K n ⧸ Z n := QuotientGroup.mk' (Z n)
  let φ : Fin 2 → K n ⧸ Z n := fun i => π (![x n, y n] i)
  have zZ : π (z n) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  have h₁ : φ 0 ^ (2 * n) = 1 := by
    change π (x n) ^ (2 * n) = 1
    rw [← map_pow, x_pow, map_one]
  have h₂ : φ 1 ^ 2 = φ 0 ^ n := by
    -- `xⁿ y⁻² Z = xⁿ y² Z = Z`
    change π (y n) ^ 2 = π (x n) ^ n
    have h : π (x n) ^ n * π (y n) ^ 2 = 1 := by rw [← map_pow, ← map_pow, ← map_mul]; exact zZ
    have h' : π (y n) ^ 2 * π (y n) ^ 2 = 1 := by
      rw [← pow_add, ← map_pow, y_pow, map_one]
    rw [eq_inv_of_mul_eq_one_left h, inv_eq_of_mul_eq_one_left h']
  have h₃ : φ 1 * φ 0 * (φ 1)⁻¹ = (φ 0)⁻¹ := by
    change π (y n) * π (x n) * (π (y n))⁻¹ = (π (x n))⁻¹
    rw [← map_mul, ← map_inv, ← map_mul, conj_x, map_inv]
  let f : Pres (dic n) →* K n ⧸ Z n := dyck φ ((relators_dic φ).2 ⟨h₁, h₂, h₃⟩)
  have fa : f (gen _ 0) = π (x n) := dyck_gen _ _ 0
  have fb : f (gen _ 1) = π (y n) := dyck_gen _ _ 1
  have onto : Function.Surjective f := by
    intro k
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective _ k
    obtain ⟨i, j, rfl⟩ := exists_form n hn k
    exact ⟨gen _ 0 ^ i * gen _ 1 ^ j, by rw [map_mul, map_pow, map_pow, fa, fb]; simp [π]⟩
  -- `|G| ≤ 4n = |K/Z|`
  have : Finite (Pres (dic n)) := Finite.of_surjective _ (form_surjective hn)
  have bound : Nat.card (Pres (dic n)) ≤ 4 * n := by
    have := Nat.card_le_card_of_surjective _ (form_surjective hn)
    simp at this
    omega
  have bij : Function.Bijective f := onto.bijective_of_nat_card_le (by rwa [card_quotient])
  -- so the `4n` forms are different
  have card : Nat.card (Pres (dic n)) = 4 * n := by
    rw [Nat.card_congr (Equiv.ofBijective f bij), card_quotient]
  have forms := (form_surjective hn).bijective_of_nat_card_le (by rw [card]; simp; omega)
  exact ⟨of_injective hn forms.1, fun k => (z_central n hn k).eq, order_z n, normal,
    MulEquiv.ofBijective f bij, fa, fb⟩

end Arche.Lessons.GroupProofs.FreePresentations1.DicyclicQuotient
