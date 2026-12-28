import Arche.Lessons.Products.DihedralRecognition
import Mathlib.GroupTheory.Complement

/-!
What several files of this folder use: the two factors of an external semidirect product carried
across an isomorphism, and the homomorphism from `C_n ⋊ C_2`, with the inversion action, to a group
with elements `x`, `y` such that `x ^ n = 1`, `y * y = 1` and `y x y⁻¹ = x⁻¹`.
The groups `C n`, `P n` and the map `reflection` come from
`Arche.Lessons.Products.DihedralRecognition`; `C n` is `ℤ/n` written multiplicatively and
`P n` is `C_n ⋊₋₁ C_2`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect2.Shared

open Arche.Lessons.Products.DihedralRecognition Multiplicative

section Transport

variable {N H G : Type*} [Group N] [Group H] [Group G] {φ : H →* MulAut N}

/-- An isomorphism from `N ⋊ H` onto `G` makes `G` the internal semidirect product of the images of
the two factors. -/
theorem transport (θ : N ⋊[φ] H ≃* G) :
    (θ.toMonoidHom.comp SemidirectProduct.inl).range.Normal ∧
    (θ.toMonoidHom.comp SemidirectProduct.inl).range.IsComplement'
      (θ.toMonoidHom.comp SemidirectProduct.inr).range := by
  have ker : (θ.toMonoidHom.comp SemidirectProduct.inl).range =
      (SemidirectProduct.rightHom.comp θ.symm.toMonoidHom).ker := by
    ext g
    obtain ⟨u, rfl⟩ := θ.surjective g
    rw [MonoidHom.mem_ker]
    change _ ↔ (θ.symm (θ u)).right = 1
    rw [θ.symm_apply_apply]
    constructor
    · rintro ⟨n, e⟩
      rw [← θ.injective e]; rfl
    · intro h
      exact ⟨u.left, congrArg θ (SemidirectProduct.ext rfl h.symm)⟩
  refine ⟨ker ▸ MonoidHom.normal_ker _,
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.2 (eq_bot_iff.2 ?_))
      (Set.eq_univ_of_forall fun g => ?_)⟩
  · rintro _ ⟨⟨n, rfl⟩, ⟨h, e⟩⟩
    have : (1 : N) = n := congrArg SemidirectProduct.left (θ.injective e)
    rw [← this, map_one]; exact Subgroup.one_mem _
  · obtain ⟨u, rfl⟩ := θ.surjective g
    refine ⟨_, ⟨u.left, rfl⟩, _, ⟨u.right, rfl⟩, ?_⟩
    change θ (SemidirectProduct.inl u.left) * θ (SemidirectProduct.inr u.right) = θ u
    rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right]

end Transport

section Dihedral

variable {G : Type*} [Group G] (n : ℕ)

/-- The homomorphism `C_n → G` with `i ↦ x ^ i`, for `x ^ n = 1`. -/
def powers (x : G) (hx : x ^ n = 1) : C n →* G :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
    change (Additive.ofMul (x ^ (n : ℤ)) : Additive G) = 0
    rw [zpow_natCast, hx]; rfl⟩)

theorem powers_int (x : G) (hx : x ^ n = 1) (k : ℤ) : powers n x hx (ofAdd (k : ZMod n)) = x ^ k := by
  change Additive.toMul (ZMod.lift n _ (k : ZMod n)) = _
  rw [ZMod.lift_coe]; rfl

theorem action_flip (i : C n) : action n flipBit i = i⁻¹ := by
  change (if flipBit = 1 then (1 : MulAut (C n)) else inversion n) i = _
  rw [ite_eq_right (show flipBit ≠ 1 by decide)]; rfl

theorem reflection_flip (y : G) (hy : y * y = 1) : reflection y hy flipBit = y := by
  change (if flipBit = 1 then 1 else y) = y
  rw [ite_eq_right (show flipBit ≠ 1 by decide)]

/-- The universal property: `(i, j) ↦ x ^ i y ^ j` is a homomorphism. The condition is
`y x ^ i y⁻¹ = x ^ (-i)`. -/
def pairHom (x y : G) (hx : x ^ n = 1) (hy : y * y = 1) (hxy : y * x * y⁻¹ = x⁻¹) : P n →* G :=
  SemidirectProduct.lift (powers n x hx) (reflection y hy) fun j => by
    refine MonoidHom.ext fun i : C n => ?_
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective i.toAdd
    obtain rfl : ofAdd (k : ZMod n) = i := toAdd.injective hk
    change powers n x hx (action n j (ofAdd (k : ZMod n))) =
      reflection y hy j * powers n x hx (ofAdd (k : ZMod n)) * (reflection y hy j)⁻¹
    rcases bits j with rfl | rfl
    · rw [map_one, map_one, one_mul, inv_one, mul_one]; rfl
    · rw [action_flip, reflection_flip, map_inv, powers_int, ← conj_zpow, hxy, inv_zpow]

variable {n}

theorem pairHom_apply (x y : G) (hx : x ^ n = 1) (hy : y * y = 1) (hxy : y * x * y⁻¹ = x⁻¹)
    (u : P n) : pairHom n x y hx hy hxy u = powers n x hx u.left * reflection y hy u.right := rfl

theorem powers_val [NeZero n] (x : G) (hx : x ^ n = 1) (i : ZMod n) :
    powers n x hx (ofAdd i) = x ^ i.val := by
  have := powers_int n x hx i.val
  rwa [Int.cast_natCast, ZMod.natCast_zmod_val, zpow_natCast] at this

theorem reflection_val (y : G) (hy : y * y = 1) (j : ZMod 2) :
    reflection y hy (ofAdd j) = y ^ j.val := by
  rcases bits (ofAdd j) with h | h
  · obtain rfl : j = 0 := h
    rw [ZMod.val_zero, pow_zero]; exact map_one _
  · obtain rfl : j = 1 := h
    rw [show (1 : ZMod 2).val = 1 by decide, pow_one]; exact reflection_flip y hy

/-- The multiplication of `C_n ⋊₋₁ C_2`. -/
theorem P_mul (i k : ZMod n) (j l : ZMod 2) :
    (⟨ofAdd i, ofAdd j⟩ : P n) * ⟨ofAdd k, ofAdd l⟩ =
      ⟨ofAdd (i + (-1) ^ j.val * k), ofAdd (j + l)⟩ := by
  refine SemidirectProduct.ext ?_ rfl
  change ofAdd i * action n (ofAdd j) (ofAdd k) = _
  rcases bits (ofAdd j) with h | h
  · obtain rfl : j = 0 := h
    rw [ZMod.val_zero, pow_zero, one_mul]
    change ofAdd i * action n 1 (ofAdd k) = _
    rw [map_one]; rfl
  · obtain rfl : j = 1 := h
    rw [show (1 : ZMod 2).val = 1 by decide, pow_one, neg_one_mul, action_flip]; rfl

theorem range_powers (x : G) (hx : x ^ n = 1) : (powers n x hx).range = Subgroup.zpowers x := by
  ext g
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective i.toAdd
    obtain rfl : ofAdd (k : ZMod n) = i := toAdd.injective hk
    exact ⟨k, (powers_int n x hx k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, powers_int n x hx k⟩

theorem range_reflection (y : G) (hy : y * y = 1) :
    (reflection y hy).range = Subgroup.zpowers y := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.2 ⟨_, reflection_flip y hy⟩)
  rintro _ ⟨j, rfl⟩
  rcases bits j with rfl | rfl
  · rw [map_one]; exact Subgroup.one_mem _
  · rw [reflection_flip]; exact Subgroup.mem_zpowers _

theorem pairHom_inl (x y : G) (hx : x ^ n = 1) (hy : y * y = 1) (hxy : y * x * y⁻¹ = x⁻¹) :
    ((pairHom n x y hx hy hxy).comp SemidirectProduct.inl).range = Subgroup.zpowers x := by
  rw [pairHom, SemidirectProduct.lift_comp_inl, range_powers]

theorem pairHom_inr (x y : G) (hx : x ^ n = 1) (hy : y * y = 1) (hxy : y * x * y⁻¹ = x⁻¹) :
    ((pairHom n x y hx hy hxy).comp SemidirectProduct.inr).range = Subgroup.zpowers y := by
  rw [pairHom, SemidirectProduct.lift_comp_inr, range_reflection]

theorem card_C (n : ℕ) : Nat.card (C n) = n := Nat.card_zmod n

theorem card_P (n : ℕ) : Nat.card (P n) = 2 * n := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, card_C, card_C, mul_comm]

end Dihedral

end Arche.Lessons.GroupProofs.ProductsSemidirect2.Shared
