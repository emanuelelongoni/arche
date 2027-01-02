import Arche.Lessons.GroupProofs.ProductsSemidirect1.Shared

/-! The conjugacy classes of the affine group of a line, by solving for the fixed point. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect1.AffineClassesFixedPoint

open Shared

variable {F : Type*} [Field F]

/-- Part 2: conjugate by translations and by multiplications, with the conjugation formula. -/
theorem classes : Classes F where
  identity := by
    ext g; exact isConj_one_right
  translations b hb := by
    ext g
    refine Iff.trans ?_ translation_iff.symm
    constructor
    · intro hg
      obtain ⟨u, rfl⟩ := isConj_iff.1 hg
      obtain ⟨c, d, rfl⟩ := exists_aff u
      refine ⟨c * b, mul_ne_zero c.ne_zero hb, ?_⟩
      rw [aff_conj, Units.val_one, sub_self, mul_zero, add_zero]
    · rintro ⟨b', hb', rfl⟩
      refine isConj_iff.2 ⟨aff (Units.mk0 (b' / b) (div_ne_zero hb' hb)) 0, ?_⟩
      rw [aff_conj, Units.val_mk0, div_mul_cancel₀ _ hb, zero_mul, add_zero]
  fibre a ha b := by
    ext g
    constructor
    · intro hg
      exact (multiplier_of_isConj hg).symm.trans (multiplier_aff a b)
    · intro hg
      obtain ⟨c, b', rfl⟩ := exists_aff g
      obtain rfl : c = a := (multiplier_aff c b').symm.trans hg
      refine isConj_iff.2 ⟨aff 1 ((b' - b) / (1 - c)), ?_⟩
      rw [aff_conj, div_mul_cancel₀ _ (one_sub_ne_zero ha), Units.val_one, one_mul, add_sub_cancel]

theorem aff_zero_pow (a : Fˣ) (k : ℕ) : aff a (0 : F) ^ k = aff (a ^ k) 0 := by
  induction k with
  | zero => rw [pow_zero, pow_zero, aff_one]
  | succ k ih => rw [pow_succ, ih, aff_mul, mul_zero, add_zero, pow_succ]

theorem translation_pow (b : F) (k : ℕ) : aff 1 b ^ k = aff 1 (k * b) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, aff_one]
  | succ k ih =>
    rw [pow_succ, ih, aff_mul, aff_inj]
    exact ⟨mul_one _, by push_cast; ring⟩

/-- `t_b ^ k` is the identity exactly when `k · 1 = 0` in `F`. -/
theorem translation_pow_eq_one {b : F} (hb : b ≠ 0) (k : ℕ) :
    aff 1 b ^ k = 1 ↔ (k : F) = 0 := by
  rw [translation_pow, ← aff_one, aff_inj, and_iff_right rfl, mul_eq_zero, or_iff_left hb]

/-- Part 4 for a multiplier `a ≠ 1`: pass to the conjugate `f_{a,0}`. -/
theorem order_fibre {a : Fˣ} (ha : a ≠ 1) (b : F) : orderOf (aff a b) = orderOf a := by
  have hc : aff a (0 : F) ∈ conjugatesOf (aff a b) := by
    rw [classes.fibre a ha b]; exact multiplier_aff a 0
  obtain ⟨u, hu⟩ := isConj_iff.1 hc
  have hu' : orderOf (aff a b) = orderOf (aff a (0 : F)) := by
    rw [← hu]; exact (orderOf_injective (MulAut.conj u).toMonoidHom (MulAut.conj u).injective _).symm
  rw [hu', orderOf_eq_orderOf_iff]
  intro k
  rw [aff_zero_pow, ← aff_one, aff_inj, and_iff_left rfl]

/-- The four parts of `grp.products.affine-group-classes`. -/
structure Statement (F : Type*) [Field F] : Prop where
  translation_fixes_nothing : ∀ b : F, b ≠ 0 → ∀ x, (aff 1 b).1 x ≠ x
  fixed_point : ∀ a : Fˣ, a ≠ 1 → ∀ b x : F, (aff a b).1 x = x ↔ x = b / (1 - a)
  same_multiplier : ∀ g h : Aff F, IsConj g h → multiplier g = multiplier h
  classes : Classes F
  counts : Finite F → Counts F
  order_fibre : ∀ a : Fˣ, a ≠ 1 → ∀ b : F, orderOf (aff a b) = orderOf a
  order_translation : ∀ p : ℕ, 0 < p → CharP F p → ∀ b : F, b ≠ 0 → orderOf (aff 1 b) = p
  order_translation_zero : CharZero F → ∀ b : F, b ≠ 0 → ¬ IsOfFinOrder (aff 1 b)
  fixed_point_moves : ∀ (g f : Aff F) (x : F), f.1 x = x → (g * f * g⁻¹).1 (g.1 x) = g.1 x

/-- Certifies `grp.products.affine-group-classes.proof-solve-for-the-fixed-point`. -/
theorem solveForTheFixedPoint : Statement F where
  translation_fixes_nothing b hb x h := by
    rw [aff_apply, Units.val_one, one_mul, add_eq_left] at h
    exact hb h
  fixed_point _ ha := fixed_iff ha
  same_multiplier _ _ := multiplier_of_isConj
  classes := classes
  counts _ := classes.counts
  order_fibre _ ha := order_fibre ha
  order_translation p _ _ b hb :=
    Nat.dvd_antisymm
      (orderOf_dvd_of_pow_eq_one ((translation_pow_eq_one hb p).2 (CharP.cast_eq_zero F p)))
      ((CharP.cast_eq_zero_iff F p _).1 ((translation_pow_eq_one hb _).1 (pow_orderOf_eq_one _)))
  order_translation_zero _ b hb h := by
    obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact hk.ne' (Nat.cast_eq_zero.1 ((translation_pow_eq_one hb k).1 e))
  fixed_point_moves g f x h := by
    change g.1 (f.1 (g.1.symm (g.1 x))) = g.1 x
    rw [Equiv.symm_apply_apply, h]

end Arche.Lessons.GroupProofs.ProductsSemidirect1.AffineClassesFixedPoint
