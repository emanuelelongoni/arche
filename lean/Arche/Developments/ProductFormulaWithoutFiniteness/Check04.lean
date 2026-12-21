import Mathlib

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaWithoutFiniteness.Check04

/-!
Certificate for the check `dev.grp.cosets.product-formula.without-finiteness.check-04`.

In any group `G` (possibly infinite) with subgroups `H`, `K` of indices `4` and `10`, the index
of `H ⊓ K` is nonzero, a multiple of `lcm 4 10 = 20` and at most `4 * 10 = 40`, hence `20` or
`40`. Both values occur: in `ℤ` with `4ℤ`, `10ℤ`, and in `ℤ/4 × ℤ/10` with the two factors.
`Subgroup.index` is `0` for infinite index, so every statement here also has the hypothesis
`index = n` with `n > 0`, and the conclusion `index ≠ 0` is a real finiteness statement.
-/

/-- (G1) General statement, for any group. -/
theorem general {G : Type} [Group G] (H K : Subgroup G) (hh : H.index = 4) (hk : K.index = 10) :
    (H ⊓ K).index ≠ 0 ∧ 20 ∣ (H ⊓ K).index ∧ (H ⊓ K).index ≤ 40 ∧
      ((H ⊓ K).index = 20 ∨ (H ⊓ K).index = 40) := by
  have ne : (H ⊓ K).index ≠ 0 :=
    Subgroup.index_inf_ne_zero (by rw [hh]; decide) (by rw [hk]; decide)
  have dvd : Nat.lcm H.index K.index ∣ (H ⊓ K).index :=
    Nat.lcm_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)
  rw [hh, hk] at dvd
  have upper := Subgroup.index_inf_le (H := H) (K := K)
  rw [hh, hk] at upper
  change 20 ∣ (H ⊓ K).index at dvd
  refine ⟨ne, dvd, upper, ?_⟩
  have pos := Nat.pos_of_ne_zero ne
  omega

/-- (I1) The value `20` occurs, in `ℤ`. -/
theorem instance_twenty :
    (AddSubgroup.zmultiples (4 : ℤ)).index = 4 ∧ (AddSubgroup.zmultiples (10 : ℤ)).index = 10 ∧
      (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).index = 20 ∧
      ¬ 40 ∣ (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).index ∧
      ¬ (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).index ≤ 14 ∧
      ¬ (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).index ≤ 10 := by
  have h4 : (AddSubgroup.zmultiples (4 : ℤ)).index = 4 := by
    rw [Int.index_zmultiples]; rfl
  have h10 : (AddSubgroup.zmultiples (10 : ℤ)).index = 10 := by
    rw [Int.index_zmultiples]; rfl
  have h20 : (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).index = 20 := by
    have e : AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ) =
        AddSubgroup.zmultiples (20 : ℤ) := by
      ext x
      simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
      omega
    rw [e, Int.index_zmultiples]; rfl
  refine ⟨h4, h10, h20, ?_, ?_, ?_⟩ <;> rw [h20] <;> decide

/-- The index of `{0} × ℤ/10` in `ℤ/4 × ℤ/10` is `4`. -/
theorem index_left : (AddSubgroup.prod (⊥ : AddSubgroup (ZMod 4)) (⊤ : AddSubgroup (ZMod 10))).index
    = 4 := by
  have e : AddSubgroup.prod (⊥ : AddSubgroup (ZMod 4)) (⊤ : AddSubgroup (ZMod 10)) =
      (AddMonoidHom.fst (ZMod 4) (ZMod 10)).ker := by
    ext x
    simp [AddSubgroup.mem_prod]
  have r : (AddMonoidHom.fst (ZMod 4) (ZMod 10)).range = ⊤ :=
    AddMonoidHom.range_eq_top.2 Prod.fst_surjective
  rw [e, AddSubgroup.index_ker, r]
  rw [Nat.card_congr (AddSubgroup.topEquiv (G := ZMod 4)).toEquiv]
  simp

/-- The index of `ℤ/4 × {0}` in `ℤ/4 × ℤ/10` is `10`. -/
theorem index_right :
    (AddSubgroup.prod (⊤ : AddSubgroup (ZMod 4)) (⊥ : AddSubgroup (ZMod 10))).index = 10 := by
  have e : AddSubgroup.prod (⊤ : AddSubgroup (ZMod 4)) (⊥ : AddSubgroup (ZMod 10)) =
      (AddMonoidHom.snd (ZMod 4) (ZMod 10)).ker := by
    ext x
    simp [AddSubgroup.mem_prod]
  have r : (AddMonoidHom.snd (ZMod 4) (ZMod 10)).range = ⊤ :=
    AddMonoidHom.range_eq_top.2 Prod.snd_surjective
  rw [e, AddSubgroup.index_ker, r]
  rw [Nat.card_congr (AddSubgroup.topEquiv (G := ZMod 10)).toEquiv]
  simp

/-- (I2) The value `40` occurs, in `ℤ/4 × ℤ/10`. -/
theorem instance_forty :
    (AddSubgroup.prod (⊥ : AddSubgroup (ZMod 4)) (⊤ : AddSubgroup (ZMod 10))).index = 4 ∧
      (AddSubgroup.prod (⊤ : AddSubgroup (ZMod 4)) (⊥ : AddSubgroup (ZMod 10))).index = 10 ∧
      (AddSubgroup.prod (⊥ : AddSubgroup (ZMod 4)) (⊤ : AddSubgroup (ZMod 10)) ⊓
        AddSubgroup.prod (⊤ : AddSubgroup (ZMod 4)) (⊥ : AddSubgroup (ZMod 10))).index = 40 ∧
      ¬ (AddSubgroup.prod (⊥ : AddSubgroup (ZMod 4)) (⊤ : AddSubgroup (ZMod 10)) ⊓
        AddSubgroup.prod (⊤ : AddSubgroup (ZMod 4)) (⊥ : AddSubgroup (ZMod 10))).index ≤ 20 := by
  have e : AddSubgroup.prod (⊥ : AddSubgroup (ZMod 4)) (⊤ : AddSubgroup (ZMod 10)) ⊓
      AddSubgroup.prod (⊤ : AddSubgroup (ZMod 4)) (⊥ : AddSubgroup (ZMod 10)) = ⊥ := by
    ext x
    simp only [AddSubgroup.mem_inf, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
      AddSubgroup.mem_top, and_true, true_and, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  have h40 : (AddSubgroup.prod (⊥ : AddSubgroup (ZMod 4)) (⊤ : AddSubgroup (ZMod 10)) ⊓
      AddSubgroup.prod (⊤ : AddSubgroup (ZMod 4)) (⊥ : AddSubgroup (ZMod 10))).index = 40 := by
    rw [e, AddSubgroup.index_bot, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  exact ⟨index_left, index_right, h40, by rw [h40]; decide⟩

/-- (W) `20` is strictly stronger than `2` and `10` as a divisibility requirement. -/
theorem weaker_options :
    (∀ n : ℕ, 20 ∣ n → 2 ∣ n ∧ 10 ∣ n) ∧
      ¬ (∀ n : ℕ, 10 ∣ n → 20 ∣ n) ∧ ¬ (∀ n : ℕ, 2 ∣ n → 20 ∣ n) := by
  refine ⟨fun n h => ⟨Nat.dvd_trans (by decide) h, Nat.dvd_trans (by decide) h⟩, ?_, ?_⟩
  · intro h; exact absurd (h 10 (dvd_refl _)) (by decide)
  · intro h; exact absurd (h 2 (dvd_refl _)) (by decide)

/-- All claims of the check. -/
theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G), H.index = 4 → K.index = 10 →
      (H ⊓ K).index ≠ 0 ∧ 20 ∣ (H ⊓ K).index ∧ (H ⊓ K).index ≤ 40 ∧
        ((H ⊓ K).index = 20 ∨ (H ⊓ K).index = 40)) ∧
    ((AddSubgroup.zmultiples (4 : ℤ)).index = 4 ∧ (AddSubgroup.zmultiples (10 : ℤ)).index = 10 ∧
      (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).index = 20 ∧
      ¬ 40 ∣ (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).index ∧
      ¬ (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).index ≤ 14 ∧
      ¬ (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).index ≤ 10) ∧
    ((AddSubgroup.prod (⊥ : AddSubgroup (ZMod 4)) (⊤ : AddSubgroup (ZMod 10))).index = 4 ∧
      (AddSubgroup.prod (⊤ : AddSubgroup (ZMod 4)) (⊥ : AddSubgroup (ZMod 10))).index = 10 ∧
      (AddSubgroup.prod (⊥ : AddSubgroup (ZMod 4)) (⊤ : AddSubgroup (ZMod 10)) ⊓
        AddSubgroup.prod (⊤ : AddSubgroup (ZMod 4)) (⊥ : AddSubgroup (ZMod 10))).index = 40 ∧
      ¬ (AddSubgroup.prod (⊥ : AddSubgroup (ZMod 4)) (⊤ : AddSubgroup (ZMod 10)) ⊓
        AddSubgroup.prod (⊤ : AddSubgroup (ZMod 4)) (⊥ : AddSubgroup (ZMod 10))).index ≤ 20) ∧
    ((∀ n : ℕ, 20 ∣ n → 2 ∣ n ∧ 10 ∣ n) ∧
      ¬ (∀ n : ℕ, 10 ∣ n → 20 ∣ n) ∧ ¬ (∀ n : ℕ, 2 ∣ n → 20 ∣ n)) :=
  ⟨fun _ _ H K hh hk => by
      obtain ⟨a, b, c, d⟩ := general H K hh hk
      exact ⟨a, b, c, d⟩,
    instance_twenty, instance_forty, weaker_options⟩

end Arche.Developments.ProductFormulaWithoutFiniteness.Check04
