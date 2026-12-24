import Arche.Lessons.Cosets.Poincare

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaWithoutFiniteness.Check07

/-!
Certificate for the check `dev.grp.cosets.product-formula.without-finiteness.check-07`.

For subgroups `H`, `K` of finite index in an arbitrary group `G`, with `m = [G:H]`,
`n = [G:K]`, `N = [G : H ⊓ K]`: `N` is finite, `lcm m n ∣ N` and `N ≤ m * n` hold in general.
The wrong options are refuted by instances: in `S₃` (`N = lcm m n` and `N ∣ m * n` fail) and in
the Klein four-group (`N = m * n → gcd m n = 1` fails).
Finite index is stated as `index ≠ 0`; no claim is made through `index = 0`.
-/

/-- Option 1: the intersection of two subgroups of finite index has finite index. -/
theorem inf_finite {G : Type} [Group G] (H K : Subgroup G) (hH : H.index ≠ 0)
    (hK : K.index ≠ 0) : (H ⊓ K).index ≠ 0 :=
  Subgroup.index_inf_ne_zero hH hK

/-- Option 2: `lcm m n` divides `N`, by the tower law through `H` and through `K`. -/
theorem lcm_dvd_inf {G : Type} [Group G] (H K : Subgroup G) :
    Nat.lcm H.index K.index ∣ (H ⊓ K).index :=
  Nat.lcm_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)

/-- Option 5: Poincaré's inequality. -/
theorem inf_le_mul {G : Type} [Group G] (H K : Subgroup G) :
    (H ⊓ K).index ≤ H.index * K.index :=
  Subgroup.index_inf_le

/-- The subgroup `{1, s}` of a symmetric group on three letters, for an involution `s`. -/
def pairGroup (s : Equiv.Perm (Fin 3)) (hs : s * s = 1) : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · simp
    · simp
    · simp
    · exact Or.inl hs
  inv_mem' := by
    rintro a (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_right hs)

/-- `H = {e, (1 2)}`. -/
def H12 : Subgroup (Equiv.Perm (Fin 3)) :=
  pairGroup (Equiv.swap 0 1) (by decide)

/-- `K = {e, (1 3)}`. -/
def K13 : Subgroup (Equiv.Perm (Fin 3)) :=
  pairGroup (Equiv.swap 0 2) (by decide)

theorem mem_H12 (x : Equiv.Perm (Fin 3)) : x ∈ H12 ↔ x = 1 ∨ x = Equiv.swap 0 1 := Iff.rfl
theorem mem_K13 (x : Equiv.Perm (Fin 3)) : x ∈ K13 ↔ x = 1 ∨ x = Equiv.swap 0 2 := Iff.rfl

theorem card_perm3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl

theorem card_pairGroup (s : Equiv.Perm (Fin 3)) (hs : s * s = 1) (h1 : s ≠ 1) :
    Nat.card (pairGroup s hs) = 2 := by
  have e : ∀ x : Equiv.Perm (Fin 3), x ∈ pairGroup s hs ↔ x ∈ ({1, s} : Set (Equiv.Perm (Fin 3))) := by
    intro x; simp [pairGroup]
  have : Nat.card (pairGroup s hs) = Nat.card (({1, s} : Set (Equiv.Perm (Fin 3)))) :=
    Nat.card_congr (Equiv.subtypeEquivRight e)
  rw [this, Nat.card_coe_set_eq]
  exact Set.ncard_pair h1.symm

theorem index_pairGroup (s : Equiv.Perm (Fin 3)) (hs : s * s = 1) (h1 : s ≠ 1) :
    (pairGroup s hs).index = 3 := by
  have h := (pairGroup s hs).index_mul_card
  rw [card_pairGroup s hs h1, card_perm3] at h
  omega

theorem H12_index : H12.index = 3 :=
  index_pairGroup _ _ (by decide)

theorem K13_index : K13.index = 3 :=
  index_pairGroup _ _ (by decide)

theorem H12_inf_K13 : H12 ⊓ K13 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 : x ∈ H12 := hx.1
  have h2 : x ∈ K13 := hx.2
  rw [mem_H12] at h1
  rw [mem_K13] at h2
  rcases h1 with rfl | rfl
  · exact Subgroup.one_mem _
  · exfalso
    rcases h2 with h | h
    · revert h; decide
    · revert h; decide

theorem inf_index_six : (H12 ⊓ K13).index = 6 := by
  rw [H12_inf_K13, Subgroup.index_bot, card_perm3]

/-- Option 3: in `S₃`, `m = n = 3` and `N = 6`, so `N ≠ lcm m n`. -/
theorem s3_numbers :
    H12.index = 3 ∧ K13.index = 3 ∧ (H12 ⊓ K13).index = 6 :=
  ⟨H12_index, K13_index, inf_index_six⟩

theorem not_eq_lcm_s3 :
    ¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))), H.index ≠ 0 → K.index ≠ 0 →
      (H ⊓ K).index = Nat.lcm H.index K.index := by
  intro hall
  have := hall H12 K13 (by rw [H12_index]; omega) (by rw [K13_index]; omega)
  rw [inf_index_six, H12_index, K13_index] at this
  revert this; decide

/-- Option 4: in `S₃`, `N = 6` does not divide `mn = 9`. -/
theorem not_dvd_s3 :
    ¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))), H.index ≠ 0 → K.index ≠ 0 →
      (H ⊓ K).index ∣ H.index * K.index := by
  intro hall
  have := hall H12 K13 (by rw [H12_index]; omega) (by rw [K13_index]; omega)
  rw [inf_index_six, H12_index, K13_index] at this
  revert this; decide

/-- Option 6: the Klein four-group has two subgroups of index `2` meeting in index `4 = 2 * 2`,
and `gcd 2 2 = 2 ≠ 1`. -/
theorem not_coprime_klein :
    ¬ ∀ (H K : Subgroup (Multiplicative (ZMod 2 × ZMod 2))), H.index ≠ 0 → K.index ≠ 0 →
      (H ⊓ K).index = H.index * K.index → Nat.gcd H.index K.index = 1 := by
  intro hall
  obtain ⟨H, K, -, -, -, hH, hK, hN, -, -, -⟩ :=
    Arche.Lessons.Cosets.Poincare.kleinFourFactorisationHasNoncoprimeIndices
  have := hall H K (by rw [hH]; omega) (by rw [hK]; omega) (by rw [hN, hH, hK])
  rw [hH, hK] at this
  revert this; decide

/-- The Klein four-group numbers: two subgroups with indices `2` and `2`, intersection of index
`4 = 2 * 2`, and `gcd 2 2 ≠ 1`. -/
theorem klein_numbers :
    ∃ H K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      H.index = 2 ∧ K.index = 2 ∧ (H ⊓ K).index = 4 ∧ (H ⊓ K).index = H.index * K.index ∧
        Nat.gcd H.index K.index ≠ 1 := by
  obtain ⟨H, K, -, -, -, hH, hK, hN, -, -, -⟩ :=
    Arche.Lessons.Cosets.Poincare.kleinFourFactorisationHasNoncoprimeIndices
  refine ⟨H, K, hH, hK, hN, by rw [hN, hH, hK], ?_⟩
  rw [hH, hK]; decide

/-- All six options: the three right ones hold for every group `G` and subgroups of finite index;
the three wrong ones are refuted by explicit groups, with their numbers. -/
theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G), H.index ≠ 0 → K.index ≠ 0 →
      (H ⊓ K).index ≠ 0) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G), H.index ≠ 0 → K.index ≠ 0 →
      Nat.lcm H.index K.index ∣ (H ⊓ K).index) ∧
    (¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))), H.index ≠ 0 → K.index ≠ 0 →
      (H ⊓ K).index = Nat.lcm H.index K.index) ∧
    (H12.index = 3 ∧ K13.index = 3 ∧ (H12 ⊓ K13).index = 6 ∧
      (H12 ⊓ K13).index ≠ Nat.lcm H12.index K13.index) ∧
    (¬ ∀ (H K : Subgroup (Equiv.Perm (Fin 3))), H.index ≠ 0 → K.index ≠ 0 →
      (H ⊓ K).index ∣ H.index * K.index) ∧
    (¬ (H12 ⊓ K13).index ∣ H12.index * K13.index) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G), H.index ≠ 0 → K.index ≠ 0 →
      (H ⊓ K).index ≤ H.index * K.index) ∧
    (¬ ∀ (H K : Subgroup (Multiplicative (ZMod 2 × ZMod 2))), H.index ≠ 0 → K.index ≠ 0 →
      (H ⊓ K).index = H.index * K.index → Nat.gcd H.index K.index = 1) ∧
    (∃ H K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      H.index = 2 ∧ K.index = 2 ∧ (H ⊓ K).index = 4 ∧ (H ⊓ K).index = H.index * K.index ∧
        Nat.gcd H.index K.index ≠ 1) := by
  refine ⟨fun _ _ H K hH hK => inf_finite H K hH hK, fun _ _ H K _ _ => lcm_dvd_inf H K,
    not_eq_lcm_s3, ⟨H12_index, K13_index, inf_index_six, ?_⟩, not_dvd_s3, ?_,
    fun _ _ H K _ _ => inf_le_mul H K, not_coprime_klein, klein_numbers⟩
  · rw [inf_index_six, H12_index, K13_index]; decide
  · rw [inf_index_six, H12_index, K13_index]; decide

end Arche.Developments.ProductFormulaWithoutFiniteness.Check07
