import Arche.Lessons.First.G1Affine.Meet

set_option autoImplicit false

namespace Arche.Developments.WhenFlatsMeet.Claim1

/-!
Certificate for the claim `m1` of `dev.geo.affine.meet.when-flats-meet`, stated in the opening and
answered in the section "How much room do two flats need?".

`flat P W` is the flat `P + W`, defined in the certificate of `geo.affine.meet`. An affine space `X`
with the shifts `V` is Mathlib's `AddTorsor V X`.
-/

open Module Arche.Lessons.First.G1Affine.Meet

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- Two planes in dimension 3 with a common point: the join has the dimension `4 - dim (U ∩ W)`, and
there is room only for 3. If `dim (U ∩ W)` is 2, the planes are equal. -/
theorem finrank_inf_eq_one (hV : finrank K V = 3) {P Q : X} {U W : Submodule K V}
    (hU : finrank K U = 2) (hW : finrank K W = 2) (hne : flat P U ≠ flat Q W)
    (hm : (flat P U ∩ flat Q W).Nonempty) : finrank K ↥(U ⊓ W) = 1 := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have hJ := finrank_join_of_meet hm
  have hle := Submodule.finrank_le (joinDir P Q U W)
  have hd := Submodule.finrank_mono (inf_le_left : U ⊓ W ≤ U)
  have h2 : finrank K ↥(U ⊓ W) ≠ 2 := fun h => by
    have e1 : U ⊓ W = U := Submodule.eq_of_le_of_finrank_eq inf_le_left (h.trans hU.symm)
    have e2 : U ⊓ W = W := Submodule.eq_of_le_of_finrank_eq inf_le_right (h.trans hW.symm)
    obtain ⟨R, hR⟩ := hm
    exact hne (by rw [flat_eq_of_mem hR.1, flat_eq_of_mem hR.2, ← e2.symm.trans e1])
  omega

/-- Two planes in dimension 3 without a common point: the join has the dimension
`5 - dim (U ∩ W)`, so `dim (U ∩ W) = 2`. -/
theorem direction_eq (hV : finrank K V = 3) {P Q : X} {U W : Submodule K V}
    (hU : finrank K U = 2) (hW : finrank K W = 2) (hm : ¬ (flat P U ∩ flat Q W).Nonempty) :
    U = W := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have hJ := finrank_join_of_not_meet hm
  have hle := Submodule.finrank_le (joinDir P Q U W)
  have hd := Submodule.finrank_mono (inf_le_left : U ⊓ W ≤ U)
  rw [← Submodule.eq_of_le_of_finrank_eq (inf_le_left : U ⊓ W ≤ U) (by omega)]
  exact Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)

end

section
variable (K : Type*) [Field K]

/-- The shifts that move only the second ship. -/
def moveSecond : Submodule K (Fin 4 → K) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  smul_mem' := by rintro a v ⟨h1, h2⟩; exact ⟨by simp [h1], by simp [h2]⟩

/-- The shifts that move only the first ship. -/
def moveFirst : Submodule K (Fin 4 → K) where
  carrier := {v | v 2 = 0 ∧ v 3 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by rintro v w ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  smul_mem' := by rintro a v ⟨h1, h2⟩; exact ⟨by simp [h1], by simp [h2]⟩

/-- Two numbers are free. -/
def equivSecond : moveSecond K ≃ₗ[K] K × K where
  toFun v := (v.1 2, v.1 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨![0, 0, p.1, p.2], rfl, rfl⟩
  left_inv v := by
    obtain ⟨v, h0, h1⟩ := v
    ext i
    fin_cases i
    exacts [h0.symm, h1.symm, rfl, rfl]
  right_inv _ := rfl

/-- Two numbers are free. -/
def equivFirst : moveFirst K ≃ₗ[K] K × K where
  toFun v := (v.1 0, v.1 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨![p.1, p.2, 0, 0], rfl, rfl⟩
  left_inv v := by
    obtain ⟨v, h0, h1⟩ := v
    ext i
    fin_cases i
    exacts [rfl, rfl, h0.symm, h1.symm]
  right_inv _ := rfl

theorem finrank_second : finrank K (moveSecond K) = 2 := by
  rw [(equivSecond K).finrank_eq, finrank_prod, finrank_self]

theorem finrank_first : finrank K (moveFirst K) = 2 := by
  rw [(equivFirst K).finrank_eq, finrank_prod, finrank_self]

end

/-- The claim `m1`. -/
theorem certificate (K : Type*) [Field K] :
    -- two planes `P + U` and `Q + W` in an affine space of dimension 3
    (∀ (V X : Type*) [AddCommGroup V] [Module K V] [AddTorsor V X], finrank K V = 3 →
      ∀ (P Q : X) (U W : Submodule K V), finrank K U = 2 → finrank K W = 2 →
        -- if they are different and have a common point, the common points are exactly a line
        (flat P U ≠ flat Q W → (flat P U ∩ flat Q W).Nonempty →
          ∃ (R : X) (L : Submodule K V), finrank K L = 1 ∧ flat P U ∩ flat Q W = flat R L) ∧
        -- if they have no common point, they have the same direction
        (flat P U ∩ flat Q W = ∅ → U = W)) ∧
    -- the states of two ships: `x = (x₁, y₁, x₂, y₂)`
    ∀ a b c d : K,
      (∃ (P : Fin 4 → K) (U : Submodule K (Fin 4 → K)), finrank K U = 2 ∧
        {x : Fin 4 → K | x 0 = a ∧ x 1 = b} = flat P U) ∧
      (∃ (Q : Fin 4 → K) (W : Submodule K (Fin 4 → K)), finrank K W = 2 ∧
        {x : Fin 4 → K | x 2 = c ∧ x 3 = d} = flat Q W) ∧
      {x : Fin 4 → K | x 0 = a ∧ x 1 = b} ∩ {x | x 2 = c ∧ x 3 = d} = {![a, b, c, d]} := by
  refine ⟨?_, fun a b c d => ⟨⟨![a, b, 0, 0], moveSecond K, finrank_second K, ?_⟩,
    ⟨![0, 0, c, d], moveFirst K, finrank_first K, ?_⟩, ?_⟩⟩
  · intro V X _ _ _ hV P Q U W hU hW
    refine ⟨fun hne hm => ?_, fun h => direction_eq hV hU hW (Set.not_nonempty_iff_eq_empty.2 h)⟩
    have h1 := finrank_inf_eq_one hV hU hW hne hm
    obtain ⟨R, hR⟩ := hm
    exact ⟨R, U ⊓ W, h1, inter_eq hR.1 hR.2⟩
  · ext x
    rw [mem_flat]
    change _ ↔ x 0 - a = 0 ∧ x 1 - b = 0
    rw [sub_eq_zero, sub_eq_zero]; rfl
  · ext x
    rw [mem_flat]
    change _ ↔ x 2 - c = 0 ∧ x 3 - d = 0
    rw [sub_eq_zero, sub_eq_zero]; rfl
  · ext x
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      ext i
      fin_cases i
      exacts [h0, h1, h2, h3]
    · rintro rfl
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

end Arche.Developments.WhenFlatsMeet.Claim1
