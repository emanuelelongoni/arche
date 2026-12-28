import Mathlib

namespace Arche.Lessons.Astra.ZooSymmetricGroupS31.Vectors

open Matrix Equiv

abbrev G := GL (Fin 2) (ZMod 2)
abbrev V := Fin 2 → ZMod 2
abbrev X := {v : V // v ≠ 0}

def applyNZ (M : G) (v : X) : X :=
  ⟨M.val *ᵥ v.val, fun h => v.property ((smul_eq_zero_iff_eq M).mp h)⟩

def θ : G →* Perm X where
  toFun M := {
    toFun := applyNZ M
    invFun := applyNZ M⁻¹
    left_inv := fun v => Subtype.ext (inv_smul_smul M v.val)
    right_inv := fun v => Subtype.ext (smul_inv_smul M v.val) }
  map_one' := Perm.ext fun v => Subtype.ext (one_smul G v.val)
  map_mul' M N := Perm.ext fun v => Subtype.ext (mul_smul M N v.val)

def basis (j : Fin 2) : X := ⟨Pi.single j 1, by simp⟩

theorem faithful : Function.Injective θ := by
  intro M N eq
  apply Units.ext
  ext i j
  have E : M.val *ᵥ (basis j).val = N.val *ᵥ (basis j).val :=
    congrArg (fun p : Perm X => (p (basis j)).val) eq
  simpa [basis] using congrFun E i

def Claim : Prop :=
  Fintype.card X = 3 ∧ (∃ e : G ≃* Perm X, ∀ (M : G) (v : X),
    (e M v).val = M.val *ᵥ v.val) ∧ Nonempty (G ≃* Perm (Fin 3))

private theorem finish (h : Function.Bijective θ) : Claim := by
  have three : Fintype.card X = 3 := by decide
  let e := MulEquiv.ofBijective θ h
  exact ⟨three, ⟨e, fun M v => rfl⟩, ⟨e.trans (Fintype.equivFinOfCardEq three).permCongrHom⟩⟩

theorem counting : Claim := by
  have six : Nat.card G = 6 := by
    rw [Matrix.card_GL_field, ZMod.card]
    decide
  apply finish
  rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, Nat.card_perm, six, Nat.card_eq_fintype_card]
  exact ⟨faithful, by decide⟩

private def cols (u w : X) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j => ![u.val, w.val] j i

private theorem invertible_cols (u w : X) (h : u ≠ w) : IsUnit (cols u w) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
  revert h w u
  decide +kernel

private theorem sum_third : ∀ u w z : X, u ≠ w → u ≠ z → w ≠ z → u.val + w.val = z.val := by
  simp only [← and_imp]
  decide +kernel

theorem extension : Claim := by
  refine finish ⟨faithful, fun π => ?_⟩
  have diff : basis 0 ≠ basis 1 := by decide
  let M := (invertible_cols _ _ (π.injective.ne diff)).unit
  have first (j : Fin 2) : M.val *ᵥ (basis j).val = (π (basis j)).val := by
    change cols (π (basis 0)) (π (basis 1)) *ᵥ _ = _
    ext i
    fin_cases j <;> simp [cols, basis, Function.swap]
  refine ⟨M, Perm.ext fun v => Subtype.ext ?_⟩
  change M.val *ᵥ v.val = (π v).val
  by_cases a : basis 0 = v
  · exact a ▸ first 0
  by_cases b : basis 1 = v
  · exact b ▸ first 1
  rw [← sum_third _ _ _ diff a b, mulVec_add, first, first]
  exact sum_third _ _ _ (π.injective.ne diff) (π.injective.ne a) (π.injective.ne b)

end Arche.Lessons.Astra.ZooSymmetricGroupS31.Vectors
