import Arche.Lessons.Crystals.FewSymmetries

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.HalfTurn

open Arche.Lessons.Crystals
open Bieberbach PlaneGroups FewSymmetries Rotations Models

noncomputable section

local notation "I" => Complex.I
local notation "conj" => starRingEnd ℂ

def r : Motion := mot (rotation (-1))

def g : Motion := tr (1 / 2) * mot σ₀

def model : Subgroup Motion := Subgroup.closure {tr 1, tr I, r, g}

@[simp] private theorem r_apply (z : ℂ) : r z = -z := by
  change (-1 : ℂ) * z = -z
  simp

private theorem g_apply (z : ℂ) : g z = 1 / 2 + conj z := rfl

private theorem r_sq : r * r = 1 := by
  ext z
  change r (r z) = z
  simp

private theorem r_inv : r⁻¹ = r := by
  calc
    r⁻¹ = r⁻¹ * (r * r) := by rw [r_sq, mul_one]
    _ = r := by simp [← mul_assoc]

private theorem tr_one : (tr 1 : Motion) ∈ pg := by
  have gmem : g ∈ pg := Subgroup.subset_closure (by simp [g])
  have h := pg.pow_mem gmem 2
  change (tr (1 / 2) * mot σ₀) ^ 2 ∈ pg at h
  rw [pg_sq] at h
  simpa [lc_apply] using h

private theorem normalises (x : Motion) (hx : x ∈ pg) : r * x * r ∈ pg := by
  have included : pg ≤ Subgroup.comap (MulAut.conj r).toMonoidHom pg := by
    rw [pg, Subgroup.closure_le]
    rintro y (rfl | rfl)
    · change r * tr I * r⁻¹ ∈ pg
      rw [conj_tr]
      have h : lin r I = -I := by
        change (-1 : ℂ) * I = -I
        simp
      rw [h]
      have inv : (tr I : Motion)⁻¹ = tr (-I) := by
        ext z
        change (tr I).symm z = _
        apply (tr I : Motion).injective
        simp
      rw [← inv]
      exact pg.inv_mem (Subgroup.subset_closure (by simp))
    · change r * g * r⁻¹ ∈ pg
      have eq : r * g * r⁻¹ = tr (-1) * g := by
        rw [r_inv]
        ext z
        change r (g (r z)) = -1 + g z
        simp only [r_apply, g_apply, map_neg]
        ring
      rw [eq]
      have inv : (tr 1 : Motion)⁻¹ = tr (-1) := by
        ext z
        change (tr 1 : Motion).symm z = _
        apply (tr 1 : Motion).injective
        simp
      rw [← inv]
      exact pg.mul_mem (pg.inv_mem tr_one) (Subgroup.subset_closure (by simp [g]))
  have h := included hx
  change r * x * r⁻¹ ∈ pg at h
  rwa [r_inv] at h

/-- Only the two cosets of the glide group arise upon adjoining the half turn. -/
private def cosets : Subgroup Motion where
  carrier := {x | x ∈ pg ∨ x * r ∈ pg}
  one_mem' := Or.inl pg.one_mem
  mul_mem' {x y} hx hy := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (pg.mul_mem hx hy)
    · exact Or.inr (by simpa only [mul_assoc] using pg.mul_mem hx hy)
    · apply Or.inr
      have eq : (x * r) * (r * y * r) = (x * y) * r := by
        simp only [mul_assoc]
        rw [← mul_assoc r r, r_sq, one_mul]
      exact eq ▸ pg.mul_mem hx (normalises y hy)
    · apply Or.inl
      have eq : (x * r) * (r * (y * r) * r) = x * y := by
        simp only [mul_assoc]
        rw [r_sq, mul_one, ← mul_assoc r r, r_sq, one_mul]
      exact eq ▸ pg.mul_mem hx (normalises (y * r) hy)
  inv_mem' {x} hx := by
    rcases hx with hx | hx
    · exact Or.inl (pg.inv_mem hx)
    · apply Or.inr
      have eq : r * (x * r)⁻¹ * r = x⁻¹ * r := by rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      exact eq ▸ normalises (x * r)⁻¹ (pg.inv_mem hx)

private theorem model_inside : model ≤ cosets := by
  rw [model, Subgroup.closure_le]
  rintro x (rfl | rfl | rfl | rfl)
  · exact Or.inl tr_one
  · exact Or.inl (Subgroup.subset_closure (by simp))
  · exact Or.inr (r_sq.symm ▸ pg.one_mem)
  · exact Or.inl (Subgroup.subset_closure (by simp [g]))

private theorem pg_has_no_reflection {γ : Motion} (hγ : γ ∈ pg)
    (direction : dt (lin γ) = -1) (fixed : ∃ z, γ z = z) : False := by
  have point : lin γ = σ₀ := by
    rcases lin_cases facts_pg.2.1 hγ with e | e
    · have hOne : dt (1 : ℂ ≃ₗᵢ[ℝ] ℂ) = 1 := by
        change LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) = 1
        simp
      rw [e, hOne] at direction
      norm_num at direction
    · exact e
  obtain ⟨z, hz⟩ := fixed
  have linearSquare : lin (γ ^ 2) = 1 := by
    rw [map_pow, point, ← sq_of_reflection dt_σ₀, pow_orderOf_eq_one]
  have square : γ ^ 2 = 1 := by
    have same : (γ ^ 2) z = z := by
      rw [pow_two]
      change γ (γ z) = z
      simp [hz]
    rw [apply_eq, linearSquare] at same
    have zero : (γ ^ 2) 0 = 0 := by simpa using same
    exact motion_ext (by simpa using linearSquare) (by simpa using zero)
  have finite : IsOfFinOrder (⟨γ, hγ⟩ : pg) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, Subtype.ext square⟩
  have eq : γ = 1 := congrArg Subtype.val (pg_torsionfree _ finite)
  exact σ₀_ne (by simpa [eq] using point.symm)

theorem halfTurnsAndAGlide :
    ((g * r) ∈ model ∧ (∀ z : ℂ, (g * r) z = 1 / 2 - conj z) ∧
      ∀ y : ℝ, (g * r) (⟨1 / 4, y⟩ : ℂ) = ⟨1 / 4, y⟩) ∧
    ∀ γ ∈ model, dt (lin γ) = -1 → (∃ z, γ z = z) → lin γ = σ₀ * rotation (-1) := by
  constructor
  · refine ⟨model.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)),
      ?_, ?_⟩
    · intro z
      change g (r z) = _
      rw [r_apply, g_apply, map_neg, sub_eq_add_neg]
    · intro y
      change g (r (⟨1 / 4, y⟩ : ℂ)) = _
      rw [r_apply, g_apply, map_neg]
      apply Complex.ext <;> norm_num
  · intro γ hg direction fixed
    obtain listed | other := model_inside hg
    · exact False.elim (pg_has_no_reflection listed direction fixed)
    · have cancels : lin γ = lin (γ * r) * rotation (-1) := by
        have eq : (γ * r) * r = γ := by rw [mul_assoc, r_sq, mul_one]
        calc
          lin γ = lin ((γ * r) * r) := congrArg lin eq.symm
          _ = lin (γ * r) * rotation (-1) := by rw [map_mul, r, lin_mot]
      obtain base | flip := lin_cases facts_pg.2.1 other
      · rw [cancels, base, one_mul, dt, det_rotation] at direction
        norm_num at direction
      · exact cancels.trans (congrArg (fun A => A * rotation (-1)) flip)

end

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.HalfTurn
