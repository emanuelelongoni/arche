import Arche.Lessons.Astra.GrpCrystalPatterns2.Frames

/-! Averaging lifts for Bieberbach III. The integer denominator is the order of the point group. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Origin

open Arche.Lessons.Crystals.Bieberbach Frames
open scoped Classical
noncomputable section

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Γ Δ : Subgroup (V ≃ᵃⁱ[ℝ] V)}

def offset (s : V) (g : V ≃ᵃⁱ[ℝ] V) := g 0 + s - lin g s

lemma offset_sub (s : V) {g h : V ≃ᵃⁱ[ℝ] V} (e : lin g = lin h) :
    offset s g - offset s h = g 0 - h 0 := by
  rw [offset, offset, e, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]

lemma offset_tr (s : V) (g : V ≃ᵃⁱ[ℝ] V) (v : V) :
    offset s (tr v * g) = v + offset s g := by
  rw [offset, offset, mul_zero', map_mul, lin_tr, one_mul, tr_apply, add_zero]
  change v + g 0 + s - lin g s = _
  abel

/-- After translating by s, *all* elements in each fibre have the asserted denominator. -/
theorem normalize [FiniteDimensional ℝ V] (h : IsCrystallographic Γ) :
    ∃ s : V, ∀ g : Γ, Nat.card (pointGroup Γ) • offset s (g : V ≃ᵃⁱ[ℝ] V) ∈ lattice Γ := by
  let : Finite (pointGroup Γ) := pointGroup_finite h
  let := Fintype.ofFinite (pointGroup Γ)
  let N := Fintype.card (pointGroup Γ)
  have nz : (N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let a (B : pointGroup Γ) := (pick B : V ≃ᵃⁱ[ℝ] V) 0
  let S := ∑ B, a B
  let s := (N:ℝ)⁻¹ • (-S)
  have ns : N • s = -S := by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_inv_smul₀ nz _
  refine ⟨s,fun g => ?_⟩
  let A := lin (g : V ≃ᵃⁱ[ℝ] V)
  have diff (B : pointGroup Γ) :
      (g : V ≃ᵃⁱ[ℝ] V) 0 + A (a B) - a (part g * B) ∈ lattice Γ := by
    rw [show (g : V ≃ᵃⁱ[ℝ] V) 0 + A (a B) = ((g * pick B : Γ) : V ≃ᵃⁱ[ℝ] V) 0
      from (mul_zero' _ _).symm]
    apply same_lin (g * pick B).property (pick (part g * B)).property
    rw [Subgroup.coe_mul,map_mul,pick_lin,pick_lin,Subgroup.coe_mul]
    rfl
  have sm := (lattice Γ).sum_mem (t := Finset.univ) (fun B _ => diff B)
  have perm : (∑ B, a (part g * B)) = S := Equiv.sum_comp (Equiv.mulLeft (part g)) a
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ← map_sum, perm] at sm
  rw [Nat.card_eq_fintype_card, offset, smul_sub, smul_add, ← map_nsmul (lin (g : V ≃ᵃⁱ[ℝ] V)), ns, map_neg]
  change N • (g : V ≃ᵃⁱ[ℝ] V) 0 + -S - -A S ∈ lattice Γ
  rw [show N • (g : V ≃ᵃⁱ[ℝ] V) 0 + -S - -A S =
    N • (g : V ≃ᵃⁱ[ℝ] V) 0 + A S - S by abel]
  exact sm

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Origin
