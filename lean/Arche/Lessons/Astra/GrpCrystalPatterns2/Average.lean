import Arche.Lessons.Astra.GrpCrystalPatterns2.Extend

/-! The defect in the original coordinates and its mean over the finite point group.
This adapts the planar average in `GrpCrystalPatterns1.Affine` to arbitrary dimension. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Average

open Arche.Lessons.Crystals.Bieberbach Frames Extend
open scoped Classical
noncomputable section

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Γ Δ : Subgroup (V ≃ᵃⁱ[ℝ] V)}
variable {φ : Γ ≃* Δ}

def defect (E : Extension φ) (g : Γ) : V :=
  E.F.symm ((φ g : V ≃ᵃⁱ[ℝ] V) 0) - (g : V ≃ᵃⁱ[ℝ] V) 0

lemma cocycle (E : Extension φ) (g j : Γ) :
    defect E (g*j) = defect E g + lin (g : V ≃ᵃⁱ[ℝ] V) (defect E j) := by
  apply E.F.injective
  simp only [defect, map_mul, Subgroup.coe_mul, mul_zero', map_sub, map_add,
    E.F.apply_symm_apply, E.acts]
  abel

lemma vanishes (E : Extension φ) (g : Γ) (h : lin (g : V ≃ᵃⁱ[ℝ] V) = 1) : defect E g = 0 := by
  have p := eq_tr h
  have m : (g : V ≃ᵃⁱ[ℝ] V) 0 ∈ lattice Γ := by rw [mem_lattice,← p]; exact g.2
  have w := E.lift _ m
  rw [show (⟨tr ((g : V ≃ᵃⁱ[ℝ] V) 0),m⟩ : Γ) = g from Subtype.ext p.symm] at w
  rw [defect,w,tr_apply,add_zero,E.F.symm_apply_apply,sub_self]

lemma same (E : Extension φ) (a b : Γ) (w : lin (a : V ≃ᵃⁱ[ℝ] V) = lin (b : V ≃ᵃⁱ[ℝ] V)) :
    defect E a = defect E b := by
  have h : lin ((b⁻¹*a:Γ) : V ≃ᵃⁱ[ℝ] V) = 1 := by simp [← w]
  have e := cocycle E b (b⁻¹*a)
  rwa [mul_inv_cancel_left,vanishes E _ h,map_zero,add_zero] at e

def t (E : Extension φ) (A : pointGroup Γ) := defect E (pick A)

lemma descend (E : Extension φ) (g : Γ) : t E (part g) = defect E g :=
  same E _ _ (pick_lin _)

lemma crossed (E : Extension φ) (A B : pointGroup Γ) :
    t E (A*B) = t E A + (A : V ≃ₗᵢ[ℝ] V) (t E B) := by
  have m := same E (pick (A*B)) (pick A * pick B)
    (by rw [pick_lin, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, pick_lin, pick_lin])
  rw [cocycle, pick_lin] at m
  exact m

variable [FiniteDimensional ℝ V]

lemma average (h : IsCrystallographic Γ) (E : Extension φ) :
    ∃ s : V, ∀ A : pointGroup Γ, t E A = s - (A : V ≃ₗᵢ[ℝ] V) s := by
  let : Finite (pointGroup Γ) := pointGroup_finite h
  let := Fintype.ofFinite (pointGroup Γ)
  let N := Fintype.card (pointGroup Γ)
  have nz : (N:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let S := ∑ A, t E A
  refine ⟨(N:ℝ)⁻¹ • S,fun A => ?_⟩
  have u : S = (N:ℝ) • t E A + (A : V ≃ₗᵢ[ℝ] V) S := by
    have r := Equiv.sum_comp (Equiv.mulLeft A) (t E)
    change (∑ B, t E (A*B)) = S at r
    simp only [crossed,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← map_sum] at r
    rw [Nat.cast_smul_eq_nsmul]; exact r.symm
  rw [eq_sub_iff_add_eq]
  conv_rhs => rw [u]
  rw [smul_add,inv_smul_smul₀ nz,map_smul]

theorem realize (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (φ : Γ ≃* Δ) :
    ∃ (F : V ≃ₗ[ℝ] V) (s : V), Exact φ F s := by
  obtain ⟨E⟩ := extension h k φ
  obtain ⟨s,w⟩ := average h E
  refine ⟨E.F,s,fun g y => ?_⟩
  have r := w (part g)
  rw [descend,defect] at r
  change _ = s - lin (g : V ≃ᵃⁱ[ℝ] V) s at r
  have e := congrArg E.F r
  simp only [map_sub, E.F.apply_symm_apply, E.acts] at e
  rw [apply_eq (φ g : V ≃ᵃⁱ[ℝ] V) y,apply_eq (g : V ≃ᵃⁱ[ℝ] V) (E.F.symm y - s)]
  simp only [map_add, map_sub, E.acts, E.F.apply_symm_apply]
  linear_combination (norm := abel) e

theorem affine_iff (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) :
    Nonempty (Γ ≃* Δ) ↔ AffineConjugate Γ Δ := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨F,s,w⟩ := realize h k φ
    exact ⟨F,F s,exact_image φ F s w⟩
  · rintro ⟨_,_,e⟩
    exact iso_of_image e

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Average
