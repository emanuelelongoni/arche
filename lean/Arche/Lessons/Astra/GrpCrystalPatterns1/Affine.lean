import Arche.Lessons.Astra.GrpCrystalPatterns1.Linear

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Affine
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Arche.Lessons.Astra.GrpCrystalPatterns1.Linear

variable {Γ Δ : Group2} {φ : Γ ≃* Δ}

/-- Translation defect of the linear extension of φ. -/
def Df (E : Extension φ) (g : Γ) := (φ g:Motion) 0 - E.F ((g:Motion) 0)

lemma cocycle (E : Extension φ) (g j : Γ) :
    Df E (g*j) = Df E g + lin (φ g:Motion) (Df E j) := by
  unfold Df
  rw [map_mul,Subgroup.coe_mul,Subgroup.coe_mul,mul_zero',mul_zero',map_add,map_sub,E.acts]
  abel

lemma vanishes (E : Extension φ) (g : Γ) (h : lin (g:Motion) = 1) : Df E g = 0 := by
  have p := eq_tr h
  have m : (g:Motion) 0 ∈ lattice Γ := by rw [mem_lattice,← p]; exact g.2
  have w := E.lift _ m
  rw [show (⟨tr ((g:Motion) 0),m⟩ : Γ) = g from Subtype.ext p.symm] at w
  rw [Df,w,tr_apply,add_zero,sub_self]

lemma same (E : Extension φ) (a b : Γ) (w : lin (a:Motion) = lin (b:Motion)) :
    Df E a = Df E b := by
  have h : lin ((b⁻¹*a:Γ):Motion) = 1 := by simp [← w]
  have e := cocycle E b (b⁻¹*a)
  rwa [mul_inv_cancel_left,vanishes E _ h,map_zero,add_zero] at e

def pick (A : pointGroup Γ) : Γ := ⟨Count.lift A,Count.lift_mem A⟩

lemma average (h : IsCrystallographic Γ) (E : Extension φ) :
    ∃ c : ℂ, ∀ g : Γ, c = Df E g + lin (φ g:Motion) c := by
  classical
  let : Finite (pointGroup Γ) := pointGroup_finite h
  let := Fintype.ofFinite (pointGroup Γ)
  let N := Fintype.card (pointGroup Γ)
  have nz : (N:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let f (A : pointGroup Γ) := Df E (pick A)
  let T := ∑ A, f A
  refine ⟨(N:ℝ)⁻¹ • T,fun g => ?_⟩
  let B : pointGroup Γ := ⟨lin (g:Motion),_,g.2,rfl⟩
  have w (A : pointGroup Γ) : f (B*A) = Df E g + lin (φ g:Motion) (f A) := by
    refine (same E (pick (B*A)) (g * pick A) ?_).trans (cocycle E g (pick A))
    change lin (Count.lift (B*A)) = _
    rw [Count.lin_lift,Subgroup.coe_mul,Subgroup.coe_mul,map_mul]
    change lin (g:Motion) * (A:Orth) = lin (g:Motion) * lin (Count.lift A)
    rw [Count.lin_lift]
  have u : T = (N:ℝ) • Df E g + lin (φ g:Motion) T := by
    have r := Equiv.sum_comp (Equiv.mulLeft B) f
    change (∑ A, f (B*A)) = T at r
    simp only [w,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← map_sum] at r
    rw [Nat.cast_smul_eq_nsmul]; exact r.symm
  conv_lhs => rw [u]
  rw [smul_add,inv_smul_smul₀ nz,map_smul]

structure Transport (Γ Δ : Group2) where
  φ : Γ ≃* Δ
  f : ℂ ≃ₜ ℂ
  equivariant : ∀ (g : Γ) (z : ℂ), f ((g:Motion) z) = (φ g:Motion) (f z)
  sign : ∀ g : Γ, dt (lin (φ g:Motion)) = dt (lin (g:Motion))

def Transport.symm (T : Transport Γ Δ) : Transport Δ Γ where
  φ := T.φ.symm
  f := T.f.symm
  equivariant g z := by
    apply T.f.injective
    rw [Homeomorph.apply_symm_apply,T.equivariant,MulEquiv.apply_symm_apply,
      Homeomorph.apply_symm_apply]
  sign g := by rw [← T.sign (T.φ.symm g),MulEquiv.apply_symm_apply]

lemma transport (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (i : Iso Γ Δ) :
    Nonempty (Transport Γ Δ) := by
  obtain ⟨φ⟩ := i
  obtain ⟨E⟩ := extension h k φ
  obtain ⟨c,w⟩ := average h E
  let f := E.F.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)
  refine ⟨⟨φ,f,fun g z => ?_,E.sign⟩⟩
  change E.F ((g:Motion) z) + c = (φ g:Motion) (E.F z + c)
  rw [apply_eq (g:Motion) z,apply_eq (φ g:Motion) (E.F z + c),map_add,map_add,E.acts]
  conv_lhs => rw [w g,Df]
  abel

end Arche.Lessons.Astra.GrpCrystalPatterns1.Affine
