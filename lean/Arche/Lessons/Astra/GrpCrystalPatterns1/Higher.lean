import Arche.Lessons.Astra.GrpCrystalPatterns1.Coordinates
import Arche.Lessons.Astra.GrpCrystalPatterns1.Units

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Higher
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Point Lattices Chart Reduce Coordinates
open Arche.Lessons.Astra.GrpCrystalPatterns1.Units

variable {Γ : Group2} {b : Grid} {n : ℕ} {u : ℂ} {B : Orth}

lemma axes (h : IsCrystallographic Γ) (p : pointGroup (half Γ) = C n)
    (e : n = 3 ∨ n = 4 ∨ n = 6) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ z, v*z ∈ lattice Γ ↔ ∃ w, lc 1 (ζ n) w = z := by
  obtain ⟨v,w,inj,l,m⟩ := Rotations.step2 (half_crystallographic h)
    (show allowed n by unfold allowed; omega) p
  rw [lattice_half] at l
  have eq : w = ζ n * v := by
    have d := m (1,0)
    rcases e with rfl|rfl|rfl <;>
      simpa [lc_apply,rotAut,shear] using d.symm
  have nv : v ≠ 0 := by
    intro uv
    have z := inj (show lc v w (1,0) = lc v w (0,0) by simp [lc_apply,uv])
    exact one_ne_zero (show (1:ℤ) = 0 from congrArg Prod.fst z)
  refine ⟨v,nv,fun z => ?_⟩
  rw [l]
  refine exists_congr fun a => ?_
  rw [eq,show lc v (ζ n*v) a = v * lc 1 (ζ n) a by rw [lc_apply,lc_apply]; ring]
  exact mul_right_inj' nv

lemma hex_six (z : ℂ) : (∃ w, lc 1 (ζ 6) w = z) ↔ z ∈ L .hex := by
  rw [mem_L,sixth]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    refine ⟨(a+b,b),?_⟩
    simp [lc_apply,P,Q]; ring
  · rintro ⟨⟨a,b⟩,rfl⟩
    refine ⟨(a-b,b),?_⟩
    simp [lc_apply,P,Q]; ring

/-- A complex similarity brings a higher-order rotation lattice to
the square or Eisenstein lattice. -/
lemma standard (h : IsCrystallographic Γ) (p : pointGroup (half Γ) = C n)
    (e : (b = .hex ∧ n = 3) ∨ (b = .square ∧ n = 4) ∨ (b = .hex ∧ n = 6)) :
    ∃ (F : ℂ ≃ₗ[ℝ] ℂ) (v : ℂ), v ≠ 0 ∧ (∀ z, F z = v*z) ∧
      ∀ z, F z ∈ lattice Γ ↔ z ∈ L b := by
  obtain ⟨v,nv,l⟩ := axes h p (by tauto)
  let F : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.smulOfUnit (M := ℂ) (Units.mk0 v nv)).restrictScalars ℝ
  refine ⟨F,v,nv,fun _ => rfl,fun z => ?_⟩
  change v*z ∈ lattice Γ ↔ _
  rw [l]
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · rw [fourth]; rfl
  · exact hex_six _

lemma complex_linear {A : Orth} (m : A ∈ C n) (p : 0 < n) (z : ℂ) :
    A z = A 1*z := by
  have a := pos_sign p m
  rcases rot_or_refl A with ⟨_,v,rfl⟩|r
  · change (v:ℂ)*z = (v:ℂ)*1*z; rw [mul_one]
  · linarith [r.1]

lemma adjust (e : (b = .hex ∧ n = 3) ∨ (b = .square ∧ n = 4) ∨ (b = .hex ∧ n = 6))
    (l : u ∈ L b) (p : ‖u‖ = 1) :
    ∃ A ∈ C n, ∃ σ : Orth, (σ = κ ∨ n = 3 ∧ σ = τ) ∧
      ∀ z, A (σ z) = u * conj z := by
  have ok : Power n u ∨ n = 3 ∧ Power n (-u) := by
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (three_power l p).imp_right fun r => ⟨rfl,r⟩
    · exact Or.inl (square_power l p)
    · exact Or.inl (six_power l p)
  rcases ok with ⟨A,m,g⟩|⟨rfl,A,m,g⟩
  · refine ⟨A,m,κ,.inl rfl,fun z => ?_⟩
    rw [complex_linear m (by omega),g,κ_apply]
  · refine ⟨A,m,τ,.inr ⟨rfl,rfl⟩,fun z => ?_⟩
    rw [complex_linear m (by decide),g,τ_apply,neg_mul_neg]

theorem higher (h : IsCrystallographic Γ) (p : pointGroup (half Γ) = C n)
    (e : (b = .hex ∧ n = 3) ∨ (b = .square ∧ n = 4) ∨ (b = .hex ∧ n = 6))
    (m : B ∈ pointGroup Γ) (s : dt B = -1) : InRow Γ n := by
  obtain ⟨F,v,nv,w,l⟩ := standard h p e
  have vL : v ∈ lattice Γ := by
    have mem : (1:ℂ) ∈ L b := by
      rcases e with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> exact mem_P _
    simpa only [w,mul_one] using (l 1).mpr mem
  obtain ⟨u,eu⟩ := F.surjective (B v)
  have ul := (l u).mp (eu.symm ▸ pointGroup_maps m vL)
  have un : ‖u‖ = 1 := by
    have a := congrArg norm eu
    rw [w,norm_mul,LinearIsometryEquiv.norm_map] at a
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr nv) (a.trans (mul_one _).symm)
  obtain ⟨A,mA,σ,caseσ,acts⟩ := adjust e ul un
  have sign : dt (A⁻¹*B) = -1 := by
    rw [dt_mul,pos_sign (n := n) (by omega) (inv_mem mA),s,one_mul]
  have rev (z : ℂ) : (A⁻¹*B) (F z) = F (σ z) := by
    obtain ⟨t,tB⟩ := refl_form s
    rw [mul_app]
    apply A.injective
    rw [apply_inv_self',w,tB,map_mul,w,complex_linear mA (by omega)]
    have r := acts z
    rw [complex_linear mA (by omega)] at r
    rw [w,tB] at eu
    linear_combination -conj z * eu - v*r
  have rot (z : ℂ) : R n (F z) = F (R n z) := by rw [w,w,Shared.R_apply,Shared.R_apply]; ring
  obtain ⟨x,⟨a⟩⟩ := Coordinates.lift (by omega) p (mul_mem (inv_mem (in_point p mA)) m)
    sign F l rot rev
  rcases caseσ with rfl|⟨rfl,rfl⟩
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact three_k p a
    · exact four_cases p a
    · exact six_case p a
  · have eq : b = .hex := by tauto
    subst b
    exact three_t p a

theorem classify (h : IsCrystallographic Γ) (m : Mixed Γ) :
    ∃ r : Row, PointData Γ r.n ∧ Iso Γ r.group := by
  obtain ⟨n,e,p⟩ := mixed h m
  obtain ⟨B,hB,s⟩ := m.1
  have q : InRow Γ n := by
    rcases e with rfl|rfl|rfl|rfl
    · exact half_turn h p.1 hB s
    · exact higher (b := .hex) h p.1 (by decide) hB s
    · exact higher (b := .square) h p.1 (by decide) hB s
    · exact higher (b := .hex) h p.1 (by decide) hB s
  obtain ⟨r,rfl,iso⟩ := q
  exact ⟨r,p,iso⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Higher
