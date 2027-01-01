import Arche.Lessons.Astra.GrpCrystalPatterns2.PlaneBases
import Arche.Lessons.Astra.GrpCrystalPatterns2.PlanePoint

/-! Checks of every lattice column, for arbitrary crystallographic realizations. A third
turn preserves the hexagonal grid with basis 1,ζ₃. We use 1,1+ζ₃ for the angle π/3. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.PlaneShapes

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Catalogue Rows Lattices Point PlaneTable PlaneBases PlanePoint
open Arche.Lessons.Astra.GrpCrystalPatterns1.Models
open scoped Classical
noncomputable section

open scoped RealInnerProductSpace ComplexConjugate

variable {Γ : Group2} {b : Grid} {n : ℕ} {u : ℂ} {A : Orth} {k : Kind}

lemma low_reflections (hn : n = 1 ∨ n = 2) (e : Admissible b n κ u)
    (m : A ∈ pointGroup (Full b n κ u)) (s : dt A = -1) : A = κ ∨ A = τ := by
  rcases hn with rfl|rfl
  · obtain ⟨g,hg,rfl⟩ := m
    exact .inl (only_κ e hg s)
  · exact axes e m s

lemma rectangular (h : IsCrystallographic Γ) (hn : n = 1 ∨ n = 2)
    (e : Admissible .square n κ u) (i : Iso Γ (Full .square n κ u)) :
    HasShape Γ .rectangular := by
  refine move_rect (Negative.full_crystal e) h (iso_symm i)
    (grid_basis (Negative.full_lattice e)) ⟨_,rev_point _ _ _ _,κ_sign,?_,?_⟩ ?_
  · simp [P]
  · simp [Q]
  intro A m s
  rcases low_reflections hn e m s with rfl|rfl
  · left; simp [P,Q]
  · right; simp [P,Q]

lemma rhombic (h : IsCrystallographic Γ) (hn : n = 1 ∨ n = 2)
    (e : Admissible .centred n κ u) (i : Iso Γ (Full .centred n κ u)) :
    HasShape Γ .rhombic := by
  refine move_rhomb (Negative.full_crystal e) h (iso_symm i)
    (grid_basis (Negative.full_lattice e)) ⟨_,rev_point _ _ _ _,κ_sign,κ_c⟩ ?_
  intro A m s
  rcases low_reflections hn e m s with rfl|rfl
  · exact .inl ⟨κ_c,κ_d⟩
  · right
    change τ c = -d ∧ τ d = -c
    rw [τ,mul_app,mul_app,κ_c,κ_d,R_two,R_two]
    exact ⟨rfl,rfl⟩

lemma inner_product (v r : ℂ) : ⟪v, v*r⟫ = r.re * ‖v‖ ^ 2 := by
  rw [Complex.inner, mul_comm v r, mul_assoc, Complex.mul_conj, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq]

lemma angle_sixth {v : ℂ} (hv : v ≠ 0) :
    InnerProductGeometry.angle v (v*(ζ 6 : ℂ)) = Real.pi / 3 := by
  have re : (ζ 6 : ℂ).re = 1/2 := by rw [sixth,Complex.add_re,real_ω]; norm_num
  have ne := norm_ne_zero_iff.mpr hv
  rw [InnerProductGeometry.angle, inner_product, re, norm_mul, Circle.norm_coe, mul_one, ← sq,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 ne), ← Real.cos_pi_div_three]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

lemma square (h : IsCrystallographic Γ) (r : pointGroup (half Γ) = C 4) :
    HasShape Γ .square := by
  obtain ⟨F,v,_,f,l⟩ := Higher.standard (b := .square) h r (by decide)
  have m : ∀ z, F z ∈ lattice Γ ↔ z ∈ lattice (Base .square 4) := by
    rw [Arche.Lessons.Astra.GrpCrystalPatterns1.Positive.base_lattice .four]; exact l
  have a := mapped F m (grid_basis (Arche.Lessons.Astra.GrpCrystalPatterns1.Positive.base_lattice .four))
  refine ⟨_,_,a,?_⟩
  change ‖F 1‖ = ‖F Complex.I‖ ∧ ⟪F 1,F Complex.I⟫ = 0
  rw [f,f,mul_one,norm_mul,Complex.norm_I,mul_one,inner_product,Complex.I_re,zero_mul]
  exact ⟨rfl,rfl⟩

lemma hexagonal (h : IsCrystallographic Γ) (r : pointGroup (half Γ) = C n)
    (hn : n = 3 ∨ n = 6) : HasShape Γ .hexagonal := by
  obtain ⟨F,v,nv,f,l⟩ := Higher.standard (b := .hex) h r (by tauto)
  have m : ∀ z, F z ∈ lattice Γ ↔ z ∈ lattice (Base .hex 6) := by
    rw [Arche.Lessons.Astra.GrpCrystalPatterns1.Positive.base_lattice .six]; exact l
  have basis : BasisFor (Base .hex 6) 1 (ζ 6) := by
    refine ⟨D_ne_iff.mpr ?_,fun z => ?_⟩
    · simpa [D,sixth] using imag_ω.ne'
    · rw [Arche.Lessons.Astra.GrpCrystalPatterns1.Positive.base_lattice .six]
      exact (Higher.hex_six z).symm
  refine ⟨_,_,mapped F m basis,?_⟩
  change ‖F 1‖ = ‖F (ζ 6)‖ ∧ InnerProductGeometry.angle (F 1) (F (ζ 6)) = _
  rw [f,f,mul_one,norm_mul,Circle.norm_coe,mul_one]
  exact ⟨rfl,angle_sixth nv⟩

theorem shapes (h : IsCrystallographic Γ) (i : Iso Γ k.group) : HasShape Γ (shape k) := by
  have r := (point_of_iso h i).2.2.1
  cases k with
  | pos a =>
    cases a
    · exact any_grid h
    · exact any_grid h
    · exact hexagonal h (n := 3) r (by decide)
    · exact square h r
    · exact hexagonal h (n := 6) r (by decide)
  | pm =>
    change Iso Γ pm at i
    rw [pm_eq] at i
    exact rectangular h (by decide) (kappa_zero (.plain .square)) i
  | pg =>
    change Iso Γ pg at i
    rw [pg_eq] at i
    exact rectangular h (by decide) glide i
  | cm =>
    change Iso Γ cm at i
    rw [cm_eq] at i
    exact rhombic h (by decide) (kappa_zero (.plain .centred)) i
  | mixed a =>
    cases a
    · exact rectangular h (by decide) (kappa_zero .twoSq) i
    · exact rectangular h (by decide) pmg_data i
    · exact rectangular h (by decide) pgg_data i
    · exact rhombic h (by decide) (kappa_zero .twoCe) i
    · exact hexagonal h (n := 3) r (by decide)
    · exact hexagonal h (n := 3) r (by decide)
    · exact square h r
    · exact square h r
    · exact hexagonal h (n := 6) r (by decide)

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.PlaneShapes
