import Arche.Lessons.Astra.GrpCrystalPatterns1.Reduce

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Coordinates
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Point Lattices Chart Reduce

variable {Γ : Group2} {b : Grid} {n : ℕ} {σ B : Orth} {p q : ℂ}

lemma R_ne (e : 1 < n) : R n ≠ 1 := by
  intro h
  have v : orderOf (R n) = n := ζ_order (by omega)
  rw [h,orderOf_one] at v; omega

lemma lift (e : 1 < n) (p : pointGroup (half Γ) = C n)
    (u : B ∈ pointGroup Γ) (s : dt B = -1)
    (F : ℂ ≃ₗ[ℝ] ℂ) (l : ∀ v, F v ∈ lattice Γ ↔ v ∈ L b)
    (r : ∀ z, R n (F z) = F (R n z)) (v : ∀ z, B (F z) = F (σ z)) :
    ∃ x, Nonempty (Frame Γ b n σ x) := by
  obtain ⟨a,ma,va⟩ := in_point p (Subgroup.mem_zpowers (R n))
  obtain ⟨z,fz,_⟩ := Count.step1 (γ := a) (by rw [va,R_sign]) (by rw [va]; exact R_ne e)
  obtain ⟨g,mg,rfl⟩ := u
  obtain ⟨x,hx⟩ := F.surjective (g z - z)
  refine ⟨x,⟨F,z,l,a,ma,va,?_,g,mg,s,?_⟩⟩
  · intro w
    have d := Count.sub_map a (z+F w) z
    rw [fz,va,add_sub_cancel_left,r] at d
    exact (sub_eq_iff_eq_add.mp d).trans (add_comm _ _)
  · intro w
    have d := Count.sub_map g (z+F w) z
    rw [add_sub_cancel_left,v] at d
    rw [map_add F,hx,sub_eq_iff_eq_add.mp d]; abel

lemma equiv_pair (l : LinearIndependent ℝ ![p,q]) (b : Grid) :
    ∃ F : ℂ ≃ₗ[ℝ] ℂ, F (P b) = p ∧ F (Q b) = q := by
  have card : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by
    rw [Fintype.card_fin,Complex.finrank_real_complex]
  let a := basisOfLinearIndependentOfCardEqFinrank (D_ne_iff.mpr (nondegenerate b)) card
  let d := basisOfLinearIndependentOfCardEqFinrank l card
  have e (i : Fin 2) : a.equiv d (Equiv.refl _) (![P b,Q b] i) = ![p,q] i := by
    simpa only [a,d,coe_basisOfLinearIndependentOfCardEqFinrank,Equiv.refl_apply] using
      a.equiv_apply i d (Equiv.refl _)
  exact ⟨_,e 0,e 1⟩

lemma grid_map (F : ℂ ≃ₗ[ℝ] ℂ) (a : F (P b) = p) (d : F (Q b) = q) (w : ℤ × ℤ) :
    F (lc (P b) (Q b) w) = lc p q w := by
  simp only [lc_apply,← zsmul_eq_mul,map_add,map_zsmul,a,d]

lemma lattice_eq (F : ℂ ≃ₗ[ℝ] ℂ) (a : F (P b) = p) (d : F (Q b) = q)
    (l : ∀ z, z ∈ lattice Γ ↔ ∃ w, lc p q w = z) (v : ℂ) :
    F v ∈ lattice Γ ↔ v ∈ L b := by
  rw [l,mem_L]
  refine exists_congr fun w => ?_
  rw [← grid_map F a d,F.injective.eq_iff]

lemma respects (F : ℂ ≃ₗ[ℝ] ℂ) (a : F (P b) = p) (d : F (Q b) = q)
    (θ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (left : ∀ w, σ (lc (P b) (Q b) w) = lc (P b) (Q b) (θ w))
    (right : ∀ w, B (lc p q w) = lc p q (θ w)) (z : ℂ) :
    B (F z) = F (σ z) := by
  have chk (w : ℤ × ℤ) :
      B (F (lc (P b) (Q b) w)) = F (σ (lc (P b) (Q b) w)) := by
    rw [grid_map F a d,right,left,grid_map F a d]
  let h := basisOfLinearIndependentOfCardEqFinrank (D_ne_iff.mpr (nondegenerate b))
    (by rw [Fintype.card_fin,Complex.finrank_real_complex])
  have eq : B.toLinearEquiv.toLinearMap.comp F.toLinearMap =
      F.toLinearMap.comp σ.toLinearEquiv.toLinearMap := by
    apply h.ext
    intro i
    simp only [h,coe_basisOfLinearIndependentOfCardEqFinrank]
    change B (F (![P b,Q b] i)) = F (σ (![P b,Q b] i))
    fin_cases i
    · simpa [lc_apply] using chk (1,0)
    · simpa [lc_apply] using chk (0,1)
  exact LinearMap.congr_fun eq z

theorem half_turn (h : IsCrystallographic Γ) (p : pointGroup (half Γ) = C 2)
    (u : B ∈ pointGroup Γ) (s : dt B = -1) : InRow Γ 2 := by
  obtain ⟨v,w,inj,l,act⟩ := FewSymmetries.step4 h s u
  have li := basis_independent h inj l
  rcases act with e|e
  · obtain ⟨F,a,d⟩ := equiv_pair li .square
    obtain ⟨x,⟨f⟩⟩ := lift (by decide) p u s F (lattice_eq F a d l)
      (by intro z; rw [R_two,R_two,map_neg]) (respects (σ := κ) F a d diag act_diag e)
    exact square_cases p f
  · obtain ⟨F,a,d⟩ := equiv_pair li .centred
    obtain ⟨x,⟨f⟩⟩ := lift (by decide) p u s F (lattice_eq F a d l)
      (by intro z; rw [R_two,R_two,map_neg]) (respects (σ := κ) F a d swap act_swap e)
    exact centred_case p f

end Arche.Lessons.Astra.GrpCrystalPatterns1.Coordinates
