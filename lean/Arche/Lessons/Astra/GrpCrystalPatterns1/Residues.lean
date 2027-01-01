import Arche.Lessons.Astra.GrpCrystalPatterns1.Lattices

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Residues
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Lattices

variable {b : Grid} {z : ℂ}

lemma half_part (i : ℤ) : ∃ k : ℤ, i = 2*k ∨ i = 2*k+1 :=
  ⟨i/2, by omega⟩

lemma thirds (i : ℤ) : ∃ k : ℤ, i = 3*k ∨ i = 3*k+1 ∨ i = 3*k-1 :=
  ⟨(i+1)/3,by omega⟩

lemma two (h : Peak b 2 z) :
    Cong b z 0 ∨ Cong b z (P b/2) ∨ Cong b z (Q b/2) ∨ Cong b z ((P b+Q b)/2) := by
  rw [Peak,R_two] at h
  obtain ⟨⟨i,j⟩,e⟩ := mem_L.mp h
  simp only [lc_apply] at e
  obtain ⟨p,hp⟩ := half_part i
  obtain ⟨q,hq⟩ := half_part j
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> push_cast at e
  · left; unfold Cong; rw [show z-0 = p * P b + q * Q b by linear_combination -e/2]
    exact comb b p q
  · right; right; left
    unfold Cong; rw [show z-Q b/2 = p * P b + q * Q b by linear_combination -e/2]
    exact comb b p q
  · right; left
    unfold Cong; rw [show z-P b/2 = p * P b + q * Q b by linear_combination -e/2]
    exact comb b p q
  · right; right; right
    unfold Cong; rw [show z-(P b+Q b)/2 = p * P b + q * Q b by linear_combination -e/2]
    exact comb b p q

lemma two_square (h : Peak .square 2 z) :
    Cong .square z 0 ∨ Cong .square z (1/2) ∨
    Cong .square z (Complex.I/2) ∨ Cong .square z c := by
  simpa only [P,Q,show (1+Complex.I)/2 = c by unfold c; ring] using two h

lemma two_centred (h : Peak .centred 2 z) :
    Cong .centred z 0 ∨ Cong .centred z (c/2) ∨
    Cong .centred z (d/2) ∨ Cong .centred z (1/2) := by
  simpa only [P,Q,plus] using two h

lemma inv3 : (1-ω)*h₃ = 1 := by
  unfold h₃; linear_combination -(1/3:ℂ)*square_ω

lemma inv4 : (1-Complex.I)*c = 1 := by
  unfold c; linear_combination -(1/2:ℂ)*Complex.I_sq

lemma third_real : h₃.re = 1/2 := by norm_num [h₃,real_ω]
lemma third_conj : conj h₃ = 1-h₃ := by
  unfold h₃
  have t : conj (3:ℂ) = 3 := by
    rw [show (3:ℂ) = 2+1 by norm_num,map_add,star_two,map_one]
  rw [map_div₀,map_add,t,star_two,conj_ω]
  ring

lemma three (h : Peak .hex 3 z) :
    Cong .hex z 0 ∨ Cong .hex z h₃ ∨ Cong .hex z (-h₃) := by
  rw [Peak,Shared.R_apply] at h
  obtain ⟨⟨i,j⟩,e⟩ := mem_L.mp h
  simp only [lc_apply,P,Q,mul_one,show (ζ 3:ℂ) = ω by rfl] at e
  have a : z = (i+j:ℂ)*h₃ - j := by
    linear_combination -h₃ * e + (-(j:ℂ)-z)*inv3
  obtain ⟨k,w⟩ := thirds (i+j)
  have key (u : ℂ) (e' : (i:ℂ)+j = 3*k+u) : Cong .hex z (u*h₃) := by
    rw [Cong,a,e',show (3*(k:ℂ)+u)*h₃-j-u*h₃ = ((2*k-j:ℤ):ℂ)*P .hex+(k:ℂ)*Q .hex by
      simp only [h₃,P,Q]; push_cast; ring]
    exact comb _ _ _
  rcases w with r|r|r
  · left; simpa using key 0 (by rw [add_zero]; exact_mod_cast r)
  · right; left; simpa using key 1 (by exact_mod_cast r)
  · right; right
    simpa using key (-1) (by rw [← sub_eq_add_neg]; exact_mod_cast r)

lemma four (h : Peak .square 4 z) : Cong .square z 0 ∨ Cong .square z c := by
  rw [Peak,Shared.R_apply,fourth] at h
  obtain ⟨⟨i,j⟩,e⟩ := mem_L.mp h
  simp only [lc_apply,P,Q,mul_one] at e
  have a : z = (i+j:ℂ)*c - j := by
    linear_combination -c * e + (-(j:ℂ)-z)*inv4
  obtain ⟨k,w⟩ := half_part (i+j)
  have key (u : ℂ) (e' : (i:ℂ)+j = 2*k+u) : Cong .square z (u*c) := by
    rw [Cong,a,e',show (2*(k:ℂ)+u)*c-j-u*c = ((k-j:ℤ):ℂ)*P .square+(k:ℂ)*Q .square by
      simp only [c,P,Q]; push_cast; ring]
    exact comb _ _ _
  rcases w with r|r
  · left; simpa using key 0 (by rw [add_zero]; exact_mod_cast r)
  · right; simpa using key 1 (by exact_mod_cast r)

lemma six (h : Peak .hex 6 z) : z ∈ L .hex := by
  rw [Peak,Shared.R_apply,sixth] at h
  have m := R_mem .six _ h
  rw [Shared.R_apply,sixth,show (1+ω)*(z-(1+ω)*z) = z by
    linear_combination -z*square_ω] at m
  exact m

lemma sq_coord {x : ℂ} (e : x ∈ L .square) : ∃ i j : ℤ, x.re = i ∧ x.im = j := by
  obtain ⟨⟨i,j⟩,rfl⟩ := e
  exact ⟨i,j,by simp [lc_re,lc_im,P,Q]⟩

lemma half_nonint (i : ℤ) : (1:ℝ)/2 ≠ i := by
  intro e
  have a : (0:ℤ) < i := by exact_mod_cast (show (0:ℝ) < i by linarith)
  have b : i < (1:ℤ) := by exact_mod_cast (show (i:ℝ) < 1 by linarith)
  omega

lemma half_not_sq : (1:ℂ)/2 ∉ L .square := by
  intro e
  obtain ⟨i,_,a,_⟩ := sq_coord e
  exact half_nonint i (by simpa using a)

lemma c_not_sq : c ∉ L .square := by
  intro e
  obtain ⟨i,_,a,_⟩ := sq_coord e
  exact half_nonint i (by simpa [c] using a)

lemma half_not_ce : (1:ℂ)/2 ∉ L .centred := by
  rintro ⟨⟨i,j⟩,e⟩
  have h := congrArg Complex.re e
  have v := congrArg Complex.im e
  norm_num [lc_re,lc_im,P,Q,c,d] at h v
  exact half_nonint i (by linarith)

lemma third_peak : Peak .hex 3 h₃ := by
  rw [Peak,Shared.R_apply,show (ζ 3:ℂ) = ω by rfl,show h₃-ω*h₃=1 by linear_combination inv3]
  exact he1

lemma four_peak : Peak .square 4 c := p4g_data.peak

lemma third_not : h₃ ∉ L .hex := by
  rintro ⟨⟨i,j⟩,e⟩
  have v := congrArg Complex.im e
  simp [lc_im,P,Q,h₃] at v
  have k : (j:ℝ) = 1/3 := mul_right_cancel₀ imag_ω.ne' (by linarith)
  have a : (0:ℤ) < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  have b : j < (1:ℤ) := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
  omega

end Arche.Lessons.Astra.GrpCrystalPatterns1.Residues
