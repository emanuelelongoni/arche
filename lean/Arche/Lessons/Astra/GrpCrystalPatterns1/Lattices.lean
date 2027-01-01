import Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Lattices
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

variable {b : Grid} {n : ℕ} {u v w : ℂ}

lemma real_ω : ω.re = -(1/2) := by
  rw [ω,ζ,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
    show 2*Real.pi/(3:ℕ) = Real.pi - Real.pi/3 by push_cast; ring,Real.cos_pi_sub,
    Real.cos_pi_div_three]

lemma imag_ω : 0 < ω.im := by
  obtain ⟨_,_,_,p,_⟩ := ζ_rel (n := 3) (by decide)
  exact p

lemma conj_ω : conj ω = -1-ω := by
  apply Complex.ext <;> simp [real_ω]; ring

lemma square_ω : ω^2 = -1-ω := by
  have e : ω * conj ω = 1 := by rw [ω,Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  rw [conj_ω] at e
  linear_combination -e

lemma fourth : (ζ 4 : ℂ) = Complex.I := by
  rw [ζ,Circle.coe_exp,show 2*Real.pi/(4:ℕ) = Real.pi/2 by push_cast; ring]
  apply Complex.ext <;> simp

lemma sixth : (ζ 6 : ℂ) = 1+ω := by
  rw [show 1+ω = -conj ω by rw [conj_ω]; ring,ω,ζ,ζ,Circle.coe_exp,Circle.coe_exp,
      show 2*Real.pi/(6:ℕ) = Real.pi/3 by push_cast; ring,
      show 2*Real.pi/(3:ℕ) = Real.pi-Real.pi/3 by push_cast; ring]
  apply Complex.ext <;> simp only [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im,
    Real.sin_pi_sub,Real.cos_pi_sub,neg_neg]

lemma nondegenerate (b : Grid) : D (P b) (Q b) ≠ 0 := by
  cases b
  · exact D_one
  · exact D_cm
  · simpa [D,P,Q] using imag_ω.ne'

lemma mul_int (h : u ∈ L b) (i : ℤ) : (i : ℂ) * u ∈ L b := by
  simpa only [zsmul_eq_mul] using (L b).zsmul_mem h i

lemma linear (f : Orth) (a : f (P b) ∈ L b) (d : f (Q b) ∈ L b) (z : ℂ)
    (hz : z ∈ L b) : f z ∈ L b := by
  obtain ⟨v,rfl⟩ := mem_L.mp hz
  rw [lc_apply,← zsmul_eq_mul,← zsmul_eq_mul,map_add,map_zsmul,map_zsmul]
  exact add_mem ((L b).zsmul_mem a _) ((L b).zsmul_mem d _)

lemma sq1 : (1:ℂ) ∈ L .square := mem_P _
lemma sqI : Complex.I ∈ L .square := mem_Q _
lemma ce_c : c ∈ L .centred := mem_P _
lemma ce_d : d ∈ L .centred := mem_Q _
lemma he1 : (1:ℂ) ∈ L .hex := mem_P _
lemma heω : ω ∈ L .hex := mem_Q _
lemma plus : c+d = 1 := by unfold c d; ring
lemma minus : c-d = Complex.I := by unfold c d; ring
lemma ce1 : (1:ℂ) ∈ L .centred := plus ▸ (add_mem ce_c ce_d : c+d ∈ L .centred)
lemma ceI : Complex.I ∈ L .centred := minus ▸ (sub_mem ce_c ce_d : c-d ∈ L .centred)
lemma sq_half : (2:ℂ)*c = 1+Complex.I := by unfold c; ring
@[simp] lemma star_two : conj (2:ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
lemma κ_c : κ c = d := by norm_num [c,d,sub_eq_add_neg]
lemma κ_d : κ d = c := by norm_num [c,d,sub_eq_add_neg]

lemma kappa_mem (b : Grid) : ∀ z ∈ L b, κ z ∈ L b := by
  apply linear
  · cases b
    · simpa [P] using sq1
    · rw [P,κ_c]; exact ce_d
    · simpa [P] using he1
  · cases b
    · simp only [Q,κ_apply,Complex.conj_I]; exact neg_mem sqI
    · rw [Q,κ_d]; exact ce_c
    · rw [Q,κ_apply,conj_ω]; exact sub_mem (neg_mem he1) heω

lemma R_mem (u : Fits b n) : ∀ z ∈ L b, R n z ∈ L b := by
  cases u with
  | plain => intro z hz; rw [R_one]; exact hz
  | twoSq | twoCe => intro z hz; rw [R_two]; exact neg_mem hz
  | three =>
    apply linear
    · simp only [P]; rw [Shared.R_apply,mul_one]; exact heω
    · rw [Q,Shared.R_apply,show (ζ 3:ℂ) = ω by rfl,← pow_two,square_ω]
      exact sub_mem (neg_mem he1) heω
  | four =>
    apply linear
    · simp only [P]; rw [Shared.R_apply,fourth,mul_one]; exact sqI
    · rw [Q,Shared.R_apply,fourth,Complex.I_mul_I]; exact neg_mem sq1
  | six =>
    apply linear
    · simp only [P]; rw [Shared.R_apply,sixth,mul_one]; exact add_mem he1 heω
    · rw [Q,Shared.R_apply,sixth,show (1+ω)*ω = -1 by linear_combination square_ω]
      exact neg_mem he1

lemma peak_zero (b : Grid) (n : ℕ) : Peak b n 0 := by simp [Peak]

lemma kappa_zero (f : Fits b n) : Admissible b n κ 0 :=
  ⟨f,κ_sign,kappa_mem b,peak_zero _ _,by simp⟩

lemma pmg_data : Admissible .square 2 κ (1/2) := by
  refine ⟨.twoSq,κ_sign,kappa_mem _,?_,?_⟩
  · rw [Peak,R_two,show (1:ℂ)/2 - -(1/2) = 1 by ring]; exact sq1
  · convert sq1 using 1
    norm_num [κ_apply]

lemma pgg_data : Admissible .square 2 κ c := by
  refine ⟨.twoSq,κ_sign,kappa_mem _,?_,?_⟩
  · rw [Peak,R_two,sub_neg_eq_add,← two_mul,sq_half]; exact add_mem sq1 sqI
  · rw [κ_c,plus]; exact sq1

lemma p4g_data : Admissible .square 4 κ c := by
  refine ⟨.four,κ_sign,kappa_mem _,?_,?_⟩
  · rw [Peak,Shared.R_apply,fourth,show c-Complex.I*c = 1 by
      unfold c; linear_combination -(1/2:ℂ) * Complex.I_sq]
    exact sq1
  · rw [κ_c,plus]; exact sq1

theorem data (r : Row) : Admissible r.grid r.n r.reflect r.offset := by
  cases r
  · exact kappa_zero .twoSq
  · exact pmg_data
  · exact pgg_data
  · exact kappa_zero .twoCe
  · change Admissible .hex 3 τ 0
    refine ⟨.three,τ_sign,?_,peak_zero _ _,by simp⟩
    intro z hz
    rw [τ_apply]; exact neg_mem (kappa_mem _ _ hz)
  · exact kappa_zero .three
  · exact kappa_zero .four
  · exact p4g_data
  · exact kappa_zero .six

end Arche.Lessons.Astra.GrpCrystalPatterns1.Lattices
