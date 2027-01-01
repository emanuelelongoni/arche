import Arche.Lessons.Astra.GrpCrystalPatterns1.Models
import Arche.Lessons.Astra.GrpCrystalPatterns1.Crossings

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Parallel
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Bundles Point Rows Negative Flip Peaks Lattices Residues Catalogue Models Crossings
open Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

variable {Γ : Group2} {b : Grid} {σ : Orth} {x : ℂ}

/-- Transport of parallel mirrors by a lattice vector. -/
lemma shift (a v : Mirror Γ) (ma : lin a.1 = σ) (mv : lin v.1 = σ) {z : ℂ}
    (h : z ∈ lattice Γ) (q : z + a.1 0 = v.1 0 + σ z) : border a = border v := by
  apply step_eq
  right
  refine ⟨_,show tr z ∈ Γ from h,?_⟩
  apply mul_inv_eq_iff_eq_mul.mpr
  apply motion_ext
  · rw [map_mul,map_mul,ma,mv,lin_tr,one_mul,mul_one]
  · rw [mul_zero',mul_zero',lin_tr,tr_apply,add_zero,mv]
    exact q

lemma kappa_zero_offset (a : Mirror Γ) (p : lin a.1 = κ) : (a.1 0).re = 0 := by
  have v := congrArg Complex.re ((Twos.square_iff a.2.2.1).mp (mirror_sq a))
  rw [p,κ_apply,Complex.add_re,Complex.conj_re,Complex.zero_re] at v
  linarith

lemma tau_real (a : Mirror Γ) (p : lin a.1 = τ) : (a.1 0).im = 0 := by
  have v := congrArg Complex.im ((Twos.square_iff a.2.2.1).mp (mirror_sq a))
  rw [p,τ_apply,Complex.add_im,Complex.neg_im,Complex.conj_im,Complex.zero_im] at v
  linarith

lemma pure (a : Mirror (Full b 1 κ 0)) :
    lin a.1 = κ ∧ (a.1 0).re = 0 ∧ a.1 0 ∈ L b := by
  have e := kappa_zero (Fits.plain b)
  have f := only_κ e a.2.1 a.2.2.1
  have p := (rev_class e a.2.1 a.2.2.1).2
  rw [Cong,sub_zero] at p
  exact ⟨f,kappa_zero_offset a f,p⟩

def horizontal (b : Grid) : Mirror (Full b 1 κ 0) :=
  ⟨_,rev_mem b 1 κ 0,by rw [lin_mirror,κ_sign],0,mirror_zero _ _⟩

lemma ht0 (b : Grid) : (horizontal b).1 0 = 0 := mirror_zero _ _

lemma imag_form {v : ℂ} {j : ℤ} (a : v.re = 0) (p : v.im = j) :
    v = (j:ℂ)*Complex.I := by apply Complex.ext <;> simp [a,p]

lemma cm_axis (a : Mirror (Full .centred 1 κ 0)) : ∃ j : ℤ, a.1 0 = (j:ℂ)*Complex.I := by
  obtain ⟨_,u,⟨⟨i,j⟩,e⟩⟩ := pure a
  rw [← e] at u ⊢
  refine ⟨i,imag_form u ?_⟩
  rw [lc_re] at u
  rw [lc_im]
  norm_num [P,Q,c,d] at u ⊢
  linarith

lemma cm_border : Nat.card (Border cm) = 1 := by
  rw [cm_eq]
  have sub (a : Mirror (Full .centred 1 κ 0)) : border (horizontal .centred) = border a := by
    obtain ⟨j,e⟩ := cm_axis a
    apply shift _ _ (pure _).1 (pure _).1 (z := (j:ℂ)*c)
    · rw [full_lattice (kappa_zero (.plain .centred))]
      exact mul_int ce_c j
    · rw [ht0,add_zero,e,κ_apply,map_mul,map_intCast,show conj c = d from κ_c,← minus]
      ring
  exact at_most_one (fun a v => (sub a).symm.trans (sub v)) ⟨horizontal _⟩

lemma pg_border : Nat.card (Border pg) = 0 := by
  rw [pg_eq]
  apply disconnected
  intro a
  exact Twos.miss_κ glide (by norm_num)
    ⟨_,a.2.1,only_κ glide a.2.1 a.2.2.1,mirror_sq a⟩

lemma pmg_axis (a : Mirror Row.pmg.group) :
    lin a.1 = τ ∧ ∃ j : ℤ, a.1 0 = 1/2+(j:ℂ) := by
  have t := (axes pmg_data ⟨_,a.2.1,rfl⟩ a.2.2.1).resolve_left fun e =>
    Twos.miss_κ pmg_data (by norm_num) ⟨_,a.2.1,e,mirror_sq a⟩
  obtain ⟨j,_,u,_⟩ := sq_coord (rev_class pmg_data a.2.1 a.2.2.1).2
  refine ⟨t,j,?_⟩
  apply Complex.ext
  · norm_num at u ⊢
    linarith
  · simp [tau_real a t]

lemma pmg_border : Nat.card (Border Row.pmg.group) = 1 := by
  let a : Mirror Row.pmg.group := ⟨_,τ_offset pmg_data,by rw [lin_mirror,τ_sign],1/2/2,by
    rw [mirror_apply,τ_apply,map_div₀,map_div₀,map_one,star_two]; unfold Row.offset; ring⟩
  have q : a.1 0 = 1/2 := mirror_zero _ _
  have g : ρ 2 ∈ Row.pmg.group := base_le .square 2 κ (1/2) (rot_base _ _)
  let v := carried g a
  have pv : v.1 0 = -(1/2) := by
    rw [show v.1 = ρ 2*a.1*(ρ 2)⁻¹ from move g a]
    simp only [mul_zero',inv_zero',ρ_zero,map_zero,neg_zero,add_zero,zero_add,q,lin_ρ,R_two]
  have z : border a = border v := step_eq (.inr ⟨_,g,rfl⟩)
  have mem (i : ℤ) : (i:ℂ) ∈ lattice Row.pmg.group := by
    rw [row_lattice]
    simpa [Row.grid] using mul_int sq1 i
  have sub (b : Mirror Row.pmg.group) : border a = border b := by
    obtain ⟨m,j,e⟩ := pmg_axis b
    obtain ⟨i,p|p⟩ := half_part j
    · apply shift a b (pmg_axis a).1 m (mem i)
      rw [q,e,p,τ_apply,map_intCast]; push_cast; ring
    · refine z.trans (shift v b (pmg_axis v).1 m (mem (i+1)) ?_)
      rw [pv,e,p,τ_apply,map_intCast]; push_cast; ring
  exact at_most_one (fun b t => (sub b).symm.trans (sub t)) ⟨a⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Parallel
