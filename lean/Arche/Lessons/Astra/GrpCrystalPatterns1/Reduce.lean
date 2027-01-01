import Arche.Lessons.Astra.GrpCrystalPatterns1.Chart
import Arche.Lessons.Astra.GrpCrystalPatterns1.Residues

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Reduce
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Chart Lattices Residues

variable {Γ : Group2} {x : ℂ} {n : ℕ}

def interchange : Orth := R 4 * κ

lemma inter_apply (z : ℂ) : interchange z = Complex.I * conj z := by
  rw [interchange,mul_app,Shared.R_apply,fourth,κ_apply]
lemma inter_invol (z : ℂ) : interchange (interchange z) = z := by
  rw [inter_apply,inter_apply,map_mul,Complex.conj_I,starRingEnd_self_apply,
    ← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
lemma inter_mem (z : ℂ) (e : z ∈ L .square) : interchange z ∈ L .square :=
  R_mem .four _ (kappa_mem _ _ e)

/-- Exchange the two lattice axes and take the other reflection. -/
def turn (a : Frame Γ .square 2 κ (Complex.I/2)) : Frame Γ .square 2 κ (1/2) where
  F := interchange.toLinearEquiv.trans a.F
  s := a.s
  lat v := by
    change a.F (interchange v) ∈ lattice Γ ↔ _
    rw [a.lat]
    exact ⟨fun e => inter_invol v ▸ inter_mem _ e,inter_mem v⟩
  r := a.r
  rmem := a.rmem
  rlin := a.rlin
  rot z := by
    change a.r (a.s + a.F (interchange z)) = a.s + a.F (interchange (R 2 z))
    rw [a.rot,R_two,R_two,map_neg interchange]
  y := a.y * a.r
  ymem := mul_mem a.ymem a.rmem
  ysign := by rw [map_mul,dt_mul,a.ysign,a.rlin,R_sign,mul_one]
  rev z := by
    change (a.y*a.r) (a.s + a.F (interchange z)) =
      a.s + a.F (interchange (1/2+κ z))
    rw [Count.mul_app',a.rot,a.rev,R_two,inter_apply,inter_apply,κ_apply,κ_apply,
      map_neg (starRingEnd ℂ),map_mul (starRingEnd ℂ),Complex.conj_I,map_add (starRingEnd ℂ),
      map_div₀ (starRingEnd ℂ),map_one,star_two,starRingEnd_self_apply]
    congr 2; ring

def InRow (Γ : Group2) (n : ℕ) := ∃ r : Row, r.n = n ∧ Iso Γ r.group

lemma square_cases (p : pointGroup (half Γ) = C 2) (a : Frame Γ .square 2 κ x) : InRow Γ 2 := by
  rcases two_square a.necessary.1 with h|h|h|h
  · exact ⟨.pmm,rfl,(a.adjust h).iso p⟩
  · exact ⟨.pmg,rfl,(a.adjust h).iso p⟩
  · exact ⟨.pmg,rfl,(turn (a.adjust h)).iso p⟩
  · exact ⟨.pgg,rfl,(a.adjust h).iso p⟩

lemma centred_case (p : pointGroup (half Γ) = C 2)
    (a : Frame Γ .centred 2 κ x) : InRow Γ 2 := by
  rcases two_centred a.necessary.1 with h|h|h|h
  · exact ⟨.cmm,rfl,(a.adjust h).iso p⟩
  · have m := (a.adjust h).necessary.2
    rw [show κ (c/2) = d/2 by rw [κ_apply,map_div₀,star_two]; exact congrArg (· / 2) κ_c,
      ← add_div,plus] at m
    exact (half_not_ce m).elim
  · have m := (a.adjust h).necessary.2
    rw [show κ (d/2) = c/2 by rw [κ_apply,map_div₀,star_two]; exact congrArg (· / 2) κ_d,
      ← add_div,add_comm d,plus] at m
    exact (half_not_ce m).elim
  · have v : Peak .centred 2 (c/2) := by
      rw [Peak,R_two,show c/2 - -(c/2) = c by ring]
      exact ce_c
    have e : Cong .centred (1/2+κ (c/2)-c/2) 0 := by
      rw [Cong,sub_zero,show κ (c/2) = d/2 by
        rw [κ_apply,map_div₀,star_two]; exact congrArg (· / 2) κ_c,
        show 1/2+d/2-c/2=d by linear_combination -(1/2:ℂ)*plus]
      exact ce_d
    exact ⟨.cmm,rfl,(((a.adjust h).move v).adjust e).iso p⟩

lemma triple (h : Peak .hex 3 x) : 3*x ∈ L .hex := by
  rw [Peak,Shared.R_apply,show (ζ 3:ℂ) = ω by rfl] at h
  have v := R_mem .three _ h
  rw [Shared.R_apply,show (ζ 3:ℂ) = ω by rfl] at v
  rw [show 3*x = (x-ω*x) + (x-ω*x) + ω*(x-ω*x) by linear_combination x*square_ω]
  exact add_mem (add_mem h h) v

lemma three_k (p : pointGroup (half Γ) = C 3) (a : Frame Γ .hex 3 κ x) :
    InRow Γ 3 := by
  obtain ⟨u,v⟩ := a.necessary
  have h : Peak .hex 3 (-x) := by
    rw [Peak,map_neg,show -x - -R 3 x = -(x - R 3 x) by abel]
    exact neg_mem u
  have e : Cong .hex (x+κ (-x)- -x) 0 := by
    rw [Cong,sub_zero,map_neg,show x + -κ x - -x = 3*x-(x+κ x) by ring]
    exact sub_mem (triple u) v
  exact ⟨.p31m,rfl,((a.move h).adjust e).iso p⟩

lemma three_t (p : pointGroup (half Γ) = C 3) (a : Frame Γ .hex 3 τ x) :
    InRow Γ 3 := by
  rcases three a.necessary.1 with h|h|h
  · exact ⟨.p3m1,rfl,(a.adjust h).iso p⟩
  · have m := (a.adjust h).necessary.2
    rw [τ_apply,third_conj,show h₃ + -(1-h₃) = 2*h₃-1 by ring] at m
    exact (third_not (by
      rw [show h₃ = 3*h₃-((2*h₃-1)+1) by ring]
      exact sub_mem (triple third_peak) (add_mem m he1))).elim
  · have m := (a.adjust h).necessary.2
    rw [map_neg,τ_apply,third_conj,show -h₃ + - -(1-h₃) = 1-2*h₃ by ring] at m
    exact (third_not (by
      rw [show h₃ = 3*h₃-(1-(1-2*h₃)) by ring]
      exact sub_mem (triple third_peak) (sub_mem he1 m))).elim

lemma four_cases (p : pointGroup (half Γ) = C 4) (a : Frame Γ .square 4 κ x) :
    InRow Γ 4 := by
  rcases four a.necessary.1 with h|h
  · exact ⟨.p4m,rfl,(a.adjust h).iso p⟩
  · exact ⟨.p4g,rfl,(a.adjust h).iso p⟩

lemma six_case (p : pointGroup (half Γ) = C 6) (a : Frame Γ .hex 6 κ x) :
    InRow Γ 6 := by
  have m : Cong .hex x 0 := by rw [Cong,sub_zero]; exact six a.necessary.1
  exact ⟨.p6m,rfl,(a.adjust m).iso p⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Reduce
