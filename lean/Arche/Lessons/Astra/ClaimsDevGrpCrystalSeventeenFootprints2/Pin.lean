import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Nets
import Arche.Lessons.Astra.GrpCrystalPatterns1.Rows
import Arche.Lessons.Astra.GrpCrystalPatterns1.Residues

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Pin
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Shared
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations
open scoped ComplexConjugate Classical
open Complex (I I_mul_I I_ne_zero)
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Next.N11Centres TurningHalf

open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

variable {Γ : Group2} {z : ℂ}

def squareGroup (Γ : Group2) := (lattice Γ : Set ℂ) = net 1 1 ∧ ρ 4 ∈ Γ

def sends (Γ : Group2) (z : ℂ) :=
  ∃ g ∈ Γ, dt (lin g) = -1 ∧ g 0 = z

def possible (z : ℂ) :=
  ∃ Γ, IsCrystallographic Γ ∧ squareGroup Γ ∧ sends Γ z

def wholeOrHalf (z : ℂ) := z ∈ net 1 1 ∨ z - c ∈ net 1 1

def centre (Γ : Group2) (z : ℂ) :=
  ∃ g ∈ Γ, lin g = R 4 ∧ g z = z

lemma grid : (L .square : Set ℂ) = net 1 1 := by
  ext z
  change (∃ v, lc 1 I v = z) ↔ _
  have coords (i j : ℤ) : lc 1 I (i,j) = ⟨i*1,j*1⟩ := by
    simpa using Nets.coords 1 1 i j
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩; exact ⟨i,j,coords i j⟩
  · rintro ⟨i,j,rfl⟩; exact ⟨(i,j),coords i j⟩

lemma fromPin (h : squareGroup Γ) (s : sends Γ z) : centre Γ z := by
  obtain ⟨g,m,d,rfl⟩ := s
  refine ⟨(g * ρ 4 * g⁻¹)⁻¹,Γ.inv_mem (Γ.mul_mem (Γ.mul_mem m h.2) (Γ.inv_mem m)),?_,?_⟩
  · rw [map_inv,map_mul,map_mul,map_inv,lin_ρ,Negative.conjugate d (R_sign _),inv_inv]
  · have e : (g * ρ 4 * g⁻¹) (g 0) = g 0 := by
      change g (ρ 4 (g.symm (g 0))) = g 0
      rw [g.symm_apply_apply,ρ_zero]
    exact (g * ρ 4 * g⁻¹).symm_apply_eq.mpr e.symm

lemma peak_iff (h : squareGroup Γ) : centre Γ z ↔ Peak .square 4 z := by
  have latt : lattice Γ = L .square := SetLike.coe_injective (h.1.trans grid.symm)
  rw [Peak,← latt,mem_lattice]
  constructor
  · rintro ⟨g,m,e,s⟩
    have q : g = tr (z-R 4 z) * ρ 4 := by
      apply motion_ext
      · simp [e]
      · rw [apply_eq g z,e] at s
        simp only [mul_zero',ρ_zero,map_zero,tr_apply,add_zero]
        rw [eq_sub_iff_add_eq,add_comm]; exact s
    rw [q] at m
    simpa using Γ.mul_mem m (Γ.inv_mem h.2)
  · intro m
    refine ⟨_,Γ.mul_mem m h.2,by simp,?_⟩
    change z - R 4 z + R 4 z = z
    abel

lemma toCoords (p : Peak .square 4 z) : wholeOrHalf z := by
  simpa only [Cong,wholeOrHalf,sub_zero,← grid,SetLike.mem_coe] using Residues.four p

lemma model (r : Row) (s : r.grid = .square) (n : r.n = 4) :
    squareGroup r.group ∧ ∀ z, z-r.offset ∈ net 1 1 → sends r.group z := by
  have e : (lattice r.group : Set ℂ) = net 1 1 := by rw [Rows.row_lattice,s,grid]
  refine ⟨⟨e,?_⟩,fun z hz => ?_⟩
  · rw [← n]; exact base_le _ _ _ _ (rot_base _ _)
  · rw [← e] at hz
    refine ⟨tr (z-r.offset) * mirrorLift r.reflect r.offset,
      r.group.mul_mem hz (rev_mem _ _ _ _),?_,?_⟩
    · simpa using (Lattices.data r).neg
    · rw [mul_zero',mirror_zero,lin_tr,tr_apply,add_zero]
      exact sub_add_cancel _ _

lemma p4m : squareGroup Row.p4m.group ∧ ∀ z, z ∈ net 1 1 → sends Row.p4m.group z := by
  simpa only [Row.offset,sub_zero] using model .p4m rfl rfl

lemma p4g : squareGroup Row.p4g.group ∧ ∀ z, z - c ∈ net 1 1 → sends Row.p4g.group z :=
  model .p4g rfl rfl

lemma any_iff : possible z ↔ wholeOrHalf z := by
  constructor
  · rintro ⟨Γ,_,h,s⟩; exact toCoords ((peak_iff h).mp (fromPin h s))
  · rintro (p|p)
    · exact ⟨_,Rows.row_crystal .p4m,p4m.1,p4m.2 _ p⟩
    · exact ⟨_,Rows.row_crystal .p4g,p4g.1,p4g.2 _ p⟩

lemma all_iff (h : squareGroup Γ) : centre Γ z ↔ wholeOrHalf z := by
  rw [peak_iff h]
  refine ⟨toCoords,fun w => ?_⟩
  obtain ⟨Δ,_,k,s⟩ := any_iff.mpr w
  exact (peak_iff k).mp (fromPin k s)
lemma coord (w : possible z) : ∃ n : ℤ, z.re + z.im = n := by
  obtain ⟨Γ,_,h,s⟩ := w
  have p := (peak_iff h).mp (fromPin h s)
  rw [Peak,Shared.R_apply,Lattices.fourth] at p
  have m : z - I*z ∈ net 1 1 := grid ▸ p
  obtain ⟨i,j,e⟩ := m
  exact ⟨i,by simpa using congrArg Complex.re e⟩

theorem certificate :
    (∀ Γ, squareGroup Γ → ∀ z, sends Γ z → centre Γ z) ∧
    (∀ Γ, squareGroup Γ → ∀ z, centre Γ z ↔ wholeOrHalf z) ∧
    (∀ z, possible z ↔ wholeOrHalf z) ∧
    (∀ z ∈ net 1 1, sends Row.p4m.group z) ∧
    (∀ z, z-c ∈ net 1 1 → sends Row.p4g.group z) ∧
    possible ⟨3,-2⟩ ∧ ¬possible ⟨1/2,0⟩ ∧ possible ⟨1/2,3/2⟩ ∧ ¬possible ⟨1/3,1/3⟩ := by
  refine ⟨fun _ h _ s => fromPin h s,fun _ h _ => all_iff h,fun _ => any_iff,
    p4m.2,p4g.2,any_iff.mpr (.inl ⟨3,-2,?_⟩),?_,any_iff.mpr (.inr ⟨0,1,?_⟩),?_⟩
  · apply Complex.ext <;> norm_num
  · intro w
    obtain ⟨n,e⟩ := coord w
    norm_num at e
    have H : 2*n = 1 := by exact_mod_cast (show 2*(n:ℝ) = 1 by linarith)
    omega
  · apply Complex.ext <;> norm_num [c]
  · intro w
    obtain ⟨n,e⟩ := coord w
    norm_num at e
    have H : 3*n = 2 := by exact_mod_cast (show 3*(n:ℝ) = 2 by linarith)
    omega

end
end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Pin
