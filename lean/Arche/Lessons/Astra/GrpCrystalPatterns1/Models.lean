import Arche.Lessons.Astra.GrpCrystalPatterns1.Peaks
import Arche.Lessons.Astra.GrpCrystalPatterns1.Catalogue

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Models
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Arche.Lessons.Astra.GrpCrystalPatterns1.Distribution Marks Bundles Point Rows Negative Flip Peaks Lattices Catalogue
open Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

lemma rot_unit : ρ 1 = 1 := motion_ext (by rw [lin_ρ,R_one,map_one]) (ρ_zero _)

lemma mirror_unit : mirrorLift κ 0 = mot σ₀ :=
  motion_ext (by rw [lin_mirror,lin_mot]; rfl) (by rw [mirror_zero,mot_zero])

lemma plain (b : Grid) : Full b 1 κ 0 =
    Subgroup.closure {tr (P b),tr (Q b),mot σ₀} := by
  rw [Full,rot_unit,mirror_unit]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro a m
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact one_mem _
    · exact Subgroup.subset_closure (by simp)
  · apply Subgroup.closure_mono
    intro a m; simp at m ⊢; tauto

lemma pm_eq : pm = Full .square 1 κ 0 := (plain .square).symm
lemma cm_eq : cm = Full .centred 1 κ 0 := (plain .centred).symm

lemma glide : Admissible .square 1 κ (1/2) :=
  ⟨.plain _,κ_sign,kappa_mem _,by simp [Peak],pmg_data.square⟩

lemma pg_eq : pg = Full .square 1 κ (1/2) := by
  have g : mirrorLift κ (1/2) ∈ pg := Subgroup.subset_closure (by simp [mirrorLift,κ])
  apply le_antisymm
  · rw [pg,Subgroup.closure_le]
    intro a m
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases m with rfl|rfl
    · exact base_le .square 1 κ (1/2) (tr_base sqI 1)
    · exact rev_mem .square 1 κ (1/2)
  · rw [Full,rot_unit]
    rw [Subgroup.closure_le]
    intro a m
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases m with rfl|rfl|rfl|rfl
    · have h := pow_mem g 2
      rw [mirrorLift,κ,pg_sq] at h
      simpa [lc_apply,P] using h
    · exact Subgroup.subset_closure (by simp [Q])
    · exact one_mem _
    · exact g

lemma no_centres {b : Grid} {x : ℂ} (e : Admissible b 1 κ x) (j : ℕ) :
    (Classes (Full b 1 κ x) j False).ncard = 0 ∧
    (Classes (Full b 1 κ x) j True).ncard = 0 := by
  have w := counts (full_crystal e) (reversed e) j
  rw [direct_orders (full_crystal e) (full_point e).1 (by decide) j] at w
  simp only [orders,List.count_nil] at w
  omega

end Arche.Lessons.Astra.GrpCrystalPatterns1.Models
