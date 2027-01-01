import Arche.Lessons.Astra.GrpCrystalPatterns1.Catalogue
import Arche.Lessons.Astra.GrpCrystalPatterns1.Corners

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Lists
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Bundles Point Rows Negative Flip Peaks Lattices Residues Catalogue
open Arche.Lessons.Astra.GrpCrystalPatterns1.Distribution

/-- Fixed maximal classes for the half-lattice, thirds, quarters and sixths. -/
lemma top_count (r : Row) : (Classes r.group r.n True).ncard = (RowCorners r).count r.n := by
  cases r
  · exact Corners.all_at (kappa_zero .twoSq) (fun _ => Corners.sq_fixed)
  · exact Corners.no_shift pmg_data half_not_sq (fun _ => Corners.sq_fixed)
  · exact Corners.no_shift pgg_data c_not_sq (fun _ => Corners.sq_fixed)
  · exact Corners.cmm
  · have e : Admissible .hex 3 τ 0 := data .p3m1
    exact Corners.all_at e (fun _ => Corners.third_fixed)
  · exact Corners.p31m
  · exact Corners.all_at (kappa_zero .four) (fun _ => Corners.fourth_fixed)
  · exact Corners.no_shift p4g_data c_not_sq (fun _ => Corners.fourth_fixed)
  · apply Corners.all_at (kappa_zero .six)
    intro z p
    have w := six p
    exact sub_mem (kappa_mem _ z w) w

lemma check_counts (r : Row) (j : ℕ) :
    (orders r.n).count j = 2 * (RowFree r).count j + (RowCorners r).count j ∧
    (j ≠ r.n → (orders r.n).count j ≤ 1) := by
  cases r <;>
    simp [orders,Row.n,RowFree,RowCorners,List.count_cons] <;> split_ifs <;> omega

/-- Lower orders in the fourth and sixth rows each have just one direct orbit,
so the involution must fix it. -/
theorem mixed (r : Row) (j : ℕ) :
    (Classes r.group j False).ncard = (RowFree r).count j ∧
    (Classes r.group j True).ncard = (RowCorners r).count j := by
  have q : Reverses r.group (mirrorLift r.reflect r.offset) := reversed (data r)
  have e := counts (row_crystal r) q j
  rw [direct_orders (row_crystal r) (row_point r).1 (data r).fits.pos j] at e
  obtain ⟨v,u⟩ := check_counts r j
  by_cases a : j = r.n
  · subst j
    have t := top_count r
    omega
  · have p := u a
    omega

end Arche.Lessons.Astra.GrpCrystalPatterns1.Lists
