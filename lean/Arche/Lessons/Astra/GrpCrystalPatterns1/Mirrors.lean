import Arche.Lessons.Astra.GrpCrystalPatterns1.Higher
import Arche.Lessons.Astra.GrpCrystalPatterns1.Twos
import Arche.Lessons.Astra.GrpCrystalPatterns1.Threes
import Arche.Lessons.Astra.GrpCrystalPatterns1.Fours

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Mirrors
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Rows Lattices

theorem distinct {r s : Row} (h : Iso r.group s.group) : r = s := by
  have e : r.n = s.n := by
    obtain ⟨φ⟩ := h
    have d := card_eq (row_crystal r) (row_crystal s) φ
    rw [(row_point r).2.2,(row_point s).2.2] at d
    omega
  cases r <;> cases s <;> try first | rfl | (exfalso; revert e; decide)
  case pmm.pmg => exact False.elim (Twos.pmm_pmg h)
  case pmg.pmm => exact False.elim (Twos.pmm_pmg (iso_symm h))
  case pmm.pgg => exact False.elim (Twos.pmm_pgg h)
  case pgg.pmm => exact False.elim (Twos.pmm_pgg (iso_symm h))
  case pmg.pgg => exact False.elim (Twos.pmg_pgg h)
  case pgg.pmg => exact False.elim (Twos.pmg_pgg (iso_symm h))
  case pmm.cmm => exact False.elim (Twos.sep_centred (kappa_zero .twoSq) h)
  case cmm.pmm => exact False.elim (Twos.sep_centred (kappa_zero .twoSq) (iso_symm h))
  case pmg.cmm => exact False.elim (Twos.sep_centred pmg_data h)
  case cmm.pmg => exact False.elim (Twos.sep_centred pmg_data (iso_symm h))
  case pgg.cmm => exact False.elim (Twos.sep_centred pgg_data h)
  case cmm.pgg => exact False.elim (Twos.sep_centred pgg_data (iso_symm h))
  case p31m.p3m1 => exact False.elim (Threes.sep h)
  case p3m1.p31m => exact False.elim (Threes.sep (iso_symm h))
  case p4m.p4g => exact False.elim (Fours.sep h)
  case p4g.p4m => exact False.elim (Fours.sep (iso_symm h))

/-- The nine rows, including their lattices, and classification up to
abstract group isomorphism, with the point group at the indicated order. -/
theorem certificate :
    (∀ Γ : Group2, IsCrystallographic Γ → Mixed Γ →
      (∃ n : ℕ, (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) ∧ PointData Γ n) ∧
        ∃! r : Row, Iso Γ r.group) ∧
    (∀ r : Row, IsCrystallographic r.group ∧ Mixed r.group ∧
      lattice r.group = L r.grid ∧ PointData r.group r.n) := by
  refine ⟨fun Γ h m => ⟨Point.mixed h m,?_⟩,fun r =>
    ⟨row_crystal r,row_mixed r,row_lattice r,row_point r⟩⟩
  obtain ⟨r,_,e⟩ := Higher.classify h m
  exact ⟨r,e,fun s w => distinct (iso_trans (iso_symm w) e)⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Mirrors
