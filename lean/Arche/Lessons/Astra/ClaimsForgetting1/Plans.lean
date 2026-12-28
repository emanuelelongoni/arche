import Mathlib
namespace Arche.Lessons.Astra.ClaimsForgetting1.Plans
open LowerSet
noncomputable section
variable {J K : Type*} [PartialOrder J] [PartialOrder K]
#check exists_covBy_le_of_gt
#check CovBy.eq_of_le_of_lt
#check CovBy.eq_of_lt_of_le
#check SupIrred
#check LowerSet.Iic_le
#check LowerSet.mem_Iic_iff
#check LowerSet.Iic_le_Iic
#check Set.Finite.exists_minimal
#check BoundedLatticeHom.mk
#check BoundedLatticeHom.ext
#check OrderHom.ext
#check Equiv.toOrderIso
#check isMin_iff_eq_bot
#check sup_lt_iff
variable [Finite J]
#synth Finite (LowerSet J)
#synth IsStronglyCoatomic (LowerSet J)
