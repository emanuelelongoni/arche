import Arche.Lessons.Induction.Support

noncomputable section
open Representation Module Finset
open Arche.Lessons.Induction.Support
namespace Arche.Lessons.Astra.ClaimsCharacters1.Methane

abbrev G := Equiv.Perm (Fin 4)
def fixed (g : G) := (univ.filter fun i => g i = i).card
def std (g : G) : ℤ := fixed g - (1 : ℤ)
def parity (g : G) : ℤ := Equiv.Perm.sign g
def vib (g : G) : ℤ := (fixed g + (1:ℤ)) * std g - std g - parity g * std g
def two (g : G) : ℤ := vib g - 1 - std g - std g

set_option maxHeartbeats 1000000 in
lemma tally : (∑ g : G, std g * std g⁻¹) = 24 ∧ (∑ g : G, two g * two g⁻¹) = 24 := by
  decide +kernel

#check Representation.char_prod
#check Representation.prod
#check Representation.char_tprod
#check Equiv.Perm.card
#check pr_char
#check Representation.IntertwiningMap.comp
#check Module.End.card_spectrum_le_finrank
#check Module.End.hasEigenvalue_iff_mem_spectrum
#check Representation.Subrepresentation.subtype
#check Representation.Subrepresentation.toRepresentation
#check Representation.IntertwiningMap.isIntertwining
#check Representation.IntertwiningMap.ext
#check Representation.IntertwiningMap.comp_apply
#check Representation.IntertwiningMap.compLinear
#check Equiv.Perm.swap_apply_def
#check Equiv.Perm.sign_apply
#check irr_of_norm
#check Fintype.sum_subtype
#check Fintype.card_subtype
#check Equiv.Perm.sum_comp

