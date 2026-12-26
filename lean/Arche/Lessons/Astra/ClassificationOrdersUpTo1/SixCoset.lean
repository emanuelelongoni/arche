import Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixShared
namespace Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixCoset
open SixShared Subgroup Equiv.Perm
#check two_dvd_card_supportFinset
#check Subgroup.normalCore_le
#check Subgroup.normalCore_normal
#check Subgroup.card_lt_of_lt
#check Subgroup.isMulCommutative_closure
#check Equiv.permCongrHom
#check Equiv.permCongr
#check Equiv.permCongr_hom
#check Equiv.permCongrHom
#check Finite.equivFinOfCardEq
#check Finite.card_eq
#check Subgroup.card_le_of_le
#check Subgroup.card_lt_card
#check MonoidHom.ker_eq_bot_iff
set_option maxHeartbeats 600000 in
lemma permcheck : ∀ a b : S, a ^ 3 = 1 → a ≠ 1 → b ≠ 1 → b ≠ a → b ≠ a^2 →
    b^2 = 1 ∧ b*a*b⁻¹ = a⁻¹ := by decide

end Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixCoset
