import Arche

open Arche.Loops
namespace Arche.LoopChecks
universe u

theorem wedgeUniversal (vk : PointedVanKampen.{u}) (H : Type u) [Group H]
    (f g : Multiplicative ℤ →* H) :
    ∃! h : FundamentalGroup W station →* H,
      h.comp leftLap = f ∧ h.comp rightLap = g :=
  wedge vk H f g

#print axioms Arche.LoopChecks.wedgeUniversal
end Arche.LoopChecks

namespace Arche.LoopChecks
theorem fourMaps (d : FundamentalGroup both centre)
    (a : FundamentalGroup low ⟨mid, centre.property.1⟩)
    (b : FundamentalGroup high ⟨mid, centre.property.2⟩) :
    lower.turns (inc Set.inter_subset_left centre d) = shared.turns d ∧
    upper.turns (inc Set.inter_subset_right centre d) = shared.turns d ∧
    cylinder.turns (into low ⟨mid, centre.property.1⟩ a) = lower.turns a ∧
    cylinder.turns (into high ⟨mid, centre.property.2⟩ b) = upper.turns b :=
  bandMaps d a b

local instance : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩

theorem twoTrips : AddCircle.windingNumber (x := p.val)
    (.of (.mk ((firstTrip.map continuous_subtypeVal).trans
      (secondTrip.map continuous_subtypeVal)))) = 1 :=
  journey
#print axioms Arche.LoopChecks.fourMaps
#print axioms Arche.LoopChecks.twoTrips
end Arche.LoopChecks

namespace Arche.LoopChecks
theorem overlap (d : FundamentalGroup wD dw) :
    d = 1 ∧ leftModel.turns (inc Set.inter_subset_left dw d) = 1 ∧
      rightModel.turns (inc Set.inter_subset_right dw d) = 1 :=
  wedgeMaps d

theorem badScore :
    (∃ d : FundamentalGroup both centre, shared.turns d = lap ∧
      lower.turns (inc Set.inter_subset_left centre d) = lap ∧
      upper.turns (inc Set.inter_subset_right centre d) = lap) ∧
    ¬ ∃ h : Z →* Z, h.comp (MonoidHom.id Z) = MonoidHom.id Z ∧
      h.comp (MonoidHom.id Z) = 1 :=
  conflict

theorem noUniqueness : IsOpen west ∧ IsOpen east ∧ west ∪ east = Set.univ ∧
    PathConnectedSpace west ∧ PathConnectedSpace east ∧ ¬ PreconnectedSpace stops ∧
    (1 : FundamentalGroup west pU →* Z).comp (inc Set.inter_subset_left p) =
      (1 : FundamentalGroup east pV →* Z).comp (inc Set.inter_subset_right p) ∧
    ¬ Extends (into west pU) (into east pV) (1 : FundamentalGroup west pU →* Z)
      (1 : FundamentalGroup east pV →* Z) :=
  fails

#print axioms Arche.LoopChecks.overlap
#print axioms Arche.Loops.square
#print axioms Arche.Loops.score
#print axioms Arche.Loops.bands
#print axioms Arche.Loops.identify
#print axioms Arche.LoopChecks.badScore
#print axioms Arche.Loops.cutMaps
#print axioms Arche.Loops.prediction
#print axioms Arche.LoopChecks.noUniqueness
end Arche.LoopChecks
