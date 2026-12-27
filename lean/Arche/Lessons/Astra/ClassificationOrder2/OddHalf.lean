import Arche.Lessons.Astra.ClassificationOrder2.Table
import Arche.Lessons.Catalogue.Sylow.SharedS04
namespace Arche.Lessons.Astra.ClassificationOrder2.OddHalf
open Table Arche.Lessons.Catalogue.Sylow

theorem classifyBySign {G : Type*} [Group G] (hg : Nat.card G = 30) : Conclusion G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨K,n,_,hk,_,uniq,_⟩ := Regular.regular (m := 15) hg (by decide)
  exact classify hg K hk (SharedS04.cyclicFifteen hk) n uniq

end Arche.Lessons.Astra.ClassificationOrder2.OddHalf
