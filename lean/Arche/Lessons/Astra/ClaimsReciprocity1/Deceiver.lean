import Arche.Lessons.Reciprocity.LocalGlobal

namespace Arche.Lessons.Astra.ClaimsReciprocity1.Deceiver

open Arche.Lessons.Reciprocity.LocalGlobal

theorem certificate (a : ℤ) :
    ((∀ p : ℕ, p.Prime → IsSquare (a : ZMod p)) → IsSquare a) ∧
    (¬ IsSquare a → ∃ n : ℕ, 0 < n ∧ Odd n ∧ a.gcd n = 1 ∧ jacobiSym a n = -1) := by
  constructor
  · intro h
    by_contra ha
    obtain ⟨p,hp,_,hn⟩ := obstruction ha ∅
    exact hn (h p hp)
  · intro ha
    obtain ⟨p,hp,h2,hn⟩ := obstruction ha {2}
    let _ : Fact p.Prime := ⟨hp⟩
    have hs : jacobiSym a p = -1 := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hn
    refine ⟨p, hp.pos, hp.odd_of_ne_two (by simpa using h2), ?_, hs⟩
    by_contra hg
    have hz : jacobiSym a p = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr hg
    omega

end Arche.Lessons.Astra.ClaimsReciprocity1.Deceiver
