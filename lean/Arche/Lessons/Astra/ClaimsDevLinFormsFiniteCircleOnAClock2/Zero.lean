import Arche.Lessons.Forms.Conics

namespace Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock2.Zero
open Forms.Conics

variable {s : ℕ} [hs : Fact s.Prime]

def count (c : ZMod s) : ℕ := Fintype.card (Points 1 1 c)

lemma casesCount' (odd : s ≠ 2) (c : ZMod s) (hc : c ≠ 0) :
    (IsSquare (-1 : ZMod s) → count c = s-1) ∧
    (¬IsSquare (-1 : ZMod s) → count c = s+1) := by
  have h : ringChar (ZMod s) ≠ 2 := by rw [ringChar.eq (ZMod s) s]; exact odd
  simpa [count,ZMod.card] using characters h one_ne_zero one_ne_zero hc

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem zero_directions :
    (s ≠ 2 → count (1 : ZMod s) = s-1 →
      IsSquare (-1 : ZMod s) ∧
      (∃ x y : ZMod s, (x,y) ≠ (0,0) ∧ x^2 + y^2 = 0) ∧
      (s ≠ 3 → count (3 : ZMod s) = s-1)) ∧
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ count (1 : ZMod 5) = 5-1 ∧ 5 % 8 ≠ 1 := by
  constructor
  · intro odd h
    have sq : IsSquare (-1 : ZMod s) := by
      by_contra hn
      have := (casesCount' odd 1 one_ne_zero).2 hn
      omega
    refine ⟨sq,?_,fun h3 => (casesCount' odd 3 ?_).1 sq⟩
    · obtain ⟨m,hm⟩ := sq
      exact ⟨1,m,by simp,by rw [one_pow,pow_two,← hm,add_neg_cancel]⟩
    · intro hz
      have hd : s ∣ 3 := (ZMod.natCast_eq_zero_iff 3 s).mp (by simpa using hz)
      exact h3 ((Nat.prime_dvd_prime_iff_eq hs.out (by decide : Nat.Prime 3)).mp hd)
  · exact ⟨by decide,by decide,(casesCount' (s := 5) (by decide) 1 one_ne_zero).1
      ⟨2,by decide⟩,by decide⟩

end Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock2.Zero
