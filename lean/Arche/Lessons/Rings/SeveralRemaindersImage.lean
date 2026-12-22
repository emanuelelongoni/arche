import Mathlib

namespace Arche.Rings.SeveralRemaindersImage
open Ideal.Quotient (mk)

variable {R : Type*} [Ring R] (I J : Ideal R) (r s : R)

def solves (x : R) := x - r ∈ I ∧ x - s ∈ J

-- Step 1 (necessary). Insert x between r and s.
theorem necessary {x : R} (h : solves I J r s x) : r - s ∈ I ⊔ J :=
  Submodule.mem_sup.mpr ⟨-(x-r), I.neg_mem h.1, x-s, h.2, by abel⟩

-- Step 2 (construct). Read x from the splitting.
theorem construct (i j : R) (hi : i ∈ I) (hj : j ∈ J) (e : r-s = i+j) :
    r-i = s+j ∧ solves I J r s (r-i) := by
  have eq : r-i = s+j := by calc
    r-i = s+(r-s)-i := by abel
    _ = s+j := by rw [e]; abel
  refine ⟨eq, ?_, ?_⟩
  · rw [show r-i-r = -i by abel]
    exact I.neg_mem hi
  · rw [eq, add_sub_cancel_left]
    exact hj

theorem existsSolution : (∃ x, solves I J r s x) ↔ r-s ∈ I ⊔ J := by
  constructor
  · rintro ⟨x,h⟩
    exact necessary I J r s h
  · intro h
    obtain ⟨i,hi,j,hj,e⟩ := Submodule.mem_sup.mp h
    exact ⟨_, (construct I J r s i j hi hj e.symm).2⟩

-- Step 3 (all-solutions). Subtract or add the two known offsets.
theorem allSolutions (y x : R) (h : solves I J r s y) :
    solves I J r s x ↔ x-y ∈ I ⊓ J := by
  constructor
  · intro hx
    exact ⟨by simpa using I.sub_mem hx.1 h.1, by simpa using J.sub_mem hx.2 h.2⟩
  · intro hx
    exact ⟨by simpa using I.add_mem hx.1 h.1, by simpa using J.add_mem hx.2 h.2⟩

variable [I.IsTwoSided] [J.IsTwoSided]

-- Step 4 (image). Translate to classes. The pointwise iff handles arbitrary
-- representatives, and the set equality uses x itself for both lifts on the left.
theorem image :
    ((∃ x, solves I J r s x) ↔ r-s ∈ I ⊔ J) ∧
    (∀ i j, i ∈ I → j ∈ J → r-s = i+j → r-i = s+j ∧ solves I J r s (r-i)) ∧
    (∀ y x, solves I J r s y → (solves I J r s x ↔ x-y ∈ I ⊓ J)) ∧
    ((mk I r, mk J s) ∈ Set.range ((mk I).prod (mk J)) ↔ r-s ∈ I ⊔ J) ∧
    Set.range ((mk I).prod (mk J)) =
      {p | ∃ a b : R, a-b ∈ I ⊔ J ∧ p = (mk I a, mk J b)} := by
  have pair (a b : R) :
      (mk I a, mk J b) ∈ Set.range ((mk I).prod (mk J)) ↔ a-b ∈ I ⊔ J := by
    change (∃ x, (mk I x, mk J x) = (mk I a, mk J b)) ↔ _
    simp only [Prod.mk.injEq, Ideal.Quotient.eq]
    exact existsSolution I J a b
  refine ⟨existsSolution I J r s, construct I J r s, allSolutions I J r s, pair r s, ?_⟩
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,x,by simp,rfl⟩
  · rintro ⟨a,b,h,rfl⟩
    exact (pair a b).mpr h

#print axioms image
end Arche.Rings.SeveralRemaindersImage
