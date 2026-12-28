import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Votes
noncomputable section

abbrev Ballot := Bool × Bool × Bool
def rev (p : Ballot) : Ballot := (!p.1,!p.2.1,!p.2.2)
def Good (f : Ballot → Bool) := Monotone f ∧ ∀ p, f (rev p) = !f p
def rule : Fin 4 → Ballot → Bool
  | 0, (x,_,_) => x
  | 1, (_,y,_) => y
  | 2, (_,_,z) => z
  | 3, (x,y,z) => (x && y) || (x && z) || (y && z)

lemma good (i : Fin 4) : Good (rule i) := by
  unfold Good Monotone
  fin_cases i <;> decide

lemma covers (f : Ballot → Bool) (h : Good f) : ∃ i, rule i = f := by
  have zero : f (false,false,false) = false := by
    have e := h.1 (show ((false,false,false) : Ballot) ≤ (true,true,true) by decide)
    have h' := h.2 (false,false,false)
    simp only [rev,Bool.not_false] at h'
    cases he : f (false,false,false) <;> simp_all
    exact (by decide : ¬ true ≤ false) e
  have opp (a b : Ballot) (le : a ≤ rev b) (yes : f a = true) : f b = false := by
    have e := h.1 le
    rw [h.2,yes] at e
    cases he : f b <;> simp_all
    exact (by decide : ¬ true ≤ false) e
  have one := h.2 (false,false,false)
  have two := h.2 (true,false,false)
  have three := h.2 (false,true,false)
  have four := h.2 (false,false,true)
  simp only [rev,Bool.not_false,Bool.not_true] at one two three four
  by_cases x : f (true,false,false) = true
  · have y := opp _ (false,true,false) (by decide) x
    have z := opp _ (false,false,true) (by decide) x
    refine ⟨0,?_⟩
    funext ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> simp_all [rule]
  by_cases y : f (false,true,false) = true
  · have z := opp _ (false,false,true) (by decide) y
    refine ⟨1,?_⟩
    funext ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> simp_all [rule]
  by_cases z : f (false,false,true) = true
  · refine ⟨2,?_⟩
    funext ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> simp_all [rule]
  refine ⟨3,?_⟩
  funext ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp_all [rule]

theorem certificate : Function.Bijective (fun i => (⟨rule i, good i⟩ : {f // Good f})) := by
  constructor
  · intro i j e
    have h : rule i = rule j := congrArg Subtype.val e
    have x := congrFun h (true,false,false)
    have y := congrFun h (false,true,false)
    have z := congrFun h (false,false,true)
    fin_cases i <;> fin_cases j <;> simp_all [rule]
  rintro ⟨f,h⟩
  obtain ⟨i,e⟩ := covers f h
  exact ⟨i,Subtype.ext e⟩
end
end Arche.Lessons.Astra.ClaimsForgetting1.Votes
