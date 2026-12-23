import Mathlib

namespace Arche.Lessons.Complexity.TwoSat

open Relation
variable {V : Type}
abbrev Lit (V : Type) := V × Bool
def neg (a : Lit V) : Lit V := (a.1, !a.2)
@[simp] lemma nn (a : Lit V) : neg (neg a) = a := by simp [neg]

variable (F : Lit V → Lit V → Prop)
def edge (a b : Lit V) := F (neg a) b ∨ F b (neg a)
abbrev path := ReflTransGen (edge F)

lemma reversePath {a b : Lit V} (h : path F a b) : path F (neg b) (neg a) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head (by simp [edge] at e ⊢; exact e.symm) ih

def valid (S : Lit V → Prop) :=
  (∀ a, S a → ¬ S (neg a)) ∧ ∀ a b, S a → path F a b → S b

lemma extend (S : Lit V → Prop) (hs : valid F S) (a : Lit V)
    (fresh : ¬ S (neg a)) (safe : ¬ path F a (neg a)) :
    valid F (fun b => S b ∨ path F a b) := by
  constructor
  · intro b hb hc
    rcases hb with old | new <;> rcases hc with old' | new'
    · exact hs.1 b old old'
    · exact fresh (hs.2 b _ old (by simpa using reversePath F new'))
    · exact fresh (hs.2 _ _ old' (reversePath F new))
    · exact safe (new.trans (by simpa using reversePath F new'))
  · rintro b c (old | new) p
    · exact Or.inl (hs.2 b c old p)
    · exact Or.inr (new.trans p)

lemma fill (ok : ∀ a, ¬ (path F a (neg a) ∧ path F (neg a) a))
    (xs : Finset V) : ∃ S, valid F S ∧ ∀ x ∈ xs, S (x,true) ∨ S (x,false) := by
  classical
  induction xs using Finset.induction_on with
  | empty => exact ⟨fun _ => False, by simp [valid]⟩
  | @insert x xs _ ih =>
    obtain ⟨S, hs, cov⟩ := ih
    by_cases h : S (x,true) ∨ S (x,false)
    · exact ⟨S, hs, by simpa using And.intro h cov⟩
    have pick : ∃ b, ¬ path F (x,b) (neg (x,b)) := by
      by_contra! bad
      exact ok (x,true) ⟨bad true, bad false⟩
    obtain ⟨b, hb⟩ := pick
    refine ⟨_, extend F S hs (x,b) ?_ hb, ?_⟩
    · cases b
      · exact fun t => h (.inl t)
      · exact fun t => h (.inr t)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · cases b
      · exact .inr (.inr .refl)
      · exact .inl (.inr .refl)
    · exact (cov y hy).imp Or.inl Or.inl

def holds (v : V → Bool) (a : Lit V) := v a.1 = a.2
@[simp] lemma flip (v : V → Bool) (a : Lit V) : holds v (neg a) ↔ ¬ holds v a := by
  unfold holds neg
  dsimp only
  cases v a.1 <;> cases a.2 <;> decide

/-- x.logic.complexity.two-sat.solution. Unit clauses are doubled. -/
theorem criterion [Fintype V] :
    (∃ v, ∀ a b, F a b → holds v a ∨ holds v b) ↔
    ∀ a, ¬ (path F a (neg a) ∧ path F (neg a) a) := by
  classical
  constructor
  · rintro ⟨v,h⟩
    have propagate : ∀ a b, path F a b → holds v a → holds v b := by
      intro a b p ha
      induction p with
      | refl => exact ha
      | tail _ e ih =>
        rcases e with e | e
        · exact (h _ _ e).resolve_left (by simp [ih])
        · exact (h _ _ e).resolve_right (by simp [ih])
    rintro a ⟨p,q⟩
    have u := propagate _ _ p
    have w := propagate _ _ q
    simp only [flip] at u w
    tauto
  · intro ok
    obtain ⟨S,hs,cov⟩ := fill F ok Finset.univ
    let v := fun x => decide (S (x,true))
    have eq : ∀ a, holds v a ↔ S a := by
      rintro ⟨x,_ | _⟩
      · have c := cov x (Finset.mem_univ _)
        have d : S (x,true) → ¬ S (x,false) := hs.1 _
        simp [holds,v]
        tauto
      · simp [holds,v]
    refine ⟨v, fun a b hab => ?_⟩
    by_cases ha : holds v a
    · exact .inl ha
    exact .inr ((eq b).mpr (hs.2 (neg a) b ((eq _).mp (by simpa using ha))
      (.single (.inl (by simpa using hab)))))

end Arche.Lessons.Complexity.TwoSat
