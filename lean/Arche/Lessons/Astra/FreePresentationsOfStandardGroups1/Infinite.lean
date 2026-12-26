import Arche.Lessons.Astra.ZooPlan1.Line

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Infinite
open Arche.Lessons.Astra.ZooPlan1.Line PresentedGroup
noncomputable section

def rel : Set (FreeGroup Bool) := Set.range fun b => FreeGroup.of b ^ 2
abbrev Q := PresentedGroup rel
def g (b : Bool) : Q := PresentedGroup.of b
lemma sqr (b : Bool) : g b * g b = 1 := by
  have h := one_of_mem (rels := rel) (x := FreeGroup.of b ^ 2) ⟨b,rfl⟩
  rw [map_pow,pow_two] at h
  exact h

def word (l : List Bool) := (l.map g).prod
abbrev Alt (l : List Bool) := l.IsChain (· ≠ ·)
def good (p : Q) := ∃ l, Alt l ∧ word l = p
lemma cons (a : Bool) (l : List Bool) : word (a::l) = g a * word l := by simp [word]
lemma drop {a : Bool} {l : List Bool} (h : Alt (a::l)) : Alt l := by
  cases l
  · exact .nil
  exact (List.isChain_cons_cons.mp h).2
lemma push (a : Bool) (p : Q) (h : good p) : good (g a * p) := by
  obtain ⟨_|⟨b,l⟩,hl,rfl⟩ := h
  · exact ⟨[a],.singleton _,cons _ _⟩
  by_cases e : a = b
  · subst b
    exact ⟨l,drop hl,by rw [cons,←mul_assoc,sqr,one_mul]⟩
  exact ⟨_,List.isChain_cons_cons.mpr ⟨e,hl⟩,cons _ _⟩

lemma reduce (q : Q) : good q := by
  suffices ∀ p : Q, good p → good (q*p) by
    simpa using this 1 ⟨[],.nil,rfl⟩
  induction q using PresentedGroup.induction_on with
  | H w =>
    induction w using FreeGroup.induction_on with
    | one => simp
    | of a => exact push a
    | inv_of a _ =>
      rw [map_inv]
      change ∀ p, good p → good ((g a)⁻¹*p)
      rw [inv_eq_iff_mul_eq_one.mpr (sqr a)]
      exact push a
    | mul x y hx hy =>
      intro p hp
      rw [map_mul,mul_assoc]
      exact hx _ (hy _ hp)

def rep : Q →* I := toGroup (f := fun b => flip (cond b 1 0)) (by
  rintro _ ⟨b,rfl⟩
  rw [map_pow,FreeGroup.lift_apply_of,pow_two,invol])
lemma letter (b : Bool) : rep (g b) = flip (cond b 1 0) := toGroup.of _
def score (f : I) := f 0 + f 1
lemma step (a : Bool) (l : List Bool) :
    score (rep (word (a::l))) = 2 * cond a 1 0 - score (rep (word l)) := by
  rw [cons,map_mul,letter]
  unfold score
  simp only [IsometryEquiv.mul_apply]
  change (cond a 1 0 - _ : ℤ) + (cond a 1 0 - _) = _
  ring
lemma sign (a : Bool) (l : List Bool) (h : Alt (a::l)) :
    if a then 3 ≤ score (rep (word (a::l))) else score (rep (word (a::l))) ≤ -1 := by
  induction l generalizing a with
  | nil =>
    have e : score (rep (word [])) = 1 := by rw [show word [] = 1 from rfl,map_one]; rfl
    rw [step,e]
    cases a <;> decide
  | cons b l ih =>
    obtain ⟨ne,hb⟩ := List.isChain_cons_cons.mp h
    specialize ih b hb
    rw [step]
    cases a <;> cases b <;> simp_all <;> omega
lemma nonempty (a : Bool) (l : List Bool) (h : Alt (a::l)) : rep (word (a::l)) ≠ rep (word []) := by
  intro e
  have u := sign a l h
  rw [e,show word [] = 1 from rfl,map_one,show score 1 = 1 from rfl] at u
  cases a <;> simp at u

lemma unique (l k : List Bool) (h : Alt l) (d : Alt k) (e : rep (word l) = rep (word k)) :
    l = k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => rfl
    | cons b k => exact (nonempty b k d e.symm).elim
  | cons a l ih =>
    cases k with
    | nil => exact (nonempty a l h e).elim
    | cons b k =>
      have u := sign a l h
      have v := sign b k d
      rw [e] at u
      have ab : a = b := by cases a <;> cases b <;> simp at * <;> omega
      subst b
      rw [cons,cons,map_mul,map_mul] at e
      rw [ih k (drop h) (drop d) (mul_left_cancel e)]

