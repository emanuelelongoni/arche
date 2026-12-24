import Mathlib
namespace Arche.Lessons.Voting.ArrowPivotal
open Finset
open scoped Classical
variable {N X : Type}

structure Pref (X : Type) where
  r : X → X → Prop
  asym : ∀ {a b}, r a b → ¬ r b a
  total : ∀ {a b}, a ≠ b → r a b ∨ r b a
  chain : ∀ {a b c}, r a b → r b c → r a c

lemma Pref.ne (p : Pref X) {a b} (h : p.r a b) : a ≠ b := by
  rintro rfl
  exact p.asym h h

noncomputable def standard [Fintype X] : Pref X where
  r a b := Fintype.equivFin X a < Fintype.equivFin X b
  asym := fun h => not_lt_of_ge h.le
  total := fun h => lt_or_gt_of_ne (fun e => h ((Fintype.equivFin X).injective e))
  chain := fun h k => lt_trans h k

def liftSet (p : Pref X) (s : Set X) : Pref X where
  r a b := (a ∈ s ∧ b ∉ s) ∨ ((a ∈ s ↔ b ∈ s) ∧ p.r a b)
  asym := by
    intro a b
    have := @p.asym a b
    tauto
  total := by
    intro a b h
    have := p.total h
    tauto
  chain := by
    intro a b c
    have := @p.chain a b c
    tauto

abbrev Profile (N X : Type) := N → Pref X
abbrev Rule (N X : Type) := Profile N X → Pref X
def Pareto (F : Rule N X) :=
  ∀ (P : Profile N X) a b, (∀ i, (P i).r a b) → (F P).r a b
def IIA (F : Rule N X) :=
  ∀ (P Q : Profile N X) a b, (∀ i, (P i).r a b ↔ (Q i).r a b) →
    ((F P).r a b ↔ (F Q).r a b)
def Controls (F : Rule N X) (d : N) (a b : X) :=
  ∀ P : Profile N X, (P d).r a b → (F P).r a b

def Three (X : Type) := ∃ a b c : X, a ≠ b ∧ b ≠ c ∧ a ≠ c
lemma third (h : Three X) (x y : X) : ∃ z, z ≠ x ∧ z ≠ y := by
  obtain ⟨a,b,c,ab,bc,ac⟩ := h
  by_cases ax : a = x ∨ a = y
  · by_cases bx : b = x ∨ b = y
    · exact ⟨c, by grind, by grind⟩
    · exact ⟨b, by tauto, by tauto⟩
  · exact ⟨a, by tauto, by tauto⟩

def endAt (b : X) (up : Prop) (p : Pref X) :=
  liftSet p {x | if up then x = b else x ≠ b}

lemma above {b x : X} (h : x ≠ b) (u : Prop) (p : Pref X) :
    (endAt b u p).r b x ↔ u := by
  by_cases hu : u <;> simp [endAt,liftSet,hu,h]
lemma below {b x : X} (h : x ≠ b) (u : Prop) (p : Pref X) :
    (endAt b u p).r x b ↔ ¬u := by
  by_cases hu : u <;> simp [endAt,liftSet,hu,h]
lemma same {a b c : X} (h : a ≠ b) (k : c ≠ b) (u : Prop) (p : Pref X) :
    (endAt b u p).r a c ↔ p.r a c := by
  by_cases hu : u <;> simp [endAt,liftSet,hu,h,k]

variable [Fintype N] [Fintype X]
noncomputable def stage (b : X) (s : Finset N) : Profile N X :=
  fun i => endAt b (i ∈ s) standard

def Top (p : Pref X) (b : X) := ∀ x, x ≠ b → p.r b x
def Bottom (p : Pref X) (b : X) := ∀ x, x ≠ b → p.r x b

variable (F : Rule N X) (un : Pareto F) (ind : IIA F)
include un ind

omit [Fintype N] [Fintype X] in
lemma extreme (b : X) (P : Profile N X) (ends : ∀ i, Top (P i) b ∨ Bottom (P i) b) :
    Top (F P) b ∨ Bottom (F P) b := by
  by_contra! h
  unfold Top Bottom at h
  push Not at h
  obtain ⟨⟨a,ab,ha⟩,⟨c,cb,hc⟩⟩ := h
  have A := ((F P).total ab).resolve_right ha
  have C := ((F P).total cb).resolve_left hc
  have ac := (F P).ne ((F P).chain A C)
  -- Put the old predecessors of a, except c, ahead of c, then a.
  let Q : Profile N X := fun i =>
    liftSet (liftSet (P i) {c}) {x | (P i).r x a ∧ x ≠ c}
  have A' := (ind P Q a b (by
    intro i
    have aa : ¬ (P i).r a a := fun e => (P i).asym e e
    rcases ends i with t|t
    · simp [Q,liftSet,aa,t a ab,(P i).asym (t a ab),cb.symm]
    · simp [Q,liftSet,aa,t a ab,(P i).asym (t a ab),ac,cb.symm])).mp A
  have C' := (ind P Q b c (by
    intro i
    rcases ends i with t|t
    · simp [Q,liftSet,t a ab,t c cb,cb.symm]
    · simp [Q,liftSet,(P i).asym (t a ab),(P i).asym (t c cb),cb.symm])).mp C
  have ca := un Q c a (by
    intro i
    have aa : ¬ (P i).r a a := fun e => (P i).asym e e
    simp [Q,liftSet,aa,ac])
  exact (F Q).asym ca ((F Q).chain A' C')

lemma jump (h : Three X) (b : X) :
    ∃ (s : Finset N) (d : N), d ∉ s ∧ Bottom (F (stage b s)) b ∧
      Top (F (stage b (insert d s))) b := by
  suffices ∀ t : Finset N, Top (F (stage b t)) b →
      ∃ (s : Finset N) (d : N), d ∉ s ∧ Bottom (F (stage b s)) b ∧
        Top (F (stage b (insert d s))) b by
    apply this univ
    intro x hx
    apply un
    intro i
    exact (above hx _ _).mpr (mem_univ i)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro top
    obtain ⟨x,hx,_⟩ := third h b b
    exact False.elim ((F _).asym (top x hx)
      (un _ x b fun i => (below hx _ _).mpr (notMem_empty i)))
  | @insert d s hd ih =>
    intro top
    have ends (i) : Top (stage b s i) b ∨ Bottom (stage b s i) b := by
      by_cases hi : i ∈ s
      · exact .inl fun _ hx => (above hx _ _).mpr hi
      · exact .inr fun _ hx => (below hx _ _).mpr hi
    rcases extreme F un ind b (stage b s) ends with ht|hb
    · exact ih ht
    · exact ⟨s,d,hd,hb,top⟩

lemma pivot (h : Three X) (b : X) :
    ∃ (s : Finset N) (d : N), Bottom (F (stage b s)) b ∧
      Top (F (stage b (insert d s))) b ∧
      ∀ a c, a ≠ b → c ≠ b → Controls F d a c := by
  obtain ⟨s,d,hd,bot,top⟩ := jump F un ind h b
  refine ⟨s,d,bot,top,?_⟩
  intro a c ab cb P hp
  have ac := (P d).ne hp
  let Q : Profile N X := fun i =>
    if i = d then liftSet (liftSet (P i) {a}) {a,b} else endAt b (i ∈ s) (P i)
  have A := (ind (stage b s) Q a b (by
    intro i
    unfold stage Q
    rw [below ab]
    split
    · subst i; simp [liftSet, ab.symm, hd]
    · rw [below ab])).mp (bot a ab)
  have C := (ind (stage b (insert d s)) Q b c (by
    intro i
    unfold stage Q
    rw [above cb]
    split
    · subst i; simp [liftSet, cb, ac.symm]
    · rename_i hi; rw [above cb]; simp [hi])).mp (top c cb)
  apply (ind Q P a c ?_).mp ((F Q).chain A C)
  intro i
  unfold Q
  split
  · subst i; simp [liftSet, hp, ac.symm, cb]
  · rw [same ab cb]

/-- comb.choices.arrow.proof-by-a-pivotal-voter -/
theorem arrow (h : Three X) : ∃ d : N, ∀ a b, Controls F d a b := by
  obtain ⟨b,_,_,_⟩ := id h
  obtain ⟨s,d,bot,top,off⟩ := pivot F un ind h b
  have both (a : X) (ab : a ≠ b) : Controls F d a b ∧ Controls F d b a := by
    obtain ⟨c,ca,cb⟩ := third h a b
    obtain ⟨_,e,_,_,other⟩ := pivot F un ind h c
    have ed : e = d := by
      by_contra ne
      rcases (stage b s e).total ab with u|u
      · have eq : stage b s e = stage b (insert d s) e := by simp [stage,ne]
        rw [eq] at u
        exact (F _).asym (top a ab) (other a b ca.symm cb.symm _ u)
      · exact (F _).asym (bot a ab) (other b a cb.symm ca.symm _ u)
    subst e
    exact ⟨other a b ca.symm cb.symm, other b a cb.symm ca.symm⟩
  refine ⟨d, ?_⟩
  intro x y P hp
  have xy := (P d).ne hp
  by_cases hx : x = b
  · subst x; exact (both y xy.symm).2 P hp
  by_cases hy : y = b
  · subst y; exact (both x xy).1 P hp
  exact off x y hx hy P hp
end Arche.Lessons.Voting.ArrowPivotal
