import Mathlib

namespace Arche.Lessons.Astra.ClaimsChoice1.Climb

universe u
variable {X : Type u} {f : Set X → X}

/-- A climb. The relation lives on X but has both endpoints in the carrier,
so predecessor sets can be compared without transporting between subtypes. -/
structure Stage (f : Set X → X) where
  S : Set X
  r : X → X → Prop
  ends : ∀ {x y}, r x y → x ∈ S ∧ y ∈ S
  irr : ∀ x, ¬ r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  tri : ∀ {x y}, x ∈ S → y ∈ S → r x y ∨ x = y ∨ r y x
  first : ∀ P : X → Prop, (∃ x ∈ S, P x) → ∃ x ∈ S, P x ∧ ∀ y, r y x → ¬P y
  name : ∀ x ∈ S, f {y | r y x} = x

def agrees (A B : Stage f) (x : X) := x ∈ B.S ∧ ∀ y, A.r y x ↔ B.r y x

def initial (A B : Stage f) := ∀ x ∈ A.S, agrees A B x

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

/-- At the first discrepancy in A the earlier elements form an initial
segment of B. If B had a next element, the rule would give it the same name. -/
lemma compare (A B : Stage f) : initial A B ∨ initial B A := by
  rcases em (∃ x ∈ A.S, ¬agrees A B x) with diff|same
  · obtain ⟨a,ha,na,pre⟩ := A.first _ diff
    have old (x) (hx : A.r x a) : agrees A B x := by
      rcases em (agrees A B x) with h|h
      · exact h
      exact (pre x hx h).elim
    have exhausted (x) (hx : x ∈ B.S) : A.r x a := by
      rcases em (A.r x a) with h|h
      · exact h
      obtain ⟨b,hb,nb,before⟩ := B.first (fun y => ¬A.r y a) ⟨x,hx,h⟩
      have eq (y) : A.r y a ↔ B.r y b := by
        constructor
        · intro hy
          have hy' := old y hy
          rcases B.tri hy'.1 hb with r|e|r
          · exact r
          · exact (nb (e ▸ hy)).elim
          exact (nb (A.trans ((hy'.2 b).mpr r) hy)).elim
        intro hy
        rcases em (A.r y a) with hy'|hy'
        · exact hy'
        exact (before y hy hy').elim
      have ab := (A.name a ha).symm.trans
        ((congrArg f (Set.ext eq)).trans (B.name b hb))
      subst b
      exact (na ⟨hb,eq⟩).elim
    exact Or.inr fun x hx => ⟨(A.ends (exhausted x hx)).1,
      fun y => ((old x (exhausted x hx)).2 y).symm⟩
  · left
    intro x hx
    rcases em (agrees A B x) with h|h
    · exact h
    exact (same ⟨x,hx,h⟩).elim

def all (f : Set X → X) : Set X := {x | ∃ A : Stage f, x ∈ A.S}

def before (f : Set X → X) (x y : X) : Prop := ∃ A : Stage f, A.r x y

lemma inherited (A : Stage f) {x : X} (hx : x ∈ A.S) (y : X) :
    before f y x ↔ A.r y x := by
  refine ⟨?_,fun h => ⟨A,h⟩⟩
  rintro ⟨B,h⟩
  rcases compare em A B with c|c
  · exact ((c x hx).2 y).mpr h
  exact ((c x (B.ends h).2).2 y).mp h

/-- The union inherits the exact predecessor set at every old point. -/
def unionStage (em : ∀ p : Prop, p ∨ ¬p) (f : Set X → X) : Stage f where
  S := all f
  r := before f
  ends := by
    rintro x y ⟨A,h⟩
    exact ⟨⟨A,(A.ends h).1⟩,A,(A.ends h).2⟩
  irr := by
    rintro x ⟨A,h⟩
    exact A.irr x h
  trans := by
    rintro x y z h ⟨A,k⟩
    exact ⟨A,A.trans ((inherited em A (A.ends k).1 x).mp h) k⟩
  tri := by
    rintro x y ⟨A,hx⟩ ⟨B,hy⟩
    have both : ∃ C : Stage f, x ∈ C.S ∧ y ∈ C.S := by
      rcases compare em A B with h|h
      · exact ⟨B,(h _ hx).1,hy⟩
      exact ⟨A,hx,(h _ hy).1⟩
    obtain ⟨C,i,j⟩ := both
    exact (C.tri i j).imp (fun h => ⟨C,h⟩) (Or.imp_right fun h => ⟨C,h⟩)
  first := by
    rintro P ⟨x,⟨A,hx⟩,px⟩
    obtain ⟨z,hz,pz,minimal⟩ := A.first P ⟨x,hx,px⟩
    exact ⟨z,⟨A,hz⟩,pz,fun y hy => minimal y ((inherited em A hz y).mp hy)⟩
  name := by
    rintro x ⟨A,hx⟩
    exact (congrArg f (Set.ext (inherited em A hx))).trans (A.name x hx)

/-- Appending a fresh name would produce another climb. -/
def append (em : ∀ p : Prop, p ∨ ¬p) (A : Stage f) (z : X) (fresh : z ∉ A.S) (eq : f A.S = z) : Stage f where
  S := {x | x ∈ A.S ∨ x = z}
  r := fun x y => A.r x y ∨ (x ∈ A.S ∧ y = z)
  ends := by
    rintro x y (h|⟨h,e⟩)
    · exact ⟨Or.inl (A.ends h).1,Or.inl (A.ends h).2⟩
    exact ⟨Or.inl h,Or.inr e⟩
  irr := by
    rintro x (h|⟨h,rfl⟩)
    · exact A.irr x h
    exact fresh h
  trans := by
    rintro x y u (h|⟨h,rfl⟩) (k|⟨k,e⟩)
    · exact Or.inl (A.trans h k)
    · exact Or.inr ⟨(A.ends h).1,e⟩
    · exact (fresh (A.ends k).1).elim
    exact (fresh k).elim
  tri := by
    rintro x y (hx|rfl) (hy|rfl)
    · exact (A.tri hx hy).imp Or.inl (Or.imp_right Or.inl)
    · exact Or.inl (Or.inr ⟨hx,rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hy,rfl⟩))
    exact Or.inr (Or.inl rfl)
  first := by
    rintro P ⟨x,hx,px⟩
    rcases em (∃ y ∈ A.S, P y) with h|h
    · obtain ⟨y,hy,py,minimal⟩ := A.first P h
      refine ⟨y,Or.inl hy,py,?_⟩
      rintro u (r|⟨_,e⟩)
      · exact minimal _ r
      exact (fresh (e ▸ hy)).elim
    refine ⟨x,hx,px,?_⟩
    rintro u (r|⟨hu,_⟩) pu
    · exact h ⟨u,(A.ends r).1,pu⟩
    exact h ⟨u,hu,pu⟩
  name := by
    rintro x (hx|rfl)
    · refine (congrArg f (Set.ext ?_)).trans (A.name x hx)
      intro y
      exact ⟨fun h => h.elim id (fun k => (fresh (k.2 ▸ hx)).elim),Or.inl⟩
    refine (congrArg f (Set.ext ?_)).trans eq
    intro y
    exact ⟨fun h => h.elim (fun r => (A.ends r).1) And.left,fun h => Or.inr ⟨h,rfl⟩⟩
