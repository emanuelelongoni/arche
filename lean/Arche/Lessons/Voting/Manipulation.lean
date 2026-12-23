import Mathlib
namespace Arche.Lessons.Voting.Manipulation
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

section
variable [Fintype N] [Fintype X]
noncomputable def stage (b : X) (s : Finset N) : Profile N X :=
  fun i => endAt b (i ∈ s) standard

def Top (p : Pref X) (b : X) := ∀ x, x ≠ b → p.r b x
def Bottom (p : Pref X) (b : X) := ∀ x, x ≠ b → p.r x b

variable (F : Rule N X) (un : Pareto F) (ind : IIA F)
include un ind

omit [Fintype N] in
lemma extreme (b : X) (s : Finset N) :
    Top (F (stage b s)) b ∨ Bottom (F (stage b s)) b := by
  classical
  by_contra! h
  unfold Top Bottom at h
  push Not at h
  obtain ⟨⟨a,ab,ha⟩,⟨c,cb,hc⟩⟩ := h
  have A := ((F (stage b s)).total ab).resolve_right ha
  have C := ((F (stage b s)).total cb).resolve_left hc
  have ac := (F _).ne ((F _).chain A C)
  let Q : Profile N X := fun i => endAt b (i ∈ s) (liftSet standard {c})
  have A' := (ind (stage b s) Q a b (by
    intro i; unfold stage Q; rw [below ab, below ab])).mp A
  have C' := (ind (stage b s) Q b c (by
    intro i; unfold stage Q; rw [above cb, above cb])).mp C
  have ca := un Q c a (by
    intro i; unfold Q; rw [same cb ab]; simp [liftSet,ac])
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
    rcases extreme F un ind b s with ht|hb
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

-- Local proof of the cited Arrow theorem.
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
end

variable [Fintype N]
abbrev Choice (N X : Type) := Profile N X → X
def Honest (f : Choice N X) :=
  ∀ (P Q : Profile N X) d, (∀ i, i ≠ d → P i = Q i) →
    f Q = f P ∨ (P d).r (f P) (f Q)

def raise (P : Profile N X) (s : Set X) : Profile N X := fun i => liftSet (P i) s

variable {f : Choice N X} (hon : Honest f) (onto : Function.Surjective f)
include hon

lemma monotoneChoice (P Q : Profile N X) (x : X) (hp : f P = x)
    (keep : ∀ i y, (P i).r x y → (Q i).r x y) : f Q = x := by
  suffices ∀ s : Finset N, f (fun i => if i ∈ s then Q i else P i) = x by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert d s hd ih =>
    let A : Profile N X := fun i => if i ∈ s then Q i else P i
    let B : Profile N X := fun i => if i ∈ insert d s then Q i else P i
    change f A = x at ih
    change f B = x
    have sameV (i) (ne : i ≠ d) : A i = B i := by simp [A,B,ne]
    by_contra ne
    have u := (hon A B d sameV).resolve_left (by rw [ih]; exact ne)
    have v := (hon B A d fun i h => (sameV i h).symm).resolve_left
      (by rw [ih]; exact Ne.symm ne)
    rw [ih,show A d = P d by simp [A,hd]] at u
    rw [ih,show B d = Q d by simp [B]] at v
    exact (Q d).asym (keep d _ u) v

include onto

lemma first (P : Profile N X) (x : X) (top : ∀ i, Top (P i) x) : f P = x := by
  obtain ⟨Q,hq⟩ := onto x
  have move : f (raise Q {x}) = x := by
    apply monotoneChoice hon Q _ x hq
    intro i y h
    simp [raise,liftSet,((Q i).ne h).symm]
  apply monotoneChoice hon _ _ x move
  intro i y h
  exact top i y (((raise Q {x}) i).ne h).symm

lemma block (P : Profile N X) (s : Set X) (hs : s.Nonempty)
    (aboveS : ∀ i x y, x ∈ s → y ∉ s → (P i).r x y) : f P ∈ s := by
  obtain ⟨x,hx⟩ := hs
  by_contra out
  have ne : f P ≠ x := fun e => out (e.symm ▸ hx)
  have win := first hon onto (raise P {x}) x (by
    intro i y hy; simp [raise,liftSet,hy])
  have stay : f (raise P {x}) = f P := by
    apply monotoneChoice hon P _ _ rfl
    intro i y hy
    have yx : y ≠ x := by
      rintro rfl
      exact (P i).asym hy (aboveS i _ _ hx out)
    simp [raise,liftSet,ne,yx,hy]
  exact ne (stay.symm.trans win)

lemma raised (P : Profile N X) (s : Set X) (hs : s.Nonempty) :
    f (raise P s) ∈ s := by
  apply block hon onto _ s hs
  intro i x y hx hy
  exact Or.inl ⟨hx,hy⟩

def beats (f : Choice N X) (P : Profile N X) (x y : X) :=
  x ≠ y ∧ f (raise P {x,y}) = x

lemma pair (P : Profile N X) (x y : X) (ne : x ≠ y) :
    beats f P x y ∨ beats f P y x := by
  have h := raised hon onto P {x,y} ⟨x,by simp⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  unfold beats
  rw [Set.pair_comm y x]
  tauto

omit hon onto [Fintype N] in
lemma opposite (P : Profile N X) {x y : X} (h : beats f P x y) : ¬ beats f P y x := by
  intro k
  rw [beats,Set.pair_comm y x] at k
  exact h.1 (h.2.symm.trans k.2)

omit onto in
lemma narrow (P : Profile N X) (s : Set X) (x y : X) (ne : x ≠ y)
    (hx : x ∈ s) (hy : y ∈ s) (win : f (raise P s) = x) : beats f P x y := by
  refine ⟨ne,monotoneChoice hon _ _ _ win ?_⟩
  intro i z hz
  by_cases e : z = y
  · subst z
    simp [raise,liftSet,hx,hy] at hz
    simp [raise,liftSet,hz]
  have zx := ((raise P s i).ne hz).symm
  simp [raise,liftSet,e,zx]

lemma unanimous (P : Profile N X) (x y : X) (all : ∀ i, (P i).r x y)
    [Nonempty N] : beats f P x y := by
  obtain ⟨d⟩ := ‹Nonempty N›
  refine ⟨(P d).ne (all d), first hon onto _ _ ?_⟩
  intro i z zx
  by_cases e : z = y
  · subst z; simp [raise,liftSet,all i]
  simp [raise,liftSet,zx,e]

omit onto in
lemma transfer (P Q : Profile N X) (x y : X)
    (samePair : ∀ i, (P i).r x y ↔ (Q i).r x y) (win : beats f P x y) :
    beats f Q x y := by
  refine ⟨win.1,monotoneChoice hon _ _ _ win.2 ?_⟩
  intro i z hz
  by_cases e : z = y
  · subst z
    simp [raise,liftSet] at hz
    simp [raise,liftSet,(samePair i).mp hz]
  have zx := ((raise P {x,y} i).ne hz).symm
  simp [raise,liftSet,zx,e]

lemma transitive (P : Profile N X) {x y z : X}
    (a : beats f P x y) (b : beats f P y z) : beats f P x z := by
  have xz : x ≠ z := by rintro rfl; exact opposite P a b
  let s : Set X := {x,y,z}
  have win := raised hon onto P s ⟨x,by simp [s]⟩
  simp only [s,Set.mem_insert_iff,Set.mem_singleton_iff] at win
  rcases win with u|u|u
  · exact narrow hon P s x z xz (by simp [s]) (by simp [s]) u
  · exact False.elim (opposite P a
      (narrow hon P s y x a.1.symm (by simp [s]) (by simp [s]) u))
  · exact False.elim (opposite P b
      (narrow hon P s z y b.1.symm (by simp [s]) (by simp [s]) u))

/-- comb.choices.manipulation.proof -/
theorem manipulation [Fintype X] (h : Three X) :
    ∃ d : N, ∀ P : Profile N X, Top (P d) (f P) := by
  have : Nonempty N := by
    by_contra hn
    obtain ⟨x,y,_,ne,_⟩ := h
    obtain ⟨P,hp⟩ := onto x
    obtain ⟨Q,hq⟩ := onto y
    have e : P = Q := funext fun i => False.elim (hn ⟨i⟩)
    exact ne (hp.symm.trans ((congrArg f e).trans hq))
  let F : Rule N X := fun P =>
    { r := beats f P
      asym := fun u => opposite P u
      total := fun ne => pair hon onto P _ _ ne
      chain := fun a b => transitive hon onto P a b }
  have par : Pareto F := fun P x y all => unanimous hon onto P x y all
  have independence : IIA F := fun P Q x y eq =>
    ⟨transfer hon P Q x y eq, transfer hon Q P x y fun i => (eq i).symm⟩
  obtain ⟨d,dict⟩ := arrow F par independence h
  refine ⟨d,?_⟩
  intro P y ne
  have win : (F P).r (f P) y := by
    refine ⟨ne.symm,monotoneChoice hon P _ _ rfl ?_⟩
    intro i z hz
    by_cases e : z = y
    · subst z; simp [raise,liftSet,hz]
    simp [raise,liftSet,e,((P i).ne hz).symm]
  exact ((P d).total ne.symm).resolve_right fun u =>
    (F P).asym win (dict y (f P) P u)
end Arche.Lessons.Voting.Manipulation
