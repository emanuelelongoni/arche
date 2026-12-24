import Mathlib
namespace Arche.Lessons.Voting.ArrowDecisive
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

variable [Fintype X]

noncomputable def rank3 (a b : X) : Pref X :=
  liftSet (liftSet standard {b}) {a}

noncomputable def test (s t : Finset N) (a b c : X) : Profile N X :=
  fun i => if i ∈ s then
    (if i ∈ t then rank3 a b else rank3 c a)
    else (if i ∈ t then rank3 b c else rank3 c b)

lemma votes (s t : Finset N) {a b c : X} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (i : N) :
    ((test s t a b c i).r a b ↔ i ∈ s) ∧
    ((test s t a b c i).r b c ↔ i ∈ t) ∧
    ((test s t a b c i).r a c ↔ i ∈ s ∩ t) := by
  by_cases u : i ∈ s <;> by_cases v : i ∈ t <;>
    simp [test,u,v,rank3,liftSet,ab,bc,ac,ab.symm,bc.symm,ac.symm]

def Forces (F : Rule N X) (s : Finset N) (a b : X) :=
  ∀ P : Profile N X, (∀ i, (P i).r a b ↔ i ∈ s) → (F P).r a b
def Strong (F : Rule N X) (s : Finset N) :=
  ∀ a b, a ≠ b → Forces F s a b

variable {F : Rule N X} (un : Pareto F) (ind : IIA F)
variable {s t : Finset N} {a b c : X}

omit [Fintype X] in
include un in
lemma allForce [Fintype N] : Forces F univ a b :=
  fun P h => un P a b fun i => (h i).mpr (mem_univ i)

include ind in
lemma combine (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (u : Forces F s a b) (v : Forces F t b c) : Forces F (s ∩ t) a c := by
  let P := test s t a b c
  have H := votes s t ab bc ac
  have A := u P fun i => (H i).1
  have B := v P fun i => (H i).2.1
  intro Q h
  exact (ind P Q a c fun i => (H i).2.2.trans (h i).symm).mp ((F P).chain A B)

variable [Fintype N]
include un ind

lemma replaceRight (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (u : Forces F s a b) : Forces F s a c := by
  simpa using combine ind ab bc ac u (allForce un)
lemma replaceLeft (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (u : Forces F s a b) : Forces F s c b := by
  simpa using combine ind ac.symm ab bc.symm (allForce un) u

lemma spread (h : Three X) (ab : a ≠ b) (u : Forces F s a b) : Strong F s := by
  have row (y) (ay : a ≠ y) : Forces F s a y := by
    by_cases e : b = y
    · subst y; exact u
    exact replaceRight un ind ab e ay u
  intro x y xy
  by_cases xa : x = a
  · subst x; exact row y xy
  by_cases ay : a = y
  · subst y
    obtain ⟨z,zx,za⟩ := third h x a
    have xz := replaceLeft un ind za.symm zx (Ne.symm xa) (row z za.symm)
    exact replaceRight un ind zx.symm za xy xz
  exact replaceLeft un ind ay xy.symm (Ne.symm xa) (row y ay)

lemma meet (h : Three X) (u : Strong F s) (v : Strong F t) : Strong F (s ∩ t) := by
  obtain ⟨x,y,z,xy,yz,xz⟩ := id h
  exact spread un ind h xz (combine ind xy yz xz (u x y xy) (v y z yz))

lemma eitherSide (h : Three X) (w : Finset N) : Strong F w ∨ Strong F wᶜ := by
  obtain ⟨x,y,z,xy,yz,xz⟩ := id h
  let P := test w univ x y z
  have H (i) : (P i).r x y ↔ i ∈ w := (votes w univ xy yz xz i).1
  rcases (F P).total xy with u|u
  · left
    apply spread un ind h xy
    intro Q q
    exact (ind P Q x y fun i => (H i).trans (q i).symm).mp u
  right
  apply spread un ind h xy.symm
  intro Q q
  apply (ind P Q y x ?_).mp u
  intro i
  rw [q,mem_compl,← H]
  exact ⟨(P i).asym,fun e => ((P i).total xy).resolve_left e⟩

/-- comb.choices.arrow.proof-by-decisive-sets -/
theorem arrow (h : Three X) : ∃ d : N, ∀ x y, Controls F d x y := by
  obtain ⟨a,b,c,ab,bc,ac⟩ := id h
  have full : Strong F univ := fun _ _ _ => allForce un
  have empty : ¬ Strong F ∅ := by
    intro e
    let P : Profile N X := fun _ => rank3 b a
    have ba (i) : (P i).r b a := by simp [P,rank3,liftSet,ab]
    apply (F P).asym (un P b a ba)
    exact e a b ab P fun i => by simp [(P i).asym (ba i)]
  let family := univ.filter (Strong F)
  have mem (w) : w ∈ family ↔ Strong F w := by simp [family]
  obtain ⟨u,hu,minimal⟩ := exists_min_image family Finset.card ⟨_,(mem _).mpr full⟩
  have strong := (mem u).mp hu
  obtain ⟨d,hd⟩ := Finset.ne_empty_iff_nonempty.mp
    (show u ≠ ∅ from fun e => empty (e ▸ strong))
  have single : Strong F {d} := by
    refine (eitherSide un ind h {d}).resolve_right ?_
    intro other
    have small := meet un ind h strong other
    have lt : u ∩ ({d} : Finset N)ᶜ ⊂ u := by
      refine ⟨inter_subset_left, fun sub => ?_⟩
      have := sub hd
      simp at this
    exact (not_lt.mpr (minimal _ ((mem _).mpr small))) (card_lt_card lt)
  refine ⟨d,?_⟩
  intro x y P hp
  let w := univ.filter fun i => (P i).r x y
  have win : Strong F w := by
    refine (eitherSide un ind h w).resolve_right ?_
    intro other
    have bad := meet un ind h single other
    have eq : ({d} : Finset N) ∩ wᶜ = ∅ := by
      ext i
      by_cases e : i = d <;> simp [e,w,hp]
    exact empty (eq ▸ bad)
  exact win x y ((P d).ne hp) P fun i => by simp [w]
end Arche.Lessons.Voting.ArrowDecisive
