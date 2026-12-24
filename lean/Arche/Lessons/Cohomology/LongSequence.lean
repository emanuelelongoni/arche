import Mathlib
import Arche.Lessons.Cohomology.Complex

namespace Arche.Lessons.Cohomology.LongSequence
open Arche.Lessons.Cohomology.Complex Fin
noncomputable section
variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A] {n : ℕ}

variable {B : Type*} [AddCommGroup B] [DistribMulAction G B]
-- A is the middle module here and B the quotient. The first is ker π.
variable (π : A →+ B)
def proj (F : C G A n) : C G B n := π ∘ F
omit [Group G] [DistribMulAction G A] [DistribMulAction G B] in
lemma commuteD (F : C G A n) : d (proj π F) = proj π (d F) := by
  funext v; exact natural id π F v

omit [Group G] [DistribMulAction G A] [DistribMulAction G B] in
lemma sub (F J : C G A n) : proj π (F-J) = proj π F - proj π J := by
  ext; simp [proj]

omit [Group G] [DistribMulAction G A] [DistribMulAction G B] in
@[simp] lemma zeroP : proj π (0 : C G A n) = 0 := by ext; simp [proj]

def Z (F : C G A (n+1)) := F ∈ E G A (n+1) ∧ d F = 0
def incoming (F : C G A n) := F ∈ E G A n ∧ (n = 0 → F = 0)
def bd (F : C G A (n+1)) := ∃ J : C G A n, incoming J ∧ d J = F
def kerBd (F : C G A (n+1)) :=
  ∃ J : C G A n, incoming J ∧ proj π J = 0 ∧ d J = F

variable (p : ∀ (g : G) a, π (g • a) = g • π a) (s : Function.Surjective π)
include p in
lemma maps {F : C G A n} (e : F ∈ E G A n) : proj π F ∈ E G B n := by
  intro g v; simp [proj, e g v, p]

include p s in
lemma lift (F : C G B (n+1)) (h : F ∈ E G B (n+1)) :
    ∃ J ∈ E G A (n+1), proj π J = F := by
  choose l hl using s
  let f := iso (⟨F,h⟩ : E G B (n+1))
  let J := iso.symm (fun v => l (f v))
  refine ⟨J.val, J.property, ?_⟩
  funext v
  change π (v 0 • l (f (diff v))) = F v
  rw [p,hl]
  exact congrFun (congrArg Subtype.val (iso.symm_apply_apply (⟨F,h⟩ : E G B (n+1)))) v

include p s in
lemma liftBd (F : C G B (n+1)) (h : bd F) :
    ∃ J : C G A (n+1), bd J ∧ proj π J = F := by
  obtain ⟨L,⟨e,t⟩,rfl⟩ := h
  cases n with
  | zero =>
    rw [t rfl, d0]
    exact ⟨0,⟨0,⟨(E G A 0).zero_mem,fun _ => rfl⟩,d0⟩,zeroP π⟩
  | succ n =>
    obtain ⟨J,j,rfl⟩ := lift π p s L e
    exact ⟨d J,⟨J,⟨j,by simp⟩,rfl⟩,(commuteD π J).symm⟩

lemma boundary {F : C G A (n+1)} (b : bd F) : Z F := by
  obtain ⟨J,⟨j,_⟩,rfl⟩ := b
  exact ⟨stable j,dd _⟩

lemma zsub {F J : C G A (n+1)} (f : Z F) (j : Z J) : Z (F-J) :=
  ⟨(E G A _).sub_mem f.1 j.1, by rw [dsub,f.2,j.2,sub_self]⟩

-- Graph of the connecting map, before passing to classes.
def connects (c : C G B (n+1)) (a : C G A (n+2)) :=
  ∃ b ∈ E G A (n+1), proj π b = c ∧ d b = a

include p s in
/-- grp.cohomology.long-sequence.proof, step 1. -/
theorem connecting :
    (∀ c : C G B (n+1), Z c → ∃ a, connects π c a) ∧
    (∀ c : C G B (n+1), ∀ a, Z c → connects π c a → Z a ∧ proj π a = 0) ∧
    (∀ c c' : C G B (n+1), ∀ a a', connects π c a → connects π c' a' →
      connects π (c-c') (a-a') ∧ (bd (c-c') → kerBd π (a-a'))) := by
  refine ⟨?_,?_,?_⟩
  · intro c z
    obtain ⟨b,h,e⟩ := lift π p s c z.1
    exact ⟨d b,b,h,e,rfl⟩
  · rintro _ _ z ⟨b,h,rfl,rfl⟩
    exact ⟨⟨stable h,dd _⟩,by rw [← commuteD,z.2]⟩
  · rintro _ _ _ _ ⟨b,h,rfl,rfl⟩ ⟨b',h',rfl,rfl⟩
    have e := (E G A _).sub_mem h h'
    refine ⟨⟨_,e,sub π _ _,dsub _ _⟩,?_⟩
    intro w
    obtain ⟨J,j,t⟩ := liftBd π p s _ w
    refine ⟨b-b'-J,⟨(E G A _).sub_mem e (boundary j).1,by simp⟩,?_,?_⟩
    · rw [sub,sub,t,sub_self]
    · rw [dsub,dsub,(boundary j).2,sub_zero]

include p s in
/-- grp.cohomology.long-sequence.proof, exactness at the three successive terms. -/
theorem exactness :
    (∀ b : C G A (n+1), Z b → (bd (proj π b) ↔
      ∃ a, Z a ∧ proj π a = 0 ∧ bd (b-a))) ∧
    (∀ c : C G B (n+1), ∀ a, connects π c a →
      (kerBd π a ↔ ∃ b, Z b ∧ proj π b = c)) ∧
    (∀ a : C G A (n+2), Z a → proj π a = 0 →
      (bd a ↔ ∃ c, Z c ∧ connects π c a)) := by
  refine ⟨?_,?_,?_⟩
  · intro b z
    constructor
    · intro w
      obtain ⟨J,j,t⟩ := liftBd π p s _ w
      exact ⟨b-J,zsub z (boundary j),by rw [sub,t,sub_self],by rwa [sub_sub_cancel]⟩
    · rintro ⟨a,_,t,J,⟨j,h⟩,e⟩
      refine ⟨proj π J,⟨maps π p j,fun w => by rw [h w,zeroP]⟩,?_⟩
      rw [commuteD,e,sub,t,sub_zero]
  · rintro _ _ ⟨b,h,rfl,rfl⟩
    constructor
    · rintro ⟨J,⟨j,_⟩,t,e⟩
      exact ⟨b-J,⟨(E G A _).sub_mem h j,by rw [dsub,e,sub_self]⟩,by rw [sub,t,sub_zero]⟩
    · rintro ⟨J,j,t⟩
      exact ⟨b-J,⟨(E G A _).sub_mem h j.1,by simp⟩,by rw [sub,t,sub_self],
        by rw [dsub,j.2,sub_zero]⟩
  · intro a _ t
    constructor
    · rintro ⟨b,⟨h,_⟩,e⟩
      exact ⟨proj π b,⟨maps π p h,by rw [commuteD,e,t]⟩,b,h,rfl,e⟩
    · rintro ⟨_,_,b,h,_,e⟩
      exact ⟨b,⟨h,by simp⟩,e⟩

omit [DistribMulAction G B] in
/-- grp.cohomology.long-sequence.proof, the initial inclusion has zero kernel. -/
theorem initial (F : C G A 1) :
    (Z F ↔ ∃ a : A, (∀ g : G, g • a = a) ∧ F = fun _ => a) ∧
    (bd F → kerBd π F) := by
  constructor
  · constructor
    · intro z
      have c (v w : T G 1) : F v = F w := by
        have h := congrFun z.2 (cons (w 0) v)
        rw [ds, Pi.zero_apply] at h
        have e : d (pre (w 0) F) v = F w := by
          rw [← cons_self_tail v, dz]; unfold pre
          rw [show tail v = tail w from Subsingleton.elim _ _,cons_self_tail]
        rw [e] at h; exact sub_eq_zero.mp h
      refine ⟨F (fun _ => 1),?_,funext fun v => c v _⟩
      intro g; rw [← z.1]; exact c _ _
    · rintro ⟨a,h,rfl⟩
      constructor
      · intro g v; exact (h g).symm
      · funext v; rw [← cons_self_tail v,ds]; simp [d,pre]
  · rintro ⟨J,j,e⟩
    exact ⟨J,j,by rw [j.2 rfl,zeroP],e⟩

include p s in
/-- grp.cohomology.long-sequence.proof, collected representative statements. -/
theorem certificate :
    (∀ (F : C G A 1),
      (Z F ↔ ∃ a : A, (∀ g : G, g • a = a) ∧ F = fun _ => a) ∧
    (bd F → kerBd π F)) ∧
    ((∀ c : C G B (n+1), Z c → ∃ a, connects π c a) ∧
    (∀ c : C G B (n+1), ∀ a, Z c → connects π c a → Z a ∧ proj π a = 0) ∧
    (∀ c c' : C G B (n+1), ∀ a a', connects π c a → connects π c' a' →
      connects π (c-c') (a-a') ∧ (bd (c-c') → kerBd π (a-a')))) ∧
    ((∀ b : C G A (n+1), Z b → (bd (proj π b) ↔
      ∃ a, Z a ∧ proj π a = 0 ∧ bd (b-a))) ∧
    (∀ c : C G B (n+1), ∀ a, connects π c a →
      (kerBd π a ↔ ∃ b, Z b ∧ proj π b = c)) ∧
    (∀ a : C G A (n+2), Z a → proj π a = 0 →
      (bd a ↔ ∃ c, Z c ∧ connects π c a))) :=
  ⟨initial π, connecting π p s, exactness π p s⟩

