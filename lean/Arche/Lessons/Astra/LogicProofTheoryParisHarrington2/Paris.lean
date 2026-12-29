import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Sound
import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Cut

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Paris
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1 Arche.Lessons.Astra.LogicProofTheoryParisHarrington2
open Arche.Lessons.TypesAndTruth Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Semantics

def matrix (P : Sym 4) : Form 4 := .eq (.app P x_) .zero

def guard (le : Term 3 → Term 3 → Form 3) : Form 3 :=
  .and (le Tm.zero.succ (x_ 0)) (.and (le Tm.zero.succ (x_ 1)) (le (x_ 0) (x_ 2)))

def leq (s t : Term 3) : Form 3 := .eq (a2 Models.sub t s) .zero

def sentence (L : Term 3 → Term 3 → Form 3) (A : Form 4) : Form 0 :=
  ((guard L).imp (.ex A)).close

def PH (P : Sym 4) := sentence leq (matrix P)

def fixed (P : Sym 4) (r c m : ℕ) : Form 0 :=
  .ex (.eq (.app P ![.num r,.num c,.num m,x_ 0]) .zero)

variable {X : Type} {M : Str X} {P : Sym 4}

lemma test (M : Str X) (P : Sym 4) (v : Vec X 3) (y : X) :
    M.sat (Fin.snoc v y) (matrix P) ↔ M.fn P ![v 0,v 1,v 2,y] = M.zero := by
  rw [matrix,Str.sat,Str.val,val_zero]
  have e : (fun i : Fin 4 => M.val (Fin.snoc v y) (x_ i)) = ![v 0,v 1,v 2,y] := by
    funext j
    fin_cases j <;> rfl
  rw [e]

lemma le_eval (M : Str X) (v : Vec X 3) (s t : Term 3) :
    M.sat v (leq s t) ↔ M.fn Models.sub ![M.val v t,M.val v s] = M.zero := by
  rw [leq,Str.sat,a2,Str.val,val_zero]
  have e : (fun i : Fin 2 => M.val v (![t,s] i)) = ![M.val v t,M.val v s] := by
    funext j
    fin_cases j <;> rfl
  rw [e]

lemma guard_eval (M : Str X) (v : Vec X 3) :
    M.sat v (guard leq) ↔
      M.fn Models.sub ![v 0,M.succ M.zero] = M.zero ∧
      M.fn Models.sub ![v 1,M.succ M.zero] = M.zero ∧
      M.fn Models.sub ![v 2,v 0] = M.zero := by
  simp only [guard,Str.sat,le_eval,val_succ,val_zero,val_x]

theorem standardPH (p : Describes P) : standard.trueIn (PH P) := by
  apply (sat_close _ _).mpr
  intro v
  rw [sat_imp,guard_eval,Str.sat]
  intro hv
  change Models.sub.ev ![v 0,1] = 0 ∧ Models.sub.ev ![v 1,1] = 0 ∧
    Models.sub.ev ![v 2,v 0] = 0 at hv
  simp only [Recognise.ev_sub,Nat.sub_eq_zero_iff_le] at hv
  obtain ⟨N,hN⟩ := exists_bound (show Valid (v 0) (v 1) (v 2) from hv)
  exact ⟨N,(test _ _ _ _).mpr ((p _ _ _ _ hv).mpr hN)⟩

/-- Prove the closed equation with the numeral for a witness, then
introduce the existential using completeness for the PA calculus. -/
theorem individual (p : Describes P) (r c m : ℕ) (h : Valid r c m) :
    PA (fixed P r c m) := by
  obtain ⟨b,hb⟩ := exists_bound h
  let t : Term 0 := .app P ![.num r,.num c,.num m,.num b]
  have ev : val t = val Tm.zero := by
    have e : (fun i : Fin 4 => (![Tm.num r,Tm.num c,Tm.num m,Tm.num b] i :
        Term 0).ev (fun _ => 0)) = ![r,c,m,b] := by
      funext i
      fin_cases i <;> simp [Tm.ev_num]
    change P.ev _ = 0
    rw [e]
    exact (p _ _ _ _ h).mpr hb
  have proof := FixedPoint.part_a' t .zero ev
  apply (Completeness.pa_iff _).mpr
  intro I
  have eq := (Completeness.pa_iff _).mp proof I
  simp only [t,Provability.Interp.Holds,Provability.Interp.Sat,Provability.Interp.tm,tm_z] at eq
  refine ⟨I.num b,?_⟩
  change I.tm (snoc I.none (I.num b)) (.app P ![.num r,.num c,.num m,x_ 0]) =
    I.tm (snoc I.none (I.num b)) Tm.zero
  rw [tm_z,Provability.Interp.tm]
  apply Eq.trans _ eq
  apply congrArg (I.fn P)
  funext j
  fin_cases j <;> simp [tm_num]
  exact (snoc_last (n := 0) I.none (I.num b))

open Represent in
lemma le_true (ar : M.Arithmetic) (x y : X) :
    M.fn Models.sub ![y,x] = M.zero ↔ ¬ M.lt y x :=
  ((((var 1).binary Models.sub (var 0)).eq zero).iff
    ((var 1).lt (var 0)).neg).pass ar (by
      intro a
      rw [Recognise.ev_sub,Nat.sub_eq_zero_iff_le,not_lt]) ![x,y]

lemma no_witness (p : Describes P) :
    ∃ (X : Type) (I : Str X), I.ModelPA ∧ ∃ v : Vec X 3,
      I.sat v (guard leq) ∧ ∀ y, ¬I.sat (Fin.snoc v y) (matrix P) := by
  let q : Sym 4 := .comp .zero Fin.elim0
  have often : Often q := by
    intro r c hr hc
    apply Set.infinite_of_forall_exists_gt
    intro a
    exact ⟨max r (a+1),⟨by omega,rfl⟩,by omega⟩
  obtain ⟨X,M,r,c,m,b,S,tr,good,_,least,_,down,⟨cl,pa⟩,rs,cs,ms,bo⟩ :=
    Cut.certificate.2 P q p often
  have ar : M.Arithmetic := fun A => (tr A).mpr
  let v : Vec S 3 := ![⟨r,rs⟩,⟨c,cs⟩,⟨m,ms⟩]
  refine ⟨S,M.restrict cl,pa,v,?_,?_⟩
  · rw [guard_eval]
    simp only [← Subtype.val_inj,Sound.two,Sound.succ,Sound.zero,le_true ar]
    exact good
  intro y hit
  have e := congrArg Subtype.val ((test _ _ _ _).mp hit)
  rw [Sound.four,Sound.zero] at e
  exact least _ (Sound.smaller ar down y.property bo) e

theorem countermodel (p : Describes P) :
    ∃ (X : Type) (I : Str X), I.ModelPA ∧ ¬I.trueIn (PH P) := by
  obtain ⟨X,I,pa,v,hv,none⟩ := no_witness p
  refine ⟨X,I,pa,fun h => ?_⟩
  have e := (sat_close _ _).mp h v
  rw [sat_imp,Str.sat] at e
  obtain ⟨y,hy⟩ := e hv
  exact none y hy

theorem unprovable (p : Describes P) : ¬ PA (PH P) := by
  obtain ⟨X,I,pa,h⟩ := countermodel p
  exact fun proof => h (Sound.sound pa proof)
/-- The order formula in the language with addition. The recursion
symbol for addition takes the accumulating argument second. -/
def plusLe (s t : Term 3) : Form 3 :=
  .ex (.eq (t.bind wk) (a2 Models.add (x_ (Fin.last 3)) (s.bind wk)))

lemma weakening (M : Str X) (v : Vec X 3) (z : X) (s : Term 3) :
    M.val (Fin.snoc v z) (s.bind wk) = M.val v s := by
  rw [Semantics.val_bind]
  simp [wk,Str.val]

lemma plus_eval (M : Str X) (v : Vec X 3) (s t : Term 3) :
    M.sat v (plusLe s t) ↔ ∃ z, M.val v t = M.fn Models.add ![z,M.val v s] := by
  simp only [plusLe,Str.sat,weakening,a2]
  apply exists_congr
  intro z
  rw [Str.val]
  have e : (fun i : Fin 2 => M.val (Fin.snoc v z)
      (![x_ (Fin.last 3),s.bind wk] i)) = ![z,M.val v s] := by
    funext j
    fin_cases j
    · exact Fin.snoc_last _ _
    exact weakening _ _ _ _
  rw [e]

lemma guard_plus (I : Mod) (v : Vec I.M 3)
    (h : (Sound.view I.toInterp).sat v (guard leq)) :
    (Sound.view I.toInterp).sat v (guard plusLe) := by
  have one (s t : Term 3) (a : (Sound.view I.toInterp).sat v (leq s t)) :
      (Sound.view I.toInterp).sat v (plusLe s t) := by
    rw [le_eval] at a
    rw [plus_eval]
    exact Models.le_of_sub (I := I) a
  exact ⟨one _ _ h.1,one _ _ h.2.1,one _ _ h.2.2⟩

/-- This covers even formulas with further symbols and every theory
of PA consequences. In particular it applies when only 0,S,+,· are
used and the proof is from the usual arithmetic axioms. -/
theorem usual (p : Describes P) (π : Form 4)
    (equiv : PA (FixedPoint.iff_ π (matrix P)).close)
    (T : Form 0 → Prop) (subtheory : ∀ B, T B → PA B) :
    ¬ Provability.Proves T (sentence plusLe π) := by
  intro proof
  apply unprovable p
  apply Sound.complete
  intro I
  let J := Sound.view I.toInterp
  have cond : J.trueIn (sentence plusLe π) :=
    (Sound.truth _ _).mpr (proof.sound I.toInterp (fun B h =>
      (Completeness.pa_iff _).mp (subtheory B h) I))
  have eq : J.trueIn (FixedPoint.iff_ π (matrix P)).close :=
    (Sound.truth _ _).mpr ((Completeness.pa_iff _).mp equiv I)
  apply (sat_close _ _).mpr
  intro v
  rw [sat_imp,Str.sat]
  intro hv
  have a := (sat_close _ _).mp cond v
  rw [sat_imp,Str.sat] at a
  obtain ⟨b,hb⟩ := a (guard_plus I v hv)
  have both := (sat_close _ _).mp eq (Fin.snoc v b)
  rw [FixedPoint.iff_,Str.sat,sat_imp] at both
  exact ⟨b,both.1 hb⟩

theorem certificate :
    (∃ P : Sym 4, Describes P) ∧ ∀ P : Sym 4, Describes P →
    standard.trueIn (PH P) ∧
    (∀ r c m : ℕ, Valid r c m → PA (fixed P r c m)) ∧
    (∃ (X : Type) (I : Str X), I.ModelPA ∧ ¬I.trueIn (PH P)) ∧
    ¬PA (PH P) ∧
    ∀ π : Form 4, PA (FixedPoint.iff_ π (matrix P)).close →
      ∀ T : Form 0 → Prop, (∀ B, T B → PA B) → ¬Provability.Proves T (sentence plusLe π) :=
  ⟨Cut.certificate.1,fun _ p => ⟨standardPH p,individual p,countermodel p,unprovable p,usual p⟩⟩

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Paris
