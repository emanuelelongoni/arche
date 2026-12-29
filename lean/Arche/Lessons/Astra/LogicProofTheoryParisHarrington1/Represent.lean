import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Semantics

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Represent
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Semantics

/-! A pair of predicates (or functions) described on ℕ and X by the same
formula (or term). This makes each use of transfer literal. -/

variable (M : Str X)

def Expr (p : Vec ℕ n → ℕ) (q : Vec X n → X) : Prop :=
  ∃ t : Term n, (∀ a, standard.val a t = p a) ∧ (∀ b, M.val b t = q b)

def Rel (P : Vec ℕ n → Prop) (Q : Vec X n → Prop) : Prop :=
  ∃ A : Form n, (∀ a, standard.sat a A ↔ P a) ∧ (∀ b, M.sat b A ↔ Q b)

variable {M} {p r : Vec ℕ n → ℕ} {q s : Vec X n → X}
  {P R : Vec ℕ n → Prop} {Q S : Vec X n → Prop}

theorem Rel.pass (h : Rel M P Q) (t : M.Arithmetic) (hp : ∀ a, P a) (b : Vec X n) :
    Q b := by
  obtain ⟨A,u,v⟩ := h
  exact (v b).mp (transfer t (A := A) (fun a => (u a).mpr (hp a)) b)

lemma var (i : Fin n) : Expr M (fun a => a i) (fun b => b i) :=
  ⟨x_ i,fun _ => rfl,fun _ => rfl⟩

lemma zero : Expr M (fun _ : Vec ℕ n => 0) (fun _ => M.zero) :=
  ⟨.zero,fun _ => rfl,val_zero M⟩

lemma Expr.succ (e : Expr M p q) : Expr M (fun a => p a + 1) (fun b => M.succ (q b)) := by
  obtain ⟨u,h,j⟩ := e
  exact ⟨u.succ,fun a => by rw [val_succ,h]; rfl,fun b => by rw [val_succ,j]⟩

lemma app (f : Sym k) {a : Vec ℕ n → Vec ℕ k} {b : Vec X n → Vec X k}
    (e : ∀ i, Expr M (fun x => a x i) (fun y => b y i)) :
    Expr M (fun x => f.ev (a x)) (fun y => M.fn f (b y)) := by
  choose t u v using e
  refine ⟨.app f t,fun x => ?_,fun y => ?_⟩
  · exact congrArg f.ev (funext fun i => u i x)
  · exact congrArg (M.fn f) (funext fun i => v i y)

lemma fn (f : Sym n) : Expr M f.ev (M.fn f) :=
  app (a := id) (b := id) f fun i => var i

lemma Expr.unary (e : Expr M p q) (f : Sym 1) :
    Expr M (fun a => f.ev (fun _ => p a)) (fun b => M.fn f (fun _ => q b)) :=
  app (a := fun a _ => p a) (b := fun b _ => q b) f fun _ => e

lemma Expr.binary (e : Expr M p q) (f : Sym 2) (d : Expr M r s) :
    Expr M (fun a => f.ev ![p a,r a]) (fun b => M.fn f ![q b,s b]) := by
  refine app (a := fun a => ![p a,r a]) (b := fun b => ![q b,s b]) f ?_
  intro i
  fin_cases i
  · exact e
  · exact d

lemma Expr.eq (e : Expr M p q) (d : Expr M r s) :
    Rel M (fun a => p a = r a) (fun b => q b = s b) := by
  obtain ⟨u,i,j⟩ := e
  obtain ⟨v,k,l⟩ := d
  exact ⟨.eq u v,fun a => by rw [Str.sat,i,k],fun b => by rw [Str.sat,j,l]⟩

lemma Expr.lt (e : Expr M p q) (d : Expr M r s) :
    Rel M (fun a => p a < r a) (fun b => M.lt (q b) (s b)) := by
  simpa only [less_ev,Str.lt] using (e.binary less d).eq zero

lemma Rel.neg (h : Rel M P Q) : Rel M (fun a => ¬ P a) (fun b => ¬ Q b) := by
  obtain ⟨A,u,v⟩ := h
  exact ⟨A.neg,fun _ => by rw [sat_neg,u],fun _ => by rw [sat_neg,v]⟩

lemma Rel.and (h : Rel M P Q) (j : Rel M R S) :
    Rel M (fun a => P a ∧ R a) (fun b => Q b ∧ S b) := by
  obtain ⟨A,u,v⟩ := h
  obtain ⟨B,l,r⟩ := j
  exact ⟨.and A B,fun _ => by rw [Str.sat,u,l],fun _ => by rw [Str.sat,v,r]⟩

lemma Rel.or (h : Rel M P Q) (j : Rel M R S) :
    Rel M (fun a => P a ∨ R a) (fun b => Q b ∨ S b) := by
  obtain ⟨A,u,v⟩ := h
  obtain ⟨B,l,r⟩ := j
  exact ⟨.or A B,fun _ => by rw [Str.sat,u,l],fun _ => by rw [Str.sat,v,r]⟩

lemma Rel.imp (h : Rel M P Q) (j : Rel M R S) :
    Rel M (fun a => P a → R a) (fun b => Q b → S b) := by
  obtain ⟨A,u,v⟩ := h
  obtain ⟨B,l,r⟩ := j
  exact ⟨A.imp B,fun _ => by rw [sat_imp,u,l],fun _ => by rw [sat_imp,v,r]⟩

lemma Rel.iff (h : Rel M P Q) (j : Rel M R S) :
    Rel M (fun a => P a ↔ R a) (fun b => Q b ↔ S b) := by
  simpa only [iff_iff_implies_and_implies] using (h.imp j).and (j.imp h)

lemma Rel.ex {P : Vec ℕ (n+1) → Prop} {Q : Vec X (n+1) → Prop} (h : Rel M P Q) :
    Rel M (fun a : Vec ℕ n => ∃ x, P (Fin.snoc a x))
      (fun b => ∃ x, Q (Fin.snoc b x)) := by
  obtain ⟨A,u,v⟩ := h
  exact ⟨.ex A,fun _ => by simp only [Str.sat,u],fun _ => by simp only [Str.sat,v]⟩

lemma Rel.all {P : Vec ℕ (n+1) → Prop} {Q : Vec X (n+1) → Prop} (h : Rel M P Q) :
    Rel M (fun a : Vec ℕ n => ∀ x, P (Fin.snoc a x))
      (fun b => ∀ x, Q (Fin.snoc b x)) := by
  obtain ⟨A,u,v⟩ := h
  exact ⟨.all A,fun _ => by simp only [Str.sat,u],fun _ => by simp only [Str.sat,v]⟩

lemma rel_fin {P : Vec ℕ n → Fin k → Prop} {Q : Vec X n → Fin k → Prop}
    (h : ∀ i, Rel M (fun a => P a i) (fun b => Q b i)) :
    Rel M (fun a => ∀ i, P a i) (fun b => ∀ i, Q b i) := by
  induction k with
  | zero =>
    exact ⟨.eq .zero .zero,fun _ => by simp [Str.sat],fun _ => by simp [Str.sat]⟩
  | succ k ih =>
    simp only [Fin.forall_fin_succ]
    exact (h 0).and (ih (P := fun a i => P a i.succ)
      (Q := fun b i => Q b i.succ) (fun i => h i.succ))

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Represent
