import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Represent

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Primitive
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Represent
open Arche.Lessons.Undecidable.Ackermann (loop)

variable {M : Str X}

lemma pr_vec {D : Type} [Primcodable D] {f : D → Vec ℕ n}
    (h : ∀ i, Primrec fun a => f a i) : Primrec f := by
  refine (Primrec.vector_get'.comp
    (Primrec.vector_ofFn (f := fun i a => f a i) h)).of_eq fun a => ?_
  ext i; simp

lemma pr_cons {D : Type} [Primcodable D] {x : D → ℕ} {f : D → Vec ℕ n}
    (e : Primrec x) (h : Primrec f) : Primrec (fun a => Fin.cons (α := fun _ : Fin (n+1) => ℕ) (x a) (f a)) := by
  apply pr_vec
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact e
  · simp only [Fin.cons_succ]; exact (proj_pr j).comp h

lemma ev_pr (f : Sym n) : Primrec f.ev := by
  induction f with
  | zero => exact .const 0
  | succ => exact Primrec.succ.comp (proj_pr 0)
  | proj i => exact proj_pr i
  | comp f u hf hu => exact hf.comp (pr_vec (f := fun a j => (u j).ev a) hu)
  | @prec k g h hg hh =>
    let step (a : Vec ℕ (k+1)) (p : ℕ × ℕ) := h.ev (Fin.cons p.2 (Fin.cons p.1 (Fin.tail a)))
    have tail : Primrec (fun a : Vec ℕ (k+1) => Fin.tail a) :=
      pr_vec (fun i => proj_pr i.succ)
    have p : Primrec₂ step := hh.comp (pr_cons (Primrec.snd.comp .snd)
      (pr_cons (Primrec.fst.comp .snd) (tail.comp .fst)))
    refine (Primrec.nat_rec' (h := step) (proj_pr 0) (hg.comp tail) p).of_eq fun a => ?_
    simp only [Sym.ev]
    induction a 0 with
    | zero => rfl
    | succ i ih => simp only [step,loop,ih]

lemma val_pr (t : Term n) : Primrec (fun a => standard.val a t) := by
  induction t with
  | var x => rcases x with p|i
             · exact p.elim
             · exact proj_pr i
  | app f u ih => exact (ev_pr f).comp (pr_vec (f := fun a i => standard.val a (u i)) ih)

lemma expr_pr {p : Vec ℕ n → ℕ} {q : Vec X n → X} (h : Expr M p q) : Primrec p := by
  obtain ⟨t,e,_⟩ := h
  exact (val_pr t).of_eq e

def Test (M : Str X) (Q : Vec X n → Prop) : Prop :=
  ∃ g : Sym n, ∀ b, M.fn g b = M.zero ↔ Q b

/-- Bounded search, equality, and Boolean operations are represented by
actual zero tests of symbols. Only their standard interpretations need to
be proved primitive recursive. -/
lemma compile (t : M.Arithmetic) {P : Vec ℕ n → Prop} {Q : Vec X n → Prop}
    (e : Rel M P Q) (p : PrimrecPred P) : Test M Q := by
  classical
  have c := Primrec.ite p (Primrec.const (0:ℕ)) (.const 1)
  obtain ⟨f,h⟩ := symbol_exists c
  exact ⟨f,(((fn f).eq zero).iff e).pass t (by intro a; rw [h]; split <;> simp_all)⟩

lemma test_eq (t : M.Arithmetic) {p r : Vec ℕ n → ℕ} {q s : Vec X n → X}
    (e : Expr M p q) (d : Expr M r s) : Test M (fun b => q b = s b) :=
  compile t (e.eq d) (Primrec.eq.comp (expr_pr e) (expr_pr d))

variable {P Q : Vec X n → Prop}

lemma Test.congr (h : Test M P) (e : ∀ a, P a ↔ Q a) : Test M Q := by
  obtain ⟨g,v⟩ := h
  exact ⟨g,fun a => (v a).trans (e a)⟩

lemma Test.neg (h : Test M P) (t : M.Arithmetic) : Test M (fun a => ¬ P a) := by
  obtain ⟨g,e⟩ := h
  exact (compile t ((fn g).eq zero).neg
    (Primrec.eq.comp (ev_pr g) (.const 0)).not).congr fun a => not_congr (e a)

lemma Test.and (h : Test M P) (t : M.Arithmetic) (j : Test M Q) :
    Test M (fun a => P a ∧ Q a) := by
  obtain ⟨g,u⟩ := h
  obtain ⟨f,v⟩ := j
  exact (compile t (((fn g).eq zero).and ((fn f).eq zero))
    ((Primrec.eq.comp (ev_pr g) (.const 0)).and
      (Primrec.eq.comp (ev_pr f) (.const 0)))).congr fun a => and_congr (u a) (v a)

lemma Test.pull (h : Test M P) (t : M.Arithmetic) {a : Vec ℕ k → Vec ℕ n}
    {b : Vec X k → Vec X n} (e : ∀ j, Expr M (fun x => a x j) (fun y => b y j)) :
    Test M (fun u => P (b u)) := by
  obtain ⟨g,w⟩ := h
  exact (test_eq t (app (a := a) (b := b) g e) zero).congr fun u => w _

lemma Test.bounded (t : M.Arithmetic) {P : Vec X (n+1) → Prop}
    (h : Test M P) (j : Fin n) : Test M (fun b => ∃ x, M.lt x (b j) ∧ P (Fin.snoc b x)) := by
  obtain ⟨g,w⟩ := h
  have e := ((((var (Fin.last n)).lt (var j.castSucc)).and
    ((fn (M := M) g).eq zero)).ex)
  simp only [Fin.snoc_last,Fin.snoc_castSucc] at e
  have p : PrimrecRel (fun (x : ℕ) (b : Vec ℕ n) => g.ev (Fin.snoc b x) = 0) := by
    refine Primrec.eq.comp ((ev_pr g).comp (pr_vec (f := fun z : ℕ × Vec ℕ n =>
      Fin.snoc z.2 z.1) ?_)) (.const 0)
    intro i
    refine Fin.lastCases ?_ (fun u => ?_) i
    · simp only [Fin.snoc_last]; exact .fst
    · simp only [Fin.snoc_castSucc]; exact (proj_pr u).comp .snd
  have q := p.exists_mem_list.comp (Primrec.list_range.comp (proj_pr j)) (Primrec.id)
  simp only [List.mem_range,id_eq] at q
  exact (compile t e q).congr fun b => by simp only [w]

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Primitive
