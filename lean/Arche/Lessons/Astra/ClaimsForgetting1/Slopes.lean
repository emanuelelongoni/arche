import Arche.Lessons.Complexity.StraightLine
import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Slopes
noncomputable section
open Arche.Lessons.Complexity.StraightLine MvPolynomial
open scoped Classical

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev Wire (n s : ℕ) := Src (Fin n) ℝ s

variable {n s k : ℕ} {I : Type}

/-- Symbolic values of the original program, including constants and inputs. -/
def valOf (P : Prog (Fin n) ℝ s) (a : Wire n s) : Poly n :=
  a.read C X (P.value C X)

/-- The backward program can read this polynomial from an operand. -/
def Ready (v : I → Poly n) (Q : Prog I ℝ k) (p : Poly n) : Prop :=
  ∃ a : Src I ℝ k, a.read C v (Q.value C v) = p

lemma constant (v : I → Poly n) (Q : Prog I ℝ k) (r : ℝ) :
    Ready v Q (C r) := ⟨.const r,rfl⟩

lemma one_step {v : I → Poly n} {Q : Prog I ℝ k}
    (op : Op) {a b : Poly n} (ha : Ready v Q a) (hb : Ready v Q b) :
    ∃ U : Prog I ℝ (k+1), Ready v U (op.run a b) ∧ ∀ z, Ready v Q z → Ready v U z := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  refine ⟨Q.step op x y,⟨.value (Fin.last k),value_last _ _ _ _ _ _⟩,?_⟩
  rintro _ ⟨a,rfl⟩
  cases a with
  | input i => exact ⟨.input i,rfl⟩
  | const r => exact ⟨.const r,rfl⟩
  | value j => exact ⟨.value j.castSucc,value_castSucc _ _ _ _ _ _ _⟩

/-- While unwinding a prefix, the prices weight its differentials.
Constant operands carry zero differential. -/
def total (P : Prog (Fin n) ℝ s) (w : Wire n s → Poly n) (i : Fin n) :=
  w (.input i) + ∑ j : Fin s, w (.value j) * pderiv i (P.value C X j)

def credit (w : Wire n s → Poly n) (a : Wire n s) (p : Poly n) (b : Wire n s) :=
  w b + if a = b then p else 0

lemma total_credit (P : Prog (Fin n) ℝ s) (w : Wire n s → Poly n)
    (a : Wire n s) (p : Poly n) (i : Fin n) :
    total P (credit w a p) i = total P w i + p * pderiv i (valOf P a) := by
  cases a with
  | input j =>
    simp [total,credit,valOf,Src.read,pderiv_X,Pi.single_apply,eq_comm,add_right_comm]
  | const r => simp [total,credit,valOf,Src.read]
  | value j =>
    simp [total,credit,valOf,Src.read,add_mul,Finset.sum_add_distrib,ite_mul,add_assoc]

lemma credit_steps {v : I → Poly n} {Q : Prog I ℝ k}
    (w : Wire n s → Poly n) (a : Wire n s) {p f : Poly n}
    (hw : ∀ b, Ready v Q (w b)) (hp : Ready v Q p) (hf : Ready v Q f) :
    ∃ U : Prog I ℝ (k+2), (∀ b, Ready v U (credit w a (p*f) b)) ∧
      ∀ z, Ready v Q z → Ready v U z := by
  obtain ⟨W,hpf,old⟩ := one_step .mul hp hf
  obtain ⟨U,hu,old'⟩ := one_step .add (old _ (hw a)) hpf
  refine ⟨U,?_,fun z hz => old' _ (old z hz)⟩
  intro b
  by_cases e : a = b
  · subst b
    simpa [credit,Op.run] using hu
  · simpa [credit,e] using old' _ (old _ (hw b))

def left (o : Op) (b : Poly n) : Poly n := if o = .mul then b else 1

def right (o : Op) (a : Poly n) : Poly n := if o = .mul then a else if o = .sub then -1 else 1

lemma chain (o : Op) (a b p : Poly n) (i : Fin n) :
    p * pderiv i (o.run a b) =
      p * left o b * pderiv i a + p * right o a * pderiv i b := by
  cases o <;> simp [Op.run,left,right,pderiv_mul] <;> ring
