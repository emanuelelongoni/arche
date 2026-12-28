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
  cases o <;> simp [Op.run,left,right] <;> ring

lemma remove_last (P : Prog (Fin n) ℝ s) (o : Op) (a b : Wire n s)
    (w : Wire n (s+1) → Poly n) (i : Fin n) :
    let p := w (.value (Fin.last s))
    let u := fun c : Wire n s => w (c.lift 1)
    total (P.step o a b) w i =
      total P (credit (credit u a (p * left o (valOf P b))) b (p * right o (valOf P a))) i := by
  dsimp only
  rw [total_credit,total_credit]
  unfold total
  rw [Fin.sum_univ_castSucc]
  simp only [value_castSucc,value_last,chain,Src.lift,valOf]
  simp only [add_assoc]
  rfl

lemma val_old (P : Prog (Fin n) ℝ s) (o : Op) (a b c : Wire n s) :
    valOf (P.step o a b) (c.lift 1) = valOf P c := by
  cases c with
  | value j => exact value_castSucc _ _ _ _ _ _ _
  | _ => rfl

/-- Process the last instruction first. Two successive credits also handle
an instruction with identical operands. Multiplication by ±1 is allowed,
so exactly four instructions suffice for every kind of step. -/
lemma unwind (P : Prog (Fin n) ℝ s) (v : I → Poly n) (Q : Prog I ℝ k)
    (w : Wire n s → Poly n) (saved : ∀ a, Ready v Q (valOf P a))
    (priced : ∀ a, Ready v Q (w a)) :
    ∃ U : Prog I ℝ (k + 4*s), ∀ i, Ready v U (total P w i) := by
  induction P generalizing k with
  | nil =>
    exact ⟨Q,fun i => by simpa [total] using priced (.input i)⟩
  | @step s P o a b ih =>
    let p := w (.value (Fin.last s))
    let u := fun c : Wire n s => w (c.lift 1)
    have old : ∀ c, Ready v Q (valOf P c) := fun c => by
      rw [← val_old P o a b c]
      exact saved _
    have hl : Ready v Q (left o (valOf P b)) := by
      unfold left
      split
      · exact old b
      · simpa using constant v Q 1
    have hr : Ready v Q (right o (valOf P a)) := by
      unfold right
      split
      · exact old a
      split
      · simpa using constant v Q (-1)
      · simpa using constant v Q 1
    have hp : Ready v Q p := priced _
    obtain ⟨A,ha,keep⟩ := credit_steps u a (fun c => priced _) hp hl
    obtain ⟨B,hb,keep'⟩ := credit_steps _ b ha (keep _ hp) (keep _ hr)
    obtain ⟨U,hu⟩ := ih B _ (fun c => keep' _ (keep _ (old c))) hb
    rw [show k + 4*(s+1) = k+2+2+4*s by omega]
    refine ⟨U,fun i => ?_⟩
    rw [remove_last]
    exact hu i

theorem symbolic (P : Prog (Fin n) ℝ s) (a : Wire n s) :
    ∃ Q : Prog (Wire n s) ℝ (4*s), ∃ out : Fin n → Src (Wire n s) ℝ (4*s),
      ∀ i, (out i).read C (valOf P) (Q.value C (valOf P)) = pderiv i (valOf P a) := by
  let w := credit (fun _ => 0) a 1
  have hw : ∀ c, Ready (valOf P) .nil (w c) := by
    intro c
    simp only [w,credit,zero_add]
    split
    · simpa using constant (valOf P) .nil 1
    · simpa using constant (valOf P) .nil 0
  have h := unwind P (valOf P) .nil w (fun c => ⟨.input c,rfl⟩) hw
  rw [zero_add] at h
  obtain ⟨U,hu⟩ := h
  refine ⟨U,fun i => (hu i).choose,fun i => ?_⟩
  rw [(hu i).choose_spec]
  simp [w,total_credit,show total P (fun _ => 0) i = 0 by simp [total]]

lemma eval_value (x : Fin n → ℝ) (P : Prog (Fin n) ℝ s) (j : Fin s) :
    eval x (P.value C X j) = P.value id x j := by
  induction P with
  | nil => exact j.elim0
  | @step s P o a b ih =>
    have read (c : Wire n s) : eval x (valOf P c) = c.read id x (P.value id x) := by
      cases c with
      | value l => exact ih l
      | _ => simp [valOf,Src.read]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · rw [value_last,value_last,← read a,← read b]
      cases o <;> simp [Op.run,valOf]
    · rw [value_castSucc,value_castSucc,ih]

lemma eval_read (x : Fin n → ℝ) (P : Prog (Fin n) ℝ s) (a : Wire n s) :
    eval x (valOf P a) = a.read id x (P.value id x) := by
  cases a with
  | value l => exact eval_value x P l
  | _ => simp [valOf,Src.read]

lemma derivative (x : Fin n → ℝ) (i : Fin n) (R : Poly n) :
    HasDerivAt (fun t => eval (Function.update x i t) R) (eval x (pderiv i R)) (x i) := by
  induction R using MvPolynomial.induction_on with
  | C a => simpa using (hasDerivAt_const (x i) a)
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p j hp =>
    have h : HasDerivAt (fun t => Function.update x i t j)
        (eval x (pderiv i (X j))) (x i) := by
      by_cases hj : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      · simpa [Function.update_of_ne hj,pderiv_X_of_ne hj] using
          hasDerivAt_const (x i) (x j)
    simpa [pderiv_mul, add_comm,mul_comm] using! hp.mul h

/-- All input derivatives are simultaneous outputs of one suffix of length 4s.
The graft allows access to all old operands, without recomputing them. -/
theorem certificate (P : Prog (Fin n) ℝ s) (a : Wire n s) :
    ∃ Q : Prog (Wire n s) ℝ (4*s), ∃ out : Fin n → Src (Wire n s) ℝ (4*s),
      ∀ i, let b := (out i).graft id
           let program := P.graft id Q
           valOf program b = pderiv i (valOf P a) ∧
           ∀ x : Fin n → ℝ,
             HasDerivAt (fun t => a.read id (Function.update x i t)
               (P.value id (Function.update x i t)))
               (b.read id x (program.value id x)) (x i) := by
  obtain ⟨Q,out,h⟩ := symbolic P a
  refine ⟨Q,out,fun i => ?_⟩
  have he : valOf (P.graft id Q) ((out i).graft id) = pderiv i (valOf P a) := by
    unfold valOf
    rw [read_graft]
    exact h i
  refine ⟨he,fun x => ?_⟩
  simp_rw [← eval_read,he]
  exact derivative x i _
end
end Arche.Lessons.Astra.ClaimsForgetting1.Slopes
