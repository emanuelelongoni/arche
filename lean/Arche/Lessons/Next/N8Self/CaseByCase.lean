import Arche.Lessons.OrdinalsAndArithmetic.GoodsteinFunction
import Arche.Lessons.TypesAndTruth.SecondIncompleteness
import Arche.Lessons.Undecidable.Listable

/-!
# Every case can be proved, the whole cannot

A theory `T` is a set of sentences in the language of `PA` with a symbol for each way to build a
primitive recursive function. The file first shows what the prose takes as known: a program can
list what follows from axioms that a program can list, and it can list the axioms of `PA`.
-/

noncomputable section
namespace Arche.Lessons.Next.N8Self.CaseByCase
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Recognise
open Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.TypesAndTruth.FixedPoint
open Arche.Lessons.TypesAndTruth.SecondIncompleteness
open Arche.Lessons.Undecidable.Universal
open Arche.Lessons.Undecidable.Listable

attribute [local irreducible] rec2 nd hd tl neg srt sbt logS

/-! ### Symbols are programs -/

/-- The function of a symbol is primitive recursive. -/
lemma ev_primrec {k : ℕ} (s : Sym k) : Primrec s.ev := by
  induction s with
  | zero => exact Primrec.const 0
  | succ => exact Primrec.succ.comp (Primrec.fin_app.comp .id (.const 0))
  | proj i => exact Primrec.fin_app.comp .id (.const i)
  | comp f u hf hu =>
    exact hf.comp (Primrec.fin_curry.2 (Primrec₂.swap (Primrec.fin_curry₁.2 hu)))
  | @prec k g h hg hh =>
    have tl : Primrec (fun v : Fin (k + 1) → ℕ => Fin.tail v) :=
      Primrec.fin_curry.2 (Primrec₂.swap (Primrec.fin_curry₁.2
        fun i => Primrec.fin_app.comp .id (.const i.succ)))
    have st : Primrec₂ fun (v : Fin (k + 1) → ℕ) (p : ℕ × ℕ) =>
        h.ev (Fin.cons p.2 (Fin.cons p.1 (Fin.tail v))) := by
      refine hh.comp (Primrec.fin_curry.2 (Primrec₂.swap (Primrec.fin_curry₁.2 fun i => ?_)))
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · exact Primrec.snd.comp .snd
      · exact Primrec.fst.comp .snd
      · exact (Primrec.fin_app.comp (tl.comp .fst) (.const i)).of_eq fun _ => rfl
    refine (Primrec.nat_rec' (Primrec.fin_app.comp .id (.const 0)) (hg.comp tl) st).of_eq
      fun v => ?_
    simp only [id, Sym.ev]
    induction v 0 with
    | zero => rfl
    | succ n ih => rw [Undecidable.Ackermann.loop, ← ih]

lemma ev1 (s : Sym 1) : Primrec fun a => s.ev ![a] :=
  (ev_primrec s).comp (Primrec.fin_curry.2 (Primrec₂.swap (Primrec.fin_curry₁.2 fun i => by
    fin_cases i; exact .id)))
lemma ev2 (s : Sym 2) : Primrec₂ fun a b => s.ev ![a, b] :=
  (ev_primrec s).comp (Primrec.fin_curry.2 (Primrec₂.swap (Primrec.fin_curry₁.2 fun i => by
    fin_cases i
    · exact .fst
    · exact .snd)))

/-- Every primitive recursive function has a symbol. -/
lemma exists_symbol {f : ℕ → ℕ → ℕ → ℕ} (h : Primrec fun p : (ℕ × ℕ) × ℕ => f p.1.1 p.1.2 p.2) :
    ∃ s : Sym 3, ∀ a b c, s.ev ![a, b, c] = f a b c := by
  obtain ⟨s, hs⟩ := OrdinalsAndArithmetic.GoodsteinFunction.symbol
    (f := fun v : List.Vector ℕ 3 => f (v.get 0) (v.get 1) (v.get 2))
    (Nat.Primrec'.prim_iff.2 (h.comp (((Primrec.vector_get.comp .id (.const 0)).pair
      (Primrec.vector_get.comp .id (.const 1))).pair (Primrec.vector_get.comp .id (.const 2)))))
  refine ⟨s, fun a b c => ?_⟩
  have := hs (a ::ᵥ b ::ᵥ c ::ᵥ .nil)
  refine Eq.trans (congrArg s.ev (funext fun i => ?_)) this
  fin_cases i <;> rfl

/-! ### Lists that a program can make -/

lemma listed_or {S S' : ℕ → Prop} (h : Listed S) (h' : Listed S') : Listed fun x => S x ∨ S' x := by
  obtain ⟨R, ⟨d, r⟩, H⟩ := projectDomain (searchDomain h)
  obtain ⟨R', ⟨d', r'⟩, H'⟩ := projectDomain (searchDomain h')
  refine listProjection ⟨fun p => R p ∨ R' p, ⟨fun p => instDecidableOr, ?_⟩, fun x => ?_⟩
  · exact (Primrec.or.to_comp.comp r r').of_eq fun p => by simp
  · change S x ∨ S' x ↔ _
    rw [H, H', ← exists_or]

/-- The values `F(a, k)` for the pairs with `V(a, k) = 0`. -/
def Fam (F V : Sym 2) (c : ℕ) : Prop := ∃ a k, V.ev ![a, k] = 0 ∧ F.ev ![a, k] = c

lemma listed_fam (F V : Sym 2) : Listed (Fam F V) := by
  refine listProjection ⟨fun p => V.ev ![p.2.unpair.1, p.2.unpair.2] = 0 ∧
    F.ev ![p.2.unpair.1, p.2.unpair.2] = p.1, ?_, fun x => ?_⟩
  · have u1 : Primrec fun p : ℕ × ℕ => p.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp .snd)
    have u2 : Primrec fun p : ℕ × ℕ => p.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp .snd)
    exact PrimrecPred.computablePred (PrimrecPred.and
      (Primrec.eq.comp ((ev2 V).comp u1 u2) (.const 0))
      (Primrec.eq.comp ((ev2 F).comp u1 u2) .fst))
  · exact ⟨fun ⟨a, k, h⟩ => ⟨Nat.pair a k, by simpa using h⟩, fun ⟨t, h⟩ => ⟨_, _, h⟩⟩

/-! ### The numbers of the axioms of `PA` -/

/-- Bind `n` variables by `∀`. -/
def cl (n c : ℕ) : ℕ := (fun c => node 8 c 0)^[n] c
def clS : Sym 2 := .prec (.proj 0) (lam (a3 nod (.num 8) (x_ 0) .zero))
/-- Add the variables `0, …, k - 1` as arguments. -/
def va : ℕ → ℕ → ℕ
  | 0, b => b
  | k + 1, b => node 3 (va k b) (node 1 k 0)
def vaS : Sym 2 := .prec (.proj 0) (lam (a3 nod (.num 3) (x_ 0) (a3 nod (.num 1) (x_ 1) .zero)))

@[simp] lemma ev_clS (c : ℕ) : ∀ n, clS.ev ![n, c] = cl n c
  | 0 => rfl
  | n + 1 => by
    refine (ev_precS _ _ n ![c]).trans ?_
    rw [ev_lam]
    simp only [ev_a3, ev_x, ev_nod, ev_z, Tm.ev_num, Matrix.cons_val_zero]
    rw [cl, Function.iterate_succ_apply', ← cl, ← ev_clS c n]; rfl
@[simp] lemma ev_vaS (b : ℕ) : ∀ n, vaS.ev ![n, b] = va n b
  | 0 => rfl
  | n + 1 => by
    refine (ev_precS _ _ n ![b]).trans ?_
    rw [ev_lam]
    simp only [ev_a3, ev_x, ev_nod, ev_z, Tm.ev_num, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [va, ← ev_vaS b n]; rfl

lemma numb_close : ∀ (n : ℕ) (B : Fm Empty n), numb B.close = cl n (numb B)
  | 0, _ => rfl
  | n + 1, B => by rw [Fm.close, numb_close n, cl, cl, Function.iterate_succ_apply]; rfl

lemma args_va (b : ℕ) : ∀ k, args node 3 b k (fun i => node 1 i 0) = va k b
  | 0 => rfl
  | k + 1 => by rw [args, va, ← args_va b k]; rfl

lemma args_cons (b z : ℕ) : ∀ (k : ℕ) (f : Fin k → ℕ),
    args node 3 b (k + 1) (Fin.cons z f) = args node 3 (node 3 b z) k f
  | 0, _ => rfl
  | k + 1, f => by
    have h1 : (fun i : Fin (k + 1) => (Fin.cons z f : Fin (k + 2) → ℕ) i.castSucc) =
        Fin.cons z fun i => f i.castSucc := by
      funext i; refine Fin.cases rfl (fun i => ?_) i
      rw [← Fin.succ_castSucc]; simp
    have h2 : (Fin.cons z f : Fin (k + 2) → ℕ) (Fin.last (k + 1)) = f (Fin.last k) := by
      rw [← Fin.succ_last]; simp
    rw [args, h1, h2, args_cons b z k]; rfl

variable {n : ℕ}
lemma tmN_app {k : ℕ} (f : Sym k) (a : Fin k → Tm (Empty ⊕ Fin n)) :
    tmN (.app f a) = args node 3 (node 2 (symN f) 0) k fun i => tmN (a i) := rfl
lemma tmN_x (i : Fin n) : tmN (x_ i) = node 1 i 0 := rfl
lemma tmN_cons {k : ℕ} (z : Tm (Empty ⊕ Fin n)) (f : Fin k → Tm (Empty ⊕ Fin n)) :
    (fun i => tmN ((Fin.cons z f : Fin (k + 1) → _) i)) = Fin.cons (tmN z) fun i => tmN (f i) := by
  funext i; refine Fin.cases rfl (fun i => rfl) i
lemma numb_eq (s t : Tm (Empty ⊕ Fin n)) : numb (.eq s t) = node 4 (tmN s) (tmN t) := rfl
lemma numb_and (A B : Fm Empty n) : numb (.and A B) = node 6 (numb A) (numb B) := rfl

/-- Insert `t` for the variable `j`, where the later variables are moved by `d - 1`. The second
argument is the number of `(j, t, d)`. -/
def plS : Sym 2 := lam (a3 cond (a2 sub (a1 hd (x_ 1)) (x_ 0).succ) (a3 nod (.num 1) (x_ 0) .zero)
  (a3 cond (a2 eqt (x_ 0) (a1 hd (x_ 1))) (a1 hd (a1 tl (x_ 1)))
    (a3 nod (.num 1) (a2 add (a1 tl (a1 tl (x_ 1))) (a1 pred (x_ 0))) .zero)))
lemma ev_plS (a j t d : ℕ) : plS.ev ![a, D j (D t d)] =
    if a < j then node 1 a 0 else if a = j then t else node 1 (a - 1 + d) 0 := by
  simp [plS, Nat.sub_eq_zero_iff_le]
def pg (c j t d : ℕ) : ℕ := mv plS (D j (D t d)) c

lemma numb_plug {j d m : ℕ} (hm : m = j + d) (ι : Fin j → Fin m) (hι : ∀ i, (ι i : ℕ) = i)
    (A : Fm Empty (j + 1)) (u : Tm (Empty ⊕ Fin m)) :
    numb (A.sub (plug ι u)) = pg (numb A) j (tmN u) d := by
  refine mv_fm A (fun i => ?_) fun i => ?_
  · rw [ev_plS]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [plug]
    · simp only [plug, Fin.lastCases_castSucc, Fin.val_castSucc, i.2, ite_true, tmN_x, hι]
  · rw [ev_plS, ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega

/-- The value at the tree of `f, u₁, …, uᵣ` is the number of `f(u₁(x), …, uᵣ(x))`. -/
def rsS : Sym 2 := rec2 (lam (a3 cond (a2 eqt (x_ 0) (.num 14))
  (a3 nod (.num 3) (x_ 3) (a2 vaS (x_ 5) (a3 nod (.num 2) (x_ 2) .zero)))
  (a3 nod (.num 2) (x_ 2) .zero)))
lemma ev_rsS (k s : ℕ) : ∀ (r : ℕ) (u : Fin r → ℕ), rsS.ev ![args node 14 (node 13 k s) r u, k] =
    args node 3 (node 2 s 0) r fun i => va k (node 2 (u i) 0)
  | 0, _ => by simp only [args]; rw [rsS, rec2_node]; simp
  | r + 1, u => by
    simp only [args]; rw [← ev_rsS k s r, rsS, rec2_node]; simp

/-- The first argument is the number of a symbol with the tag `t`, the second its arity. -/
def isS (t : ℕ) : Sym 2 := lam (pl (pl (eqn (kd (a1 srt (x_ 0))) 1)
  (a2 eqt (vr (a1 srt (x_ 0))) (x_ 1))) (eqn (a1 hd (x_ 0)) t))
lemma ev_isS (t c k : ℕ) : (isS t).ev ![c, k] = 0 ↔ (∃ f : Sym k, symN f = c) ∧ H c = t := by
  have : (isS t).ev ![c, k] = 0 ↔ (kk (sr c) = 1 ∧ kv (sr c) = k) ∧ H c = t := by
    simp [isS, sr]
  rw [this]
  refine and_congr ⟨fun ⟨h, h'⟩ => h' ▸ (good c).1 h, ?_⟩ Iff.rfl
  rintro ⟨f, rfl⟩; rw [sr_sym]; simp

/-- The first argument is the number of a formula with `j + 1` variables. -/
def isF : Sym 2 := lam (pl (eqn (kd (a1 srt (x_ 0))) 4) (a2 sub (x_ 1).succ (vr (a1 srt (x_ 0)))))
lemma ev_isF (c j : ℕ) : isF.ev ![c, j] = 0 ↔ ∃ A : Fm Empty (j + 1), numb A = c := by
  rw [← is_code]; simp [isF, sr, Nat.sub_eq_zero_iff_le]
/-- It is moreover an equation or a negated equation. -/
def isL : Sym 2 := lam (pl (a2 isF (x_ 0) (x_ 1))
  (a3 cond (eqn (a1 hd (x_ 0)) 4) .zero (eqn (a1 hd (x_ 0)) 5)))
lemma ev_isL (c j : ℕ) : isL.ev ![c, j] = 0 ↔ ∃ A : Fm Empty (j + 1), A.IsLit ∧ numb A = c := by
  have : isL.ev ![c, j] = 0 ↔ isF.ev ![c, j] = 0 ∧ (H c = 4 ∨ H c = 5) := by
    simp only [isL, ev_lam, ev_pl, ev_a2, ev_x, ev_a3, ev_cond, ev_eqn, ev_z, ev_a1, ev_hd,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_eq_zero_iff]
    refine and_congr Iff.rfl ?_
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [this, ev_isF]
  constructor
  · rintro ⟨⟨A, rfl⟩, h⟩
    refine ⟨A, ?_, rfl⟩
    cases A with
    | eq s t => trivial
    | ne s t => trivial
    | and A B => exact absurd h (by rw [show H (numb (.and A B)) = 6 from H_node _ _ _]; decide)
    | or A B => exact absurd h (by rw [show H (numb (.or A B)) = 7 from H_node _ _ _]; decide)
    | all A => exact absurd h (by rw [show H (numb (.all A)) = 8 from H_node _ _ _]; decide)
    | ex A => exact absurd h (by rw [show H (numb (.ex A)) = 9 from H_node _ _ _]; decide)
  · rintro ⟨A, h, rfl⟩
    refine ⟨⟨A, rfl⟩, ?_⟩
    cases A with
    | eq s t => exact .inl (H_node _ _ _)
    | ne s t => exact .inr (H_node _ _ _)
    | _ => exact h.elim

section terms
variable {X : Type} (e : X → ℕ)
def vT (i : Tm X) : Tm X := a3 nod (.num 1) i .zero
def fT (c : Tm X) : Tm X := a3 nod (.num 2) c .zero
def sT (c : Tm X) : Tm X := a3 nod (.num 3) (.num (node 2 (symN .succ) 0)) c
def pT (c j t : Tm X) (d : ℕ) : Tm X := a2 (mapv plS) c (a2 nd j (a2 nd t (.num d)))
def z0 : ℕ := node 2 (symN .zero) 0
@[simp] lemma ev_vT (i : Tm X) : (vT i).ev e = node 1 (i.ev e) 0 := by simp [vT]
@[simp] lemma ev_fT (i : Tm X) : (fT i).ev e = node 2 (i.ev e) 0 := by simp [fT]
@[simp] lemma ev_sT (i : Tm X) : (sT i).ev e = node 3 (node 2 (symN .succ) 0) (i.ev e) := by
  simp [sT]
@[simp] lemma ev_pT (c j t : Tm X) (d : ℕ) :
    (pT c j t d).ev e = pg (c.ev e) (j.ev e) (t.ev e) d := by
  simp only [pT, ev_a2, Tm.ev_num]; rfl
end terms

/-- The axioms that define the symbols, for the number of a symbol and its arity. -/
def F1 : Sym 2 := lam (a2 clS (x_ 1) (a3 nod (.num 4) (a2 vaS (x_ 1) (fT (x_ 0))) (vT (p2 (x_ 0)))))
def F2 : Sym 2 := lam (a2 clS (x_ 1) (a3 nod (.num 4) (a2 vaS (x_ 1) (fT (x_ 0)))
  (a2 rsS (p1 (x_ 0)) (x_ 1))))
def F3 : Sym 2 := lam (let k := a1 pred (x_ 1); a2 clS k (a3 nod (.num 4)
  (a2 vaS k (a3 nod (.num 3) (fT (x_ 0)) (.num z0))) (a2 vaS k (fT (p1 (x_ 0))))))
def F4 : Sym 2 := lam (let k := a1 pred (x_ 1); a2 clS (x_ 1) (a3 nod (.num 4)
  (a2 vaS k (a3 nod (.num 3) (fT (x_ 0)) (sT (vT k))))
  (a2 vaS k (a3 nod (.num 3) (a3 nod (.num 3) (fT (p2 (x_ 0)))
    (a2 vaS k (a3 nod (.num 3) (fT (x_ 0)) (vT k)))) (vT k)))))
/-- Equality and induction, for the numbers of a formula and of its last variable. -/
def F5 : Sym 2 := lam (let j := x_ 1; a2 clS j.succ.succ (a2 impS (a3 nod (.num 6)
  (a3 nod (.num 4) (vT j) (vT j.succ)) (pT (x_ 0) j (vT j) 2)) (pT (x_ 0) j (vT j.succ) 2)))
def F6 : Sym 2 := lam (let j := x_ 1; a2 clS j (a2 impS (a3 nod (.num 6) (pT (x_ 0) j (.num z0) 0)
  (a3 nod (.num 8) (a2 impS (x_ 0) (pT (x_ 0) j (sT (vT j)) 1)) .zero))
  (a3 nod (.num 8) (x_ 0) .zero)))

/-- The number of an axiom of `PA`. -/
def AxN (c : ℕ) : Prop := ∃ A : Fm Empty 0, numb A = c ∧ IsAxiom A
/-- The three axioms that stand alone. -/
def lone : Fin 3 → Fm Empty 0 := ![Fm.close 1 (.eq (x_ 0) (x_ 0)), Fm.close 1 (.ne (x_ 0).succ .zero),
  Fm.close 2 (.imp (.eq (x_ 0).succ (x_ 1).succ) (.eq (x_ 0) (x_ 1)))]
def loneF (i : Fin 3) : Sym 2 := lam (.num (numb (lone i)))
def zz : Sym 2 := lam .zero

lemma f1 {k : ℕ} (i : Fin k) : F1.ev ![symN (.proj i), k] =
    numb (Fm.close k (.eq (.app (.proj i) x_) (x_ i) : Fm Empty k)) := by
  rw [numb_close, numb_eq, tmN_app]; simp only [tmN_x, args_va]
  have : P2 (symN (.proj i)) = i := P2_node 12 k i
  simp only [F1, ev_lam, ev_a2, ev_a3, ev_x, ev_clS, ev_vaS, ev_nod, ev_fT, ev_vT, p2, ev_a1, ev_tl,
    Tm.ev_num, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← P2, this]
lemma f2 {k r : ℕ} (f : Sym r) (u : Fin r → Sym k) : F2.ev ![symN (.comp f u), k] =
    numb (Fm.close k (.eq (.app (.comp f u) x_) (.app f fun j => .app (u j) x_) : Fm Empty k)) := by
  rw [numb_close, numb_eq, tmN_app, tmN_app]; simp only [tmN_app, tmN_x, args_va]
  have : P1 (symN (.comp f u)) = args node 14 (node 13 k (symN f)) r fun j => symN (u j) :=
    P1_node 15 _ 0
  simp only [F2, ev_lam, ev_a2, ev_a3, ev_x, ev_clS, ev_vaS, ev_nod, ev_fT, p1, ev_a1, ev_tl, ev_hd,
    Tm.ev_num, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← P1, this, ev_rsS]
lemma f3 {k : ℕ} (g : Sym k) (h : Sym (k + 2)) : F3.ev ![symN (.prec g h), k + 1] =
    numb (Fm.close k (.eq (.app (.prec g h) (Fin.cons .zero x_)) (.app g x_) : Fm Empty k)) := by
  rw [numb_close, numb_eq, tmN_app, tmN_app, tmN_cons, args_cons]; simp only [tmN_x, args_va]
  have : P1 (symN (.prec g h)) = symN g := P1_node 16 _ _
  simp only [F3, ev_lam, ev_a2, ev_a3, ev_x, ev_clS, ev_vaS, ev_nod, ev_fT, p1, ev_a1, ev_tl, ev_hd,
    ev_pred, Tm.ev_num, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]
  rw [← P1, this]; rfl
lemma f4 {k : ℕ} (g : Sym k) (h : Sym (k + 2)) : F4.ev ![symN (.prec g h), k + 1] =
    numb (Fm.close (k + 1) (.eq
        (.app (.prec g h) (Fin.cons (x_ (Fin.last k)).succ fun j => x_ j.castSucc))
        (.app h (Fin.cons
          (.app (.prec g h) (Fin.cons (x_ (Fin.last k)) fun j => x_ j.castSucc))
          (Fin.cons (x_ (Fin.last k)) fun j => x_ j.castSucc))) : Fm Empty (k + 1))) := by
  rw [numb_close, numb_eq, tmN_app, tmN_app, tmN_cons, args_cons, tmN_cons, args_cons, tmN_cons,
    args_cons, tmN_app, tmN_cons, args_cons]
  simp only [tmN_x, Fin.val_castSucc, args_va, tmN_succ, Fin.val_last]
  have : P2 (symN (.prec g h)) = symN h := P2_node 16 _ _
  simp only [F4, ev_lam, ev_a2, ev_a3, ev_x, ev_clS, ev_vaS, ev_nod, ev_fT, ev_vT, ev_sT, p2, ev_a1,
    ev_tl, ev_pred, Tm.ev_num, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]
  rw [← P2, this]
lemma f5 {j : ℕ} (A : Fm Empty (j + 1)) : F5.ev ![numb A, j] = numb (Fm.close (j + 2)
      (.imp (.and (.eq (x_ (Fin.last j).castSucc) (x_ (Fin.last (j + 1))))
          (A.sub (plug (fun i => i.castSucc.castSucc) (x_ (Fin.last j).castSucc))))
        (A.sub (plug (fun i => i.castSucc.castSucc) (x_ (Fin.last (j + 1))))))) := by
  rw [numb_close, numb_imp, numb_and, numb_eq, numb_plug (d := 2) rfl _ fun _ => rfl,
    numb_plug (d := 2) rfl _ fun _ => rfl]
  simp only [F5, ev_lam, ev_a2, ev_a3, ev_x, ev_clS, ev_nod, ev_vT, ev_pT, ev_S, ev_impS,
    Tm.ev_num, Matrix.cons_val_zero, Matrix.cons_val_one, tmN_x, Fin.val_castSucc, Fin.val_last]
lemma f6 {j : ℕ} (A : Fm Empty (j + 1)) : F6.ev ![numb A, j] = numb (Fm.close j
      (.imp (.and (A.sub (plug id .zero))
          (.all (.imp A (A.sub (plug Fin.castSucc (x_ (Fin.last j)).succ)))))
        (.all A))) := by
  rw [numb_close, numb_imp, numb_and, numb_all, numb_all, numb_imp,
    numb_plug (d := 0) rfl id fun _ => rfl, numb_plug (d := 1) rfl _ fun _ => rfl]
  simp only [F6, ev_lam, ev_a2, ev_a3, ev_x, ev_clS, ev_nod, ev_vT, ev_pT, ev_sT, ev_z, ev_impS,
    Tm.ev_num, Matrix.cons_val_zero, Matrix.cons_val_one, tmN_x, Fin.val_last, tmN_succ, tmN_zero,
    z0]

/-- A program can list the axioms of `PA`. -/
lemma listed_ax : Listed AxN := by
  have e : AxN = fun c => (Fam (loneF 0) zz c ∨ Fam (loneF 1) zz c ∨ Fam (loneF 2) zz c) ∨
      (Fam F1 (isS 12) c ∨ Fam F2 (isS 15) c) ∨ (Fam F3 (isS 16) c ∨ Fam F4 (isS 16) c) ∨
      Fam F5 isL c ∨ Fam F6 isF c := by
    have lo : ∀ i c, Fam (loneF i) zz c ↔ numb (lone i) = c := fun i c => by
      simp [Fam, loneF, zz]
    funext c
    refine propext ⟨?_, ?_⟩
    · rintro ⟨_, rfl, n, B, h, rfl⟩
      simp only [lo]
      have q : ∀ {k} (f : Sym k) t, H (symN f) = t → (isS t).ev ![symN f, k] = 0 :=
        fun f t h => (ev_isS _ _ _).2 ⟨⟨f, rfl⟩, h⟩
      cases h with
      | refl => exact .inl (.inl rfl)
      | succ_ne => exact .inl (.inr (.inl rfl))
      | succ_inj => exact .inl (.inr (.inr rfl))
      | proj i => exact .inr (.inl (.inl ⟨_, _, q (.proj i) 12 (H_node 12 _ _), f1 i⟩))
      | comp f u =>
        exact .inr (.inl (.inr ⟨_, _, q (.comp f u) 15 (H_node 15 _ _), f2 f u⟩))
      | prec_zero g h =>
        exact .inr (.inr (.inl (.inl ⟨_, _, q (.prec g h) 16 (H_node 16 _ _), f3 g h⟩)))
      | prec_succ g h =>
        exact .inr (.inr (.inl (.inr ⟨_, _, q (.prec g h) 16 (H_node 16 _ _), f4 g h⟩)))
      | subst A hA =>
        exact .inr (.inr (.inr (.inl ⟨_, _, (ev_isL _ _).2 ⟨A, hA, rfl⟩, f5 A⟩)))
      | ind A => exact .inr (.inr (.inr (.inr ⟨_, _, (ev_isF _ _).2 ⟨A, rfl⟩, f6 A⟩)))
    · -- a symbol is recognised by its tag
      have t12 : ∀ {k} (f : Sym k), H (symN f) = 12 → ∃ i, f = .proj i := by
        intro k f h
        cases f with
        | proj i => exact ⟨i, rfl⟩
        | zero => exact absurd ((H_node 10 _ _).symm.trans h) (by decide)
        | succ => exact absurd ((H_node 11 _ _).symm.trans h) (by decide)
        | comp f u => exact absurd ((H_node 15 _ _).symm.trans h) (by decide)
        | prec f u => exact absurd ((H_node 16 _ _).symm.trans h) (by decide)
      have t15 : ∀ {k} (f : Sym k), H (symN f) = 15 →
          ∃ (r : ℕ) (g : Sym r) (u : Fin r → Sym k), f = .comp g u := by
        intro k f h
        cases f with
        | comp f u => exact ⟨_, f, u, rfl⟩
        | zero => exact absurd ((H_node 10 _ _).symm.trans h) (by decide)
        | succ => exact absurd ((H_node 11 _ _).symm.trans h) (by decide)
        | proj i => exact absurd ((H_node 12 _ _).symm.trans h) (by decide)
        | prec f u => exact absurd ((H_node 16 _ _).symm.trans h) (by decide)
      have t16 : ∀ {k} (f : Sym k), H (symN f) = 16 → ∃ (j : ℕ) (g : Sym j) (u : Sym (j + 2)),
          k = j + 1 ∧ symN f = symN (.prec g u) := by
        intro k f h
        cases f with
        | prec g u => exact ⟨_, g, u, rfl, rfl⟩
        | zero => exact absurd ((H_node 10 _ _).symm.trans h) (by decide)
        | succ => exact absurd ((H_node 11 _ _).symm.trans h) (by decide)
        | proj i => exact absurd ((H_node 12 _ _).symm.trans h) (by decide)
        | comp f u => exact absurd ((H_node 15 _ _).symm.trans h) (by decide)
      simp only [lo]
      rintro ((h | h | h) | (⟨a, k, v, rfl⟩ | ⟨a, k, v, rfl⟩) | (⟨a, k, v, rfl⟩ | ⟨a, k, v, rfl⟩) |
        ⟨a, k, v, rfl⟩ | ⟨a, k, v, rfl⟩)
      · exact ⟨_, h, _, _, .refl, rfl⟩
      · exact ⟨_, h, _, _, .succ_ne, rfl⟩
      · exact ⟨_, h, _, _, .succ_inj, rfl⟩
      · obtain ⟨⟨f, rfl⟩, h⟩ := (ev_isS _ _ _).1 v
        obtain ⟨i, rfl⟩ := t12 f h
        exact ⟨_, (f1 i).symm, _, _, .proj i, rfl⟩
      · obtain ⟨⟨f, rfl⟩, h⟩ := (ev_isS _ _ _).1 v
        obtain ⟨r, g, u, rfl⟩ := t15 f h
        exact ⟨_, (f2 g u).symm, _, _, .comp g u, rfl⟩
      · obtain ⟨⟨f, rfl⟩, h⟩ := (ev_isS _ _ _).1 v
        obtain ⟨j, g, u, rfl, e⟩ := t16 f h
        exact ⟨_, (e ▸ f3 g u).symm, _, _, .prec_zero g u, rfl⟩
      · obtain ⟨⟨f, rfl⟩, h⟩ := (ev_isS _ _ _).1 v
        obtain ⟨j, g, u, rfl, e⟩ := t16 f h
        exact ⟨_, (e ▸ f4 g u).symm, _, _, .prec_succ g u, rfl⟩
      · obtain ⟨A, hA, rfl⟩ := (ev_isL _ _).1 v
        exact ⟨_, (f5 A).symm, _, _, .subst A hA, rfl⟩
      · obtain ⟨A, rfl⟩ := (ev_isF _ _).1 v
        exact ⟨_, (f6 A).symm, _, _, .ind A, rfl⟩
  rw [e]
  have l := listed_fam
  exact listed_or (listed_or (l _ _) (listed_or (l _ _) (l _ _)))
    (listed_or (listed_or (l _ _) (l _ _)) (listed_or (listed_or (l _ _) (l _ _))
      (listed_or (l _ _) (l _ _))))

/-! ### The theorems of a theory -/

/-- The number of a sentence with the property `T`. -/
def Num (T : Fm Empty 0 → Prop) (c : ℕ) : Prop := ∃ A, numb A = c ∧ T A
/-- A program can list the sentences that `T` proves. -/
def CanList (T : Fm Empty 0 → Prop) : Prop := Listed (Num (Proves T))
/-- A program can recognise the axioms of `T`. -/
def Recognisable (T : Fm Empty 0 → Prop) : Prop := ComputablePred (Num T)

lemma num_iff {T : Fm Empty 0 → Prop} (A : Fm Empty 0) : Num T (numb A) ↔ T A :=
  ⟨fun ⟨_, h, hB⟩ => numb_inj h ▸ hB, fun h => ⟨A, rfl, h⟩⟩

/-- `isLg` is `0` exactly at the numbers of the logical axioms. -/
def isLg : Sym 2 := lam (pl (pl (eqn (kd (a1 srt (x_ 0))) 4) (vr (a1 srt (x_ 0)))) (a1 logS (x_ 0)))
lemma listed_log : Listed (Num (Lg (P := Empty) (l := 0))) := by
  have : Num (Lg (P := Empty) (l := 0)) = Fam (lam (x_ 0)) isLg := by
    funext c
    have e : ∀ k, isLg.ev ![c, k] = 0 ↔ (kk (sr c) = 4 ∧ kv (sr c) ≤ 0) ∧ logS.ev ![c] = 0 :=
      fun k => by simp [isLg, sr]
    refine propext ⟨?_, ?_⟩
    · rintro ⟨A, rfl, h⟩
      exact ⟨numb A, 0, (e 0).2 ⟨(is_code _ _).2 ⟨A, rfl⟩, (logS_iff A).2 h⟩, by simp⟩
    · rintro ⟨a, k, h, h'⟩
      simp only [ev_lam, ev_x, Matrix.cons_val_zero] at h'
      subst h'
      obtain ⟨h1, h2⟩ := (e k).1 h
      obtain ⟨A, rfl⟩ := (is_code _ _).1 h1
      exact ⟨A, rfl, (logS_iff A).1 h2⟩
  rw [this]; exact listed_fam _ _

/-- One step of a growing list of theorems: the axiom `e(a)` is added, or, if the rule can be
applied to the entries `i` and `j`, its result. Here `n` is the number of `(a, (i, j))`. -/
def grow (e : ℕ → ℕ) (n : ℕ) (l : List ℕ) : List ℕ :=
  let x := (l[n.unpair.2.unpair.1]?).getD (e 0)
  let y := (l[n.unpair.2.unpair.2]?).getD (e 0)
  (l ++ [e n.unpair.1]) ++ [if x = im y (P2 x) then P2 x else e 0]
def stage (e : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => grow e n (stage e n)

lemma stage_computable {e : ℕ → ℕ} (he : Computable e) : Computable (stage e) := by
  have hP : Primrec P2 := (ev1 (lam (p2 (x_ 0)))).of_eq fun c => by simp [p2, P2]
  have him : Primrec₂ im := (ev2 impS).of_eq fun a b => ev_impS a b
  have hg : Computable₂ fun (_ : ℕ) (p : ℕ × List ℕ) => grow e p.1 p.2 := by
    have n1 : Computable fun q : ℕ × ℕ × List ℕ => q.2.1 := .comp .fst .snd
    have l1 : Computable fun q : ℕ × ℕ × List ℕ => q.2.2 := .comp .snd .snd
    have u2 : Computable fun q : ℕ × ℕ × List ℕ => q.2.1.unpair.2.unpair :=
      Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp n1))
    have x : Computable fun q : ℕ × ℕ × List ℕ => (q.2.2[q.2.1.unpair.2.unpair.1]?).getD (e 0) :=
      Computable.option_getD (Computable.list_getElem?.comp l1 (Computable.fst.comp u2)) (.const _)
    have y : Computable fun q : ℕ × ℕ × List ℕ => (q.2.2[q.2.1.unpair.2.unpair.2]?).getD (e 0) :=
      Computable.option_getD (Computable.list_getElem?.comp l1 (Computable.snd.comp u2)) (.const _)
    refine Computable.list_concat.comp (Computable.list_concat.comp l1
      (he.comp (Computable.fst.comp (Computable.unpair.comp n1)))) ?_
    have c := (Primrec.eq (α := ℕ)).decide.to_comp.comp x
      (him.to_comp.comp y (hP.to_comp.comp x))
    exact (Computable.cond c (hP.to_comp.comp x) (.const (e 0))).of_eq fun q => by
      by_cases h : (q.2.2[q.2.1.unpair.2.unpair.1]?).getD (e 0) =
        im ((q.2.2[q.2.1.unpair.2.unpair.2]?).getD (e 0))
          (P2 ((q.2.2[q.2.1.unpair.2.unpair.1]?).getD (e 0)))
      · rw [ite_eq_left h, decide_eq_true h]; rfl
      · rw [ite_eq_right h, decide_eq_false h]; rfl
  refine (Computable.nat_rec .id (.const []) hg).of_eq fun n => ?_
  simp only [id]
  induction n with
  | zero => rfl
  | succ n ih => rw [stage, ← ih]

/-- If a program can list the axioms, it can list the theorems. -/
lemma canList {T : Fm Empty 0 → Prop} (pa : ∀ E, IsAxiom E → T E) (h : Listed (Num T)) :
    CanList T := by
  have hs : Listed fun c => Num (Lg (P := Empty) (l := 0)) c ∨ Num T c := listed_or listed_log h
  obtain h0 | ⟨e, he, H⟩ := hs
  · exact absurd (.inr ((num_iff (lone 0)).2 (pa _ ⟨_, _, .refl, rfl⟩))) (h0 (numb (lone 0)))
  have ax : ∀ n, ∃ A, Hil {B | T B} A ∧ numb A = e n := fun n => by
    rcases (H (e n)).2 ⟨n, rfl⟩ with ⟨A, h, hA⟩ | ⟨A, h, hA⟩
    · exact ⟨A, .log hA, h⟩
    · exact ⟨A, .mem hA, h⟩
  -- the lists contain only theorems
  have sound : ∀ n, ∀ c ∈ stage e n, ∃ A, Hil {B | T B} A ∧ numb A = c := by
    intro n
    induction n with
    | zero => intro c hc; cases hc
    | succ n ih =>
      have get : ∀ i : ℕ, ∃ A, Hil {B | T B} A ∧ numb A = ((stage e n)[i]?).getD (e 0) := fun i => by
        cases h : (stage e n)[i]? with
        | none => exact ax 0
        | some c => exact ih c (List.mem_of_getElem? h)
      intro c hc
      simp only [stage, grow, List.mem_append, List.mem_singleton] at hc
      rcases hc with (hc | rfl) | rfl
      · exact ih c hc
      · exact ax _
      · split_ifs with h
        · obtain ⟨A, hA, eA⟩ := get n.unpair.2.unpair.1
          obtain ⟨B, hB, eB⟩ := get n.unpair.2.unpair.2
          rw [← eA, ← eB] at h
          obtain ⟨C, D, rfl, h3, h4⟩ := inv_or h
          rw [← eA, numb_or, P2_node]
          rw [numb_or, P2_node, ← numb_or, ← numb_imp] at h
          rw [numb_inj h] at hA
          exact ⟨D, .mp hA hB, rfl⟩
        · exact ax 0
  -- entries stay at their places
  have pre : ∀ {m n}, m ≤ n → stage e m <+: stage e n := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih =>
      exact ih.trans (by rw [stage, grow, List.append_assoc]; exact List.prefix_append _ _)
  have complete : ∀ A, Hil {B | T B} A → ∃ n, numb A ∈ stage e n := by
    have ax' : ∀ A : Fm Empty 0, Num (Lg (P := Empty) (l := 0)) (numb A) ∨ Num T (numb A) →
        ∃ n, numb A ∈ stage e n := fun A h => by
      obtain ⟨a, ha⟩ := (H _).1 h
      refine ⟨Nat.pair a 0 + 1, ?_⟩
      simp [stage, grow, ha]
    intro A h
    induction h with
    | log h => exact ax' _ (.inl ⟨_, rfl, h⟩)
    | mem h => exact ax' _ (.inr ⟨_, rfl, h⟩)
    | @mp A B _ _ i1 i2 =>
      obtain ⟨n, hn⟩ := i1; obtain ⟨m, hm⟩ := i2
      obtain ⟨i, hi⟩ : ∃ i : ℕ, (stage e n)[i]? = some (numb (.imp A B)) := List.mem_iff_getElem?.1 hn
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (stage e m)[j]? = some (numb A) := List.mem_iff_getElem?.1 hm
      let N := Nat.pair (max n m) (Nat.pair i j)
      have hN := Nat.left_le_pair (max n m) (Nat.pair i j)
      have at_ : ∀ {k l c : ℕ}, k ≤ N → (stage e k)[l]? = some c → (stage e N)[l]? = some c :=
        fun h h' => by
          obtain ⟨hl, h'⟩ := List.getElem?_eq_some_iff.1 h'
          exact List.getElem?_eq_some_iff.2 ⟨hl.trans_le (pre h).length_le,
            ((pre h).getElem hl).symm.trans h'⟩
      refine ⟨N + 1, ?_⟩
      have a := at_ ((le_max_left _ _).trans hN) hi
      have b := at_ ((le_max_right _ _).trans hN) hj
      simp only [stage, grow, List.mem_append, List.mem_singleton]
      right
      simp [N] at a b ⊢
      simp [a, b, numb_imp]
  refine listProjection ⟨fun p => p.1 ∈ stage e p.2, ?_, fun c => ?_⟩
  · obtain ⟨d, hd⟩ := PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ))
    exact ComputablePred.of_eq (p := fun p : ℕ × ℕ => ∃ a ∈ stage e p.2, a = p.1)
      ⟨fun p => d (stage e p.2, p.1), hd.to_comp.comp (((stage_computable he).comp .snd).pair .fst)⟩
      fun p => by simp
  · constructor
    · rintro ⟨A, rfl, hA⟩; exact complete A ((proves_iff pa A).1.1 hA)
    · rintro ⟨n, hn⟩
      obtain ⟨A, hA, eA⟩ := sound n c hn
      exact ⟨A, eA, (proves_iff pa A).1.2 hA⟩

/-- A program can list what `PA` proves. -/
lemma canList_pa : CanList IsAxiom := canList (fun _ h => h) listed_ax

lemma recognisable_canList {T : Fm Empty 0 → Prop} (pa : ∀ E, IsAxiom E → T E)
    (h : Recognisable T) : CanList T := canList pa (both.1 h).1

/-- Theorems of `PA` are theorems of `T`, and `T` proves what follows from its theorems. -/
lemma follows {T : Fm Empty 0 → Prop} (pa : ∀ E, IsAxiom E → T E) {A B : Fm Empty 0}
    (hA : Proves T A) (h : ∀ I : Mod, I.Holds A → I.Holds B) : Proves T B :=
  (proves_iff pa B).2.2 fun I hI => h I ((proves_iff pa A).2.1 hA I hI)

/-! ### The clock and the sentences `ν(e)` -/

/-- `C` is a function symbol for a clock of the numbering `φ`, with the properties of
`logic.diagonal.universal`. -/
structure Clock (C : Sym 3) : Prop where
  late : ∀ e x y, y ∈ φ e x → ∃ k, ∀ t ≥ k, C.ev ![e, x, t] = y + 1
  never : ∀ e x, ¬ (φ e x).Dom → ∀ t, C.ev ![e, x, t] = 0
  sound : ∀ e x t y, C.ev ![e, x, t] = y + 1 → y ∈ φ e x

lemma exists_clock : ∃ C : Sym 3, Clock C := by
  obtain ⟨h, h1, h2, h3, -⟩ := timed
  obtain ⟨C, hC⟩ := exists_symbol (f := fun e x t => clock ((e, x), t)) h
  exact ⟨C, ⟨by simpa [hC] using h1, by simpa [hC] using h2, by simpa [hC] using h3⟩⟩

/-- The sentence `C(e, e, t) = m`, with numerals. -/
def shows (C : Sym 3) (e t m : ℕ) : Fm Empty 0 := .eq (a3 C (.num e) (.num e) (.num t)) (.num m)
/-- The sentence `ν(e)`, which is `∀t C(e, e, t) = 0`. -/
def nu (C : Sym 3) (e : ℕ) : Fm Empty 0 := .all (.eq (a3 C (.num e) (.num e) (x_ 0)) .zero)

lemma holds_shows (C : Sym 3) (e t m : ℕ) (I : Mod) :
    I.Holds (shows C e t m) ↔ I.fn C ![I.num e, I.num e, I.num t] = I.num m := by
  simp only [Interp.Holds, shows, Interp.Sat, tm_a3, tm_num]
lemma holds_nu (C : Sym 3) (e : ℕ) (I : Mod) :
    I.Holds (nu C e) ↔ ∀ t, I.fn C ![I.num e, I.num e, t] = I.z := by
  simp only [Interp.Holds, nu, Interp.Sat, tm_a3, tm_num, tm_z]
  exact Iff.rfl
lemma true_nu (C : Sym 3) (e : ℕ) : N.Holds (nu C e) ↔ ∀ t, C.ev ![e, e, t] = 0 := by
  rw [holds_nu, N_num]; exact Iff.rfl

/-- A true equation `C(e, e, t) = m` between terms without variables is provable in `PA`, by
`logic.diagonal.fixed-point` (a). -/
lemma pa_shows {C : Sym 3} {e t m : ℕ} (h : C.ev ![e, e, t] = m) : PA (shows C e t m) :=
  part_a' _ _ (by simp only [val, ev_a3, Tm.ev_num, h])

/-- The number of `ν(e)` can be computed from `e`. -/
lemma nu_computable (C : Sym 3) : Computable fun e => numb (nu C e) := by
  let s : Sym 1 := lam (a3 nod (.num 8) (a3 nod (.num 4) (a3 nod (.num 3) (a3 nod (.num 3)
    (a3 nod (.num 3) (.num (node 2 (symN C) 0)) (a1 numS (x_ 0))) (a1 numS (x_ 0)))
    (.num (node 1 0 0))) (.num z0)) .zero)
  have hn : ∀ e, numS.ev ![e] = tmN (.num e : Tm (Empty ⊕ Fin 1)) := fun e => by
    have := numS_num (I := N) 1 e
    rwa [N_num, N_num] at this
  refine (ev1 s).to_comp.of_eq fun e => ?_
  simp only [s, ev_lam, ev_a3, ev_a1, ev_nod, Tm.ev_num, ev_x, ev_z, Matrix.cons_val_zero, hn]
  rfl

/-! ### The theorem -/

/-- `v` has the properties (a), (b) and (c) for the theory `T`. -/
structure Case (C : Sym 3) (T : Fm Empty 0 → Prop) (v : ℕ) : Prop where
  each : ∀ n, PA (shows C v n 0)
  isTrue : N.Holds (nu C v)
  whole : ¬ Proves T (nu C v)
  denial : (∀ A, Proves T A → N.Holds A) → ¬ Proves T (nu C v).neg

lemma exists_case {C : Sym 3} (hC : Clock C) {T : Fm Empty 0 → Prop}
    (pa : ∀ E, IsAxiom E → T E) (list : CanList T) (con : ¬ Proves T bot) : ∃ v, Case C T v := by
  -- Step 1: the program `v` waits for a proof of `ν(x)`
  obtain ⟨v, hv⟩ : ∃ v, ∀ x, (Proves T (nu C x) → 0 ∈ φ v x) ∧ ((φ v x).Dom → Proves T (nu C x)) := by
    obtain ⟨g, hg, H⟩ := searchDomain list
    obtain ⟨v, hv⟩ := indexOfPart
      ((hg.comp (nu_computable C)).map (Computable.const 0).to₂)
    refine ⟨v, fun x => ?_⟩
    have h : Proves T (nu C x) ↔ (g (numb (nu C x))).Dom := (num_iff _).symm.trans (H _)
    rw [h, hv]
    refine ⟨fun d => ?_, fun d => d⟩
    exact Part.mem_map_iff _ |>.2 ⟨_, Part.get_mem d, rfl⟩
  -- Step 2: `T` does not prove `ν(v)`
  have b : ¬ Proves T (nu C v) := by
    intro h
    obtain ⟨n, hn⟩ := hC.late v v 0 ((hv v).1 h)
    have h1 : PA (shows C v n 1) := pa_shows (hn n le_rfl)
    refine con (follows pa h fun I hI => ?_)
    -- `0 = C(v, v, n) = S0`
    have e1 := (holds_shows C v n 1 I).1 ((pa_iff _).1 h1 I)
    have e0 := (holds_nu C v I).1 hI (I.num n)
    simp only [Interp.Holds, bot, Interp.Sat, tm_z, tm_S]
    exact e0.symm.trans e1
  -- Step 3: the equations are true, so `PA` proves them
  have z : ∀ n, C.ev ![v, v, n] = 0 := hC.never v v fun d => b ((hv v).2 d)
  have a : N.Holds (nu C v) := (true_nu C v).2 z
  -- Step 4: by (a) the sentence `¬ν(v)` is false
  have c : (∀ A, Proves T A → N.Holds A) → ¬ Proves T (nu C v).neg := fun tr h =>
    (N.sat_neg _ _).1 (tr _ h) a
  exact ⟨v, fun n => pa_shows (z n), a, b, c⟩

/-- The theory `T` with the further axiom `A`. -/
def with_ (T : Fm Empty 0 → Prop) (A : Fm Empty 0) (E : Fm Empty 0) : Prop := T E ∨ E = A

lemma recognisable_with {T : Fm Empty 0 → Prop} (h : Recognisable T) (A : Fm Empty 0) :
    Recognisable (with_ T A) := by
  obtain ⟨d, hd⟩ := h
  have e := (Primrec.eq (α := ℕ)).decide.to_comp.comp .id (.const (numb A))
  refine ComputablePred.of_eq (p := fun c => Num T c ∨ c = numb A)
    ⟨fun c => instDecidableOr, (Primrec.or.to_comp.comp hd e).of_eq fun c => by simp⟩ fun c => ?_
  constructor
  · rintro (⟨B, rfl, h⟩ | rfl)
    · exact ⟨B, rfl, .inl h⟩
    · exact ⟨A, rfl, .inr rfl⟩
  · rintro ⟨B, rfl, h | rfl⟩
    · exact .inl ⟨B, rfl, h⟩
    · exact .inr rfl

/-- `logic.self.case-by-case.proof`, for each function symbol `C` for the clock, and there is one.
The first part is the theorem: if `T` contains the axioms of `PA`, a program can list what `T`
proves, and `T` does not prove `0 = S0`, then there is `v` such that `PA` proves
`C(v, v, n) = 0` for each `n`, the sentence `ν(v)` is true, `T` does not prove `ν(v)`, and, if all
sentences that `T` proves are true, `T` does not prove `¬ν(v)` either.
The second part is the paragraph "More axioms do not help": if moreover all axioms of `T` are true
and a program can recognise them, then `T` has such a `v`, and for each such `v` the theory
`T + ν(v)` has the same properties and a number `v'` of its own, with `ν(v') ≠ ν(v)`. -/
theorem case_by_case : (∃ C : Sym 3, Clock C) ∧ ∀ C : Sym 3, Clock C →
    (∀ T : Fm Empty 0 → Prop, (∀ E, IsAxiom E → T E) → CanList T → ¬ Proves T bot →
      ∃ v, (∀ n, PA (shows C v n 0)) ∧ N.Holds (nu C v) ∧ ¬ Proves T (nu C v) ∧
        ((∀ A, Proves T A → N.Holds A) → ¬ Proves T (nu C v).neg)) ∧
    ∀ T : Fm Empty 0 → Prop, (∀ E, IsAxiom E → T E) → (∀ E, T E → N.Holds E) → Recognisable T →
      (∃ v, Case C T v) ∧ ∀ v, Case C T v →
        (∀ E, IsAxiom E → with_ T (nu C v) E) ∧ (∀ E, with_ T (nu C v) E → N.Holds E) ∧
        Recognisable (with_ T (nu C v)) ∧ CanList (with_ T (nu C v)) ∧
        ¬ Proves (with_ T (nu C v)) bot ∧
        ∃ v', Case C (with_ T (nu C v)) v' ∧ nu C v' ≠ nu C v := by
  refine ⟨exists_clock, fun C hC => ⟨fun T pa list con => ?_, fun T pa tr rec => ?_⟩⟩
  · obtain ⟨v, h⟩ := exists_case hC pa list con
    exact ⟨v, h.each, h.isTrue, h.whole, h.denial⟩
  -- what follows from true axioms is true
  have con : ∀ T : Fm Empty 0 → Prop, (∀ E, T E → N.Holds E) → ¬ Proves T bot :=
    fun T tr h => holds_bot (I := N) (h.sound N.toInterp tr)
  refine ⟨exists_case hC pa (recognisable_canList pa rec) (con T tr), fun v hv => ?_⟩
  have pa' : ∀ E, IsAxiom E → with_ T (nu C v) E := fun E h => .inl (pa E h)
  have tr' : ∀ E, with_ T (nu C v) E → N.Holds E := by
    rintro E (h | rfl)
    · exact tr E h
    · exact hv.isTrue
  have rec' := recognisable_with rec (nu C v)
  have list' := recognisable_canList pa' rec'
  obtain ⟨v', h'⟩ := exists_case hC pa' list' (con _ tr')
  refine ⟨pa', tr', rec', list', con _ tr', v', h', fun e => h'.whole ?_⟩
  exact (proves_iff pa' _).2.2 fun I hI => hI _ (.inr e)

end Arche.Lessons.Next.N8Self.CaseByCase
