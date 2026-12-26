import Arche.Lessons.TypesAndTruth.SecondIncompleteness

/-!
# A theory that speaks ill of itself

`PA` together with the sentence that says that `PA` has a contradiction. The second
incompleteness theorem is stated for sets of axioms that a primitive recursive function can
decide. So we first show that the axioms of `PA` are such a set.
-/

noncomputable section
namespace Arche.Lessons.Next.N8Self.Slander
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Recognise
open Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.TypesAndTruth.FixedPoint
open Arche.Lessons.TypesAndTruth.Proofs
open Arche.Lessons.TypesAndTruth.SecondIncompleteness

attribute [local irreducible] rec2 nd hd tl neg srt sbt logS thS
variable {n : ℕ} {I : Mod}

/-! ### The axioms of `PA` can be recognised by a primitive recursive function -/

/-- The number of the variable `i`. -/
def vN (i : ℕ) : ℕ := node 1 i 0
/-- `f(…, x₀, …, xₖ₋₁)`, where `b` is the number of the part before `x₀`. -/
def app (b k : ℕ) : ℕ := args node 3 b k fun i => vN i
/-- The symbol for `app`, with the arguments `(k, b)`. -/
def appS : Sym 2 := .prec (.proj 0) (lam (a3 nod (.num 3) (x_ 0) (a3 nod (.num 1) (x_ 1) .zero)))
lemma ev_appS (b : ℕ) : ∀ k, appS.ev ![k, b] = app b k
  | 0 => rfl
  | k + 1 => by
    refine (ev_precS _ _ k ![b]).trans ?_
    change (lam _ : Sym 3).ev ![appS.ev ![k, b], k, b] = _
    rw [ev_appS b k]; simp [app, args, vN]

/-- Remove `k` arguments, with the arguments `(k, c)`. -/
def peelS : Sym 2 := .prec (.proj 0) (lam (p1 (x_ 0)))
lemma ev_peelS (c : ℕ) : ∀ k, peelS.ev ![k, c] = P1^[k] c
  | 0 => rfl
  | k + 1 => by
    refine (ev_precS _ _ k ![c]).trans ?_
    change (lam _ : Sym 3).ev ![peelS.ev ![k, c], k, c] = _
    rw [ev_peelS c k, Function.iterate_succ_apply']; simp [p1, P1]
lemma peel_app (b : ℕ) : ∀ k, P1^[k] (app b k) = b
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    refine (congrArg _ (P1_node _ _ _)).trans (peel_app b k)

/-- The number of a symbol as the first part of a term. -/
def hN (f : ℕ) : ℕ := node 2 f 0
lemma tm_app {k : ℕ} (f : Sym k) (a : Fin k → Tm (Empty ⊕ Fin n)) :
    tmN (.app f a) = args node 3 (hN (symN f)) k fun i => tmN (a i) := rfl
lemma tm_vars {k : ℕ} (f : Sym k) : tmN (.app f x_ : Tm (Empty ⊕ Fin k)) = app (hN (symN f)) k := rfl
lemma args_cons (s : ℕ) : ∀ (k : ℕ) (a : Fin (k + 1) → ℕ),
    args node 3 s (k + 1) a = args node 3 (node 3 s (a 0)) k fun i => a i.succ
  | 0, _ => rfl
  | k + 1, a => by
    rw [args, args_cons s k fun i => a i.castSucc]; rfl
lemma tm_cons {k : ℕ} (f : Sym (k + 1)) (t : Tm (Empty ⊕ Fin n)) (u : Fin k → Fin n)
    (hu : ∀ i, (u i : ℕ) = i) :
    tmN (.app f (Fin.cons t fun j => x_ (u j))) = app (node 3 (hN (symN f)) (tmN t)) k := by
  rw [tm_app, args_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, app]
  congr 1; funext i; rw [← hu i]; rfl
lemma tm_cons2 {k : ℕ} (f : Sym (k + 2)) (t t' : Tm (Empty ⊕ Fin n)) (u : Fin k → Fin n)
    (hu : ∀ i, (u i : ℕ) = i) :
    tmN (.app f (Fin.cons t (Fin.cons t' fun j => x_ (u j)))) =
      app (node 3 (node 3 (hN (symN f)) (tmN t)) (tmN t')) k := by
  rw [tm_app, args_cons, args_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, app]
  congr 1; funext i; rw [← hu i]; rfl

/-- The right side of the equation for a composition, from the number of the symbol without its
last sign, with the arguments `(c, k)`. -/
def rhsS : Sym 2 := rec2 (lam (a3 cond (a2 eqt (x_ 0) (.num 13)) (a3 nod (.num 2) (x_ 2) .zero)
  (a3 nod (.num 3) (x_ 3) (a2 appS (x_ 5) (a3 nod (.num 2) (x_ 2) .zero)))))
lemma ev_rhsS (k r : ℕ) (f : ℕ) (u : Fin r → ℕ) :
    rhsS.ev ![args node 14 (node 13 k f) r u, k] = args node 3 (hN f) r fun j => app (hN (u j)) k := by
  induction r with
  | zero => simp only [args, rhsS]; rw [rec2_node]; simp [hN]
  | succ r ih =>
    have := ih fun i => u i.castSucc
    simp only [args, rhsS] at this ⊢; rw [rec2_node, this]; simp [hN, ev_appS]

/-- Replace the variable `x` with the number `e` by `S x`. -/
def sxS : Sym 2 := lam (a3 cond (a2 eqt (x_ 0) (x_ 1))
  (a3 nod (.num 3) (.num (hN (symN .succ))) (a3 nod (.num 1) (x_ 0) .zero))
  (a3 nod (.num 1) (x_ 0) .zero))
lemma ev_sxS (a e : ℕ) : sxS.ev ![a, e] =
    if a = e then node 3 (hN (symN .succ)) (vN a) else vN a := by simp [sxS, vN]

lemma sub_zero (A : Fm Empty (n + 1)) :
    numb (A.sub (plug id .zero)) = mv atS (D n (hN (symN .zero))) (numb A) := by
  have : A.sub (plug id .zero) = A.at_ .zero := by
    rw [Fm.at_]; congr 1
  rw [this, numb_at]; rfl
lemma sub_succ (A : Fm Empty (n + 1)) :
    numb (A.sub (plug Fin.castSucc (x_ (Fin.last n)).succ)) = mv sxS n (numb A) := by
  refine mv_fm A (fun i => ?_) fun j => ?_
  · rw [ev_sxS]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [plug, Fin.lastCases_last, Fin.val_last, ite_true]; rfl
    · simp only [plug, Fin.lastCases_castSucc, Fin.val_castSucc, ite_eq_right j.2.ne]; rfl
  · rw [ev_sxS, ite_eq_right (by omega)]; rfl
lemma sub_first (A : Fm Empty (n + 1)) (hA : A.IsLit) :
    numb (A.sub (plug (fun i => i.castSucc.castSucc) (x_ (Fin.last n).castSucc)) : Fm Empty (n + 2))
      = numb A := by
  have T : ∀ t : Tm (Empty ⊕ Fin (n + 1)), tmN (t.bind (plug (fun i => i.castSucc.castSucc)
      (x_ (Fin.last n).castSucc)) : Tm (Empty ⊕ Fin (n + 2))) = tmN t := fun t => by
    induction t with
    | var x =>
      rcases x with x | i
      · exact x.elim
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Tm.bind, plug, Fin.lastCases_last]; rfl
        · simp only [Tm.bind, plug, Fin.lastCases_castSucc]; rfl
    | app f a ih => simp only [Tm.bind, tm_app, ih]
  cases A with
  | eq s t => exact congrArg₂ (node 4) (T s) (T t)
  | ne s t => exact congrArg₂ (node 5) (T s) (T t)
  | _ => exact hA.elim
lemma sub_second (A : Fm Empty (n + 1)) :
    numb (A.sub (plug (fun i => i.castSucc.castSucc) (x_ (Fin.last (n + 1)))) : Fm Empty (n + 2))
      = mv wkS n (numb A) := by
  refine mv_fm A (fun i => ?_) fun j => ?_
  · rw [ev_wkS]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [plug, Fin.lastCases_last, Fin.val_last, lt_irrefl, ite_false]; rfl
    · simp only [plug, Fin.lastCases_castSucc, Fin.val_castSucc, ite_eq_left j.2]; rfl
  · rw [ev_wkS, ite_eq_right (by omega)]; congr 1; omega

lemma is_sym (c k : ℕ) : (kk (sr c) = 1 ∧ kv (sr c) = k) ↔ ∃ f : Sym k, symN f = c := by
  refine ⟨fun ⟨h, e⟩ => e ▸ (good c).1 h, ?_⟩
  rintro ⟨f, rfl⟩; rw [sr_sym]; simp

/-! The tests. Each is `0` exactly if `b`, the argument `0`, is the number of an axiom of the kind
with `n` free variables, where `n` is the argument `1`. -/

section tests
variable {X : Type}
def eT (a b : Tm X) : Tm X := a3 nod (.num 4) a b
def vT (i : Tm X) : Tm X := a3 nod (.num 1) i .zero
def hT (f : Tm X) : Tm X := a3 nod (.num 2) f .zero
def cT (a b : Tm X) : Tm X := a3 nod (.num 3) a b
/-- `0` if `c` is the number of a formula with the free variables below `m`. -/
def isT (c m : Tm X) : Tm X := pl (eqn (kd (a1 srt c)) 4) (a2 sub m (vr (a1 srt c)))
/-- `0` if `c` is the number of a symbol for a function of `m` variables. -/
def syT (c m : Tm X) : Tm X := pl (eqn (kd (a1 srt c)) 1) (a2 eqt (vr (a1 srt c)) m)
def bT : Tm (Empty ⊕ Fin 2) := x_ 0
def nT : Tm (Empty ⊕ Fin 2) := x_ 1
def wT (e a : Tm X) : Tm X := a2 (mapv wkS) a e
end tests

lemma is_iff (c m : ℕ) : (kk (sr c) = 4 ∧ kv (sr c) - m = 0) ↔ ∃ A : Fm Empty m, numb A = c := by
  rw [← is_code, Nat.sub_eq_zero_iff_le]

def t1 : Sym 2 := lam (pl (eqn (x_ 1) 1) (a2 eqt (x_ 0) (eT (vT .zero) (vT .zero))))
lemma ev_t1 (b n : ℕ) : t1.ev ![b, n] = 0 ↔ n = 1 ∧ b = node 4 (vN 0) (vN 0) := by
  simp [t1, eT, vT, vN]

def t2 : Sym 2 := lam (let j := a1 pred (a1 pred (x_ 1)); let a := p2 (a1 neg (p1 (x_ 0)))
  pl (a2 sub (x_ 1) (.num 2)) (pl (isT a j.succ) (pl (a3 cond (eqn (a1 hd a) 4) .zero (eqn (a1 hd a) 5))
    (a2 eqt (x_ 0) (a2 impS (a3 nod (.num 6) (eT (vT j) (vT j.succ)) a) (a2 (mapv wkS) a j))))))
lemma ev_t2 (b n : ℕ) : t2.ev ![b, n] = 0 ↔ let j := n - 2; let a := P2 (ng (P1 b))
    2 ≤ n ∧ (∃ A : Fm Empty (j + 1), numb A = a) ∧ (H a = 4 ∨ H a = 5) ∧
    b = im (node 6 (node 4 (vN j) (vN (j + 1))) a) (mv wkS j a) := by
  simp only [← is_iff]
  have e : (eqt.ev ![H (P2 (ng (P1 b))), 4] = 0) = (H (P2 (ng (P1 b))) = 4) := propext (ev_eqt _ _)
  simp [t2, eT, vT, vN, isT, p1, p2, P1, P2, mv, Nat.sub_eq_zero_iff_le, sr, Nat.sub_sub, eqn, and_assoc]
  intros; tauto

def t3 (c : ℕ) : Sym 2 := lam (pl (eqn (x_ 1) 1) (eqn (x_ 0) c))
def t4 (c : ℕ) : Sym 2 := lam (pl (eqn (x_ 1) 2) (eqn (x_ 0) c))

def t5 : Sym 2 := lam (let i := p1 (p2 (x_ 0)); pl (a2 sub (x_ 1) i.succ)
  (a2 eqt (x_ 0) (eT (a2 appS (x_ 1) (hT (a3 nod (.num 12) (x_ 1) i))) (vT i))))
lemma ev_t5 (b n : ℕ) : t5.ev ![b, n] = 0 ↔ let i := P1 (P2 b)
    i < n ∧ b = node 4 (app (hN (node 12 n i)) n) (vN i) := by
  simp [t5, eT, vT, hT, vN, hN, p1, p2, P1, P2, Nat.sub_eq_zero_iff_le, ev_appS]

def t6 : Sym 2 := lam (let F := p1 (a2 peelS (x_ 1) (p1 (x_ 0)))
  pl (syT F (x_ 1)) (pl (eqn (a1 hd F) 15)
    (a2 eqt (x_ 0) (eT (a2 appS (x_ 1) (hT F)) (a2 rhsS (p1 F) (x_ 1))))))
lemma ev_t6 (b n : ℕ) : t6.ev ![b, n] = 0 ↔ let F := P1 (P1^[n] (P1 b))
    (∃ f : Sym n, symN f = F) ∧ H F = 15 ∧ b = node 4 (app (hN F) n) (rhsS.ev ![P1 F, n]) := by
  simp only [← is_sym]
  simp [t6, eT, hT, syT, hN, p1, P1, ev_appS, ev_peelS, sr, and_assoc]

def t7 : Sym 2 := lam (let F := p1 (p1 (a2 peelS (x_ 1) (p1 (x_ 0))))
  pl (syT F (x_ 1).succ) (pl (eqn (a1 hd F) 16)
    (a2 eqt (x_ 0) (eT (a2 appS (x_ 1) (cT (hT F) (.num (hN (symN .zero))))) (a2 appS (x_ 1) (hT (p1 F)))))))
lemma ev_t7 (b n : ℕ) : t7.ev ![b, n] = 0 ↔ let F := P1 (P1 (P1^[n] (P1 b)))
    (∃ f : Sym (n + 1), symN f = F) ∧ H F = 16 ∧
      b = node 4 (app (node 3 (hN F) (hN (symN .zero))) n) (app (hN (P1 F)) n) := by
  simp only [← is_sym]
  simp [t7, eT, hT, cT, syT, hN, p1, P1, ev_appS, ev_peelS, sr, and_assoc]

def t8 : Sym 2 := lam (let k := a1 pred (x_ 1); let F := p1 (p1 (a2 peelS k (p1 (x_ 0))))
  pl (a2 sub (x_ 1) (.num 1)) (pl (syT F k.succ) (pl (eqn (a1 hd F) 16)
    (a2 eqt (x_ 0) (eT (a2 appS k (cT (hT F) (cT (.num (hN (symN .succ))) (vT k))))
      (a2 appS k (cT (cT (hT (p2 F)) (a2 appS k (cT (hT F) (vT k)))) (vT k))))))))
lemma ev_t8 (b n : ℕ) : t8.ev ![b, n] = 0 ↔ let k := n - 1; let F := P1 (P1 (P1^[k] (P1 b)))
    1 ≤ n ∧ (∃ f : Sym (k + 1), symN f = F) ∧ H F = 16 ∧
      b = node 4 (app (node 3 (hN F) (node 3 (hN (symN .succ)) (vN k))) k)
        (app (node 3 (node 3 (hN (P2 F)) (app (node 3 (hN F) (vN k)) k)) (vN k)) k) := by
  simp only [← is_sym]
  simp [t8, eT, hT, cT, vT, vN, syT, hN, p1, p2, P1, P2, ev_appS, ev_peelS, sr, and_assoc,
    Nat.sub_eq_zero_iff_le]

def t9 : Sym 2 := lam (let a := p1 (p2 (x_ 0)); let l := fun c => a3 nod (.num 8) c .zero
  pl (isT a (x_ 1).succ) (a2 eqt (x_ 0) (a2 impS (a3 nod (.num 6)
    (a2 (mapv atS) a (a2 nd (x_ 1) (.num (hN (symN .zero))))) (l (a2 impS a (a2 (mapv sxS) a (x_ 1)))))
    (l a))))
lemma ev_t9 (b n : ℕ) : t9.ev ![b, n] = 0 ↔ let a := P1 (P2 b)
    (∃ A : Fm Empty (n + 1), numb A = a) ∧ b = im (node 6 (mv atS (D n (hN (symN .zero))) a)
      (node 8 (im a (mv sxS n a)) 0)) (node 8 a 0) := by
  have q : ∀ a b, nd.ev ![a, b] = D a b := fun _ _ => rfl
  simp only [← is_iff]
  simp [t9, isT, p1, p2, P1, P2, mv, sr, and_assoc, q, -ev_nd]

/-- `x ≠ 0` for successors, and `S x = S y → x = y`. -/
def P3 : Fm Empty 1 := .ne (x_ 0).succ .zero
def P4 : Fm Empty 2 := .imp (.eq (x_ 0).succ (x_ 1).succ) (.eq (x_ 0) (x_ 1))
/-- The value is `0` if one of the tests gives `0`. -/
def orS (f g : Sym 2) : Sym 2 := lam (a3 cond (.app f x_) .zero (.app g x_))
lemma ev_orS (f g : Sym 2) (b n : ℕ) :
    (orS f g).ev ![b, n] = 0 ↔ f.ev ![b, n] = 0 ∨ g.ev ![b, n] = 0 := by
  have x : ∀ (g : Sym 2) (v : Fin 2 → ℕ),
      (Tm.app g x_ : Tm (Empty ⊕ Fin 2)).ev (Sum.elim Empty.elim v) = g.ev v := fun _ _ => rfl
  simp only [orS, ev_lam, ev_a3, ev_cond, x, ev_z]
  split_ifs <;> simp_all
def axT : Sym 2 := orS t1 (orS t2 (orS (t3 (numb P3)) (orS (t4 (numb P4))
  (orS t5 (orS t6 (orS t7 (orS t8 t9)))))))

lemma tail_eq {b u v : ℕ} (h : b = node 4 u v) : P1 b = u ∧ P2 b = v := by
  rw [h]; simp

lemma numb_eq (s t : Tm (Empty ⊕ Fin n)) : numb (.eq s t) = node 4 (tmN s) (tmN t) := rfl
lemma numb_and (A B : Fm Empty n) : numb (.and A B) = node 6 (numb A) (numb B) := rfl
lemma symN_comp' {k r : ℕ} (f : Sym r) (u : Fin r → Sym k) : symN (.comp f u) =
    node 15 (args node 14 (node 13 k (symN f)) r fun j => symN (u j)) 0 := rfl
lemma symN_prec {k : ℕ} (g : Sym k) (h : Sym (k + 2)) :
    symN (.prec g h) = node 16 (symN g) (symN h) := rfl

/-- The numbers of the axioms, computed from their parts. -/
lemma num2 {j : ℕ} (A : Fm Empty (j + 1)) (hA : A.IsLit) :
    numb (.imp (.and (.eq (x_ (Fin.last j).castSucc) (x_ (Fin.last (j + 1))))
          (A.sub (plug (fun i => i.castSucc.castSucc) (x_ (Fin.last j).castSucc))))
        (A.sub (plug (fun i => i.castSucc.castSucc) (x_ (Fin.last (j + 1)))))) =
      im (node 6 (node 4 (vN j) (vN (j + 1))) (numb A)) (mv wkS j (numb A)) := by
  rw [numb_imp, numb_and, sub_first A hA, sub_second]; rfl
lemma num6 {k r : ℕ} (f : Sym r) (u : Fin r → Sym k) :
    numb (.eq (.app (.comp f u) x_) (.app f fun j => .app (u j) x_)) =
      node 4 (app (hN (symN (.comp f u))) k) (rhsS.ev ![P1 (symN (.comp f u)), k]) := by
  rw [symN_comp', P1_node, ev_rhsS]; rfl
lemma num7 {k : ℕ} (g : Sym k) (h : Sym (k + 2)) :
    numb (.eq (.app (.prec g h) (Fin.cons .zero x_)) (.app g x_)) =
      node 4 (app (node 3 (hN (symN (.prec g h))) (hN (symN .zero))) k) (app (hN (symN g)) k) := by
  rw [numb_eq, tm_vars]; congr 1; exact tm_cons _ _ id fun _ => rfl
lemma num8 {k : ℕ} (g : Sym k) (h : Sym (k + 2)) :
    numb (.eq (.app (.prec g h) (Fin.cons (x_ (Fin.last k)).succ fun j => x_ j.castSucc))
        (.app h (Fin.cons
          (.app (.prec g h) (Fin.cons (x_ (Fin.last k)) fun j => x_ j.castSucc))
          (Fin.cons (x_ (Fin.last k)) fun j => x_ j.castSucc)))) =
      node 4 (app (node 3 (hN (symN (.prec g h))) (node 3 (hN (symN .succ)) (vN k))) k)
        (app (node 3 (node 3 (hN (symN h)) (app (node 3 (hN (symN (.prec g h))) (vN k)) k))
          (vN k)) k) := by
  rw [numb_eq, tm_cons _ _ Fin.castSucc fun _ => rfl, tm_cons2 _ _ _ Fin.castSucc fun _ => rfl,
    tm_cons _ _ Fin.castSucc fun _ => rfl]
  rfl
lemma num9 (A : Fm Empty (n + 1)) :
    numb (.imp (.and (A.sub (plug id .zero))
          (.all (.imp A (A.sub (plug Fin.castSucc (x_ (Fin.last n)).succ))))) (.all A)) =
      im (node 6 (mv atS (D n (hN (symN .zero))) (numb A))
        (node 8 (im (numb A) (mv sxS n (numb A))) 0)) (node 8 (numb A) 0) := by
  rw [numb_imp, numb_and, sub_zero, numb_all, numb_imp, sub_succ, numb_all]

/-- The tests recognise the axioms with their free variables. -/
lemma axT_iff (B : Fm Empty n) : axT.ev ![numb B, n] = 0 ↔ Ax n B := by
  simp only [axT, ev_orS, ev_t1, ev_t2, ev_t5, ev_t6, ev_t7, ev_t8, ev_t9]
  have e3 : (t3 (numb P3)).ev ![numb B, n] = 0 ↔ n = 1 ∧ numb B = numb P3 := by simp [t3]
  have e4 : (t4 (numb P4)).ev ![numb B, n] = 0 ↔ n = 2 ∧ numb B = numb P4 := by simp [t4]
  rw [e3, e4]
  constructor
  · rintro (⟨rfl, e⟩ | ⟨hn, hA, h, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨hi, e⟩ | ⟨⟨f, hf⟩, h, e⟩ |
      ⟨⟨f, hf⟩, h, e⟩ | ⟨hn, hf, h, e⟩ | ⟨⟨A, hA⟩, e⟩)
    · have : B = .eq (x_ 0) (x_ 0) := numb_inj e
      rw [this]; exact .refl
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      simp only [Nat.add_sub_cancel] at h e
      obtain ⟨A, hA⟩ : ∃ A : Fm Empty (j + 1), numb A = _ := hA
      rw [← hA] at h e
      have l : A.IsLit := by
        cases A with
        | eq s t => trivial
        | ne s t => trivial
        | and s t => have := H_node 6 (numb s) (numb t); rw [← numb_and] at this; omega
        | or s t => have := H_node 7 (numb s) (numb t); rw [← numb_or] at this; omega
        | all s => have := H_node 8 (numb s) 0; rw [← numb_all] at this; omega
        | ex s => have := H_node 9 (numb s) 0; change H (numb (.ex s)) = 9 at this; omega
      rw [← num2 A l] at e
      rw [numb_inj e]; exact .subst A l
    · rw [numb_inj e]; exact .succ_ne
    · rw [numb_inj e]; exact .succ_inj
    · have : B = .eq (.app (.proj ⟨_, hi⟩) x_) (x_ ⟨_, hi⟩) := numb_inj e
      rw [this]; exact .proj _
    · rw [← hf] at h e
      cases f with
      | comp f u => rw [← num6] at e; rw [numb_inj e]; exact .comp f u
      | zero => exact absurd ((H_node 10 _ _).symm.trans h) (by decide)
      | succ => exact absurd ((H_node 11 _ _).symm.trans h) (by decide)
      | proj i => exact absurd ((H_node 12 _ _).symm.trans h) (by decide)
      | prec g f => exact absurd ((H_node 16 _ _).symm.trans h) (by decide)
    · rw [← hf] at h e
      cases f with
      | prec g f =>
        have : P1 (symN (.prec g f)) = symN g := by rw [symN_prec, P1_node]
        rw [this, ← num7] at e; rw [numb_inj e]; exact .prec_zero g f
      | succ => exact absurd ((H_node 11 _ _).symm.trans h) (by decide)
      | proj i => exact absurd ((H_node 12 _ _).symm.trans h) (by decide)
      | comp f u => exact absurd ((H_node 15 _ _).symm.trans h) (by decide)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h e
      obtain ⟨f, hf⟩ : ∃ f : Sym (k + 1), symN f = _ := hf
      simp only [Nat.add_sub_cancel] at hf
      rw [← hf] at h e
      cases f with
      | prec g f =>
        have : P2 (symN (.prec g f)) = symN f := by rw [symN_prec, P2_node]
        rw [this, ← num8] at e; rw [numb_inj e]; exact .prec_succ g f
      | succ => exact absurd ((H_node 11 _ _).symm.trans h) (by decide)
      | proj i => exact absurd ((H_node 12 _ _).symm.trans h) (by decide)
      | comp f u => exact absurd ((H_node 15 _ _).symm.trans h) (by decide)
    · rw [← hA, ← num9] at e; rw [numb_inj e]; exact .ind A
  · intro h
    cases h with
    | refl => exact .inl ⟨rfl, rfl⟩
    | @subst j A l =>
      refine .inr (.inl ⟨by omega, ?_⟩)
      rw [num2 A l]
      have : P2 (ng (P1 (im (node 6 (node 4 (vN j) (vN (j + 1))) (numb A)) (mv wkS j (numb A))))) =
          numb A := by rw [im_node, P1_node, ng6, ng7, P2_node, ng_numb, ng_numb, Fm.neg_neg]
      rw [this]
      refine ⟨⟨A, rfl⟩, ?_, rfl⟩
      cases A with
      | eq s t => exact .inl (H_node _ _ _)
      | ne s t => exact .inr (H_node _ _ _)
      | _ => exact l.elim
    | succ_ne => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | succ_inj => exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    | proj i =>
      refine .inr (.inr (.inr (.inr (.inl ?_))))
      have : P1 (P2 (numb (.eq (.app (.proj i) x_) (x_ i) : Fm Empty n))) = i :=
        (congrArg P1 (P2_node _ _ _)).trans (P1_node _ _ _)
      rw [this]; exact ⟨i.2, rfl⟩
    | comp f u =>
      refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
      rw [num6, P1_node, peel_app]
      have : P1 (hN (symN (.comp f u))) = symN (.comp f u) := P1_node _ _ _
      rw [this]; exact ⟨⟨_, rfl⟩, H_node _ _ _, rfl⟩
    | prec_zero g h =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
      have : P1 (symN (.prec g h)) = symN g := P1_node _ _ _
      rw [num7, P1_node, peel_app, P1_node, hN, P1_node, this]
      exact ⟨⟨_, rfl⟩, H_node _ _ _, rfl⟩
    | @prec_succ k g h =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, ?_⟩)))))))
      have : P2 (symN (.prec g h)) = symN h := P2_node _ _ _
      simp only [Nat.add_sub_cancel]
      rw [num8, P1_node, peel_app, P1_node, hN, P1_node, this]
      exact ⟨⟨_, rfl⟩, H_node _ _ _, rfl⟩
    | ind A =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))
      rw [num9, P2_im, P1_node]; exact ⟨⟨A, rfl⟩, rfl⟩

/-- Does an axiom with `m` free variables appear after `m` signs `∀` have been removed? -/
def axAt : Sym 2 := lam (a2 axT (a2 strips (x_ 0) (x_ 1)) (x_ 0))
lemma ev_axAt (m a : ℕ) : axAt.ev ![m, a] = axT.ev ![strip^[m] a, m] := by
  simp [axAt, ev_strips]
/-- The value is `0` if `axAt (i, a) = 0` for some `i ≤ m`. -/
def axUp : Sym 2 := .prec (lam (a2 axAt .zero (x_ 0)))
  (lam (a3 cond (x_ 0) .zero (a2 axAt (x_ 1).succ (x_ 2))))
lemma ev_axUp (a : ℕ) : ∀ m, axUp.ev ![m, a] = 0 ↔ ∃ i ≤ m, axAt.ev ![i, a] = 0
  | 0 => by
    have : axUp.ev ![0, a] = (lam (a2 axAt .zero (x_ 0)) : Sym 1).ev ![a] := ev_prec0 _ _ ![a]
    rw [this]; simp
  | m + 1 => by
    have : axUp.ev ![m + 1, a] = (lam (a3 cond (x_ 0) .zero (a2 axAt (x_ 1).succ (x_ 2))) :
        Sym 3).ev ![axUp.ev ![m, a], m, a] := ev_precS _ _ m ![a]
    have e : axUp.ev ![m + 1, a] = 0 ↔ axUp.ev ![m, a] = 0 ∨ axAt.ev ![m + 1, a] = 0 := by
      rw [this]; simp only [ev_lam, ev_a3, ev_x, ev_cond, ev_z, ev_a2, ev_S, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      split_ifs <;> simp_all
    rw [e, ev_axUp a m]
    constructor
    · rintro (⟨i, hi, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨m + 1, le_rfl, e⟩
    · rintro ⟨i, hi, e⟩
      rcases hi.lt_or_eq with hi | rfl
      · exact .inl ⟨i, by omega, e⟩
      · exact .inr e
/-- The value is `0` exactly at the numbers of the axioms of `PA`. -/
def paS : Sym 1 := lam (a2 axUp (x_ 0) (x_ 0))

lemma axT_0 (n : ℕ) : axT.ev ![0, n] ≠ 0 := by
  have h : ∀ t a b, (0 : ℕ) ≠ node t a b := fun t a b h => by
    rw [node_eq] at h; exact D_pos _ _ h.symm
  have e3 : (t3 (numb P3)).ev ![0, n] = 0 ↔ n = 1 ∧ 0 = numb P3 := by simp [t3]
  have e4 : (t4 (numb P4)).ev ![0, n] = 0 ↔ n = 2 ∧ 0 = numb P4 := by simp [t4]
  simp only [ne_eq, axT, ev_orS, ev_t1, ev_t2, ev_t5, ev_t6, ev_t7, ev_t8, ev_t9, e3, e4]
  rintro (⟨-, e⟩ | ⟨-, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ |
    ⟨-, e⟩) <;> exact h _ _ _ e

lemma ax_of_strip (m : ℕ) : ∀ {n : ℕ} (B : Fm Empty n),
    axT.ev ![strip^[m] (numb B), n + m] = 0 → IsAxiom B.close := by
  induction m with
  | zero => exact fun B h => ⟨_, B, (axT_iff B).1 h, rfl⟩
  | succ m ih =>
    intro n B h
    rw [Function.iterate_succ_apply] at h
    by_cases hB : H (numb B) = 8
    · cases B with
      | all A =>
        refine ih A ?_
        rw [numb_all, strip, H_node, P1_node, ite_eq_left rfl] at h
        rw [show n + 1 + m = n + (m + 1) by omega]; exact h
      | eq s t => exact absurd ((H_node 4 _ _).symm.trans hB) (by decide)
      | ne s t => exact absurd ((H_node 5 _ _).symm.trans hB) (by decide)
      | and s t => exact absurd ((H_node 6 _ _).symm.trans hB) (by decide)
      | or s t => exact absurd ((H_node 7 _ _).symm.trans hB) (by decide)
      | ex s => exact absurd ((H_node 9 _ _).symm.trans hB) (by decide)
    · rw [strip, ite_eq_right hB, strip_0] at h
      exact absurd h (axT_0 _)

lemma strip_close : ∀ (n : ℕ) (B : Fm Empty n),
    strip^[n] (numb B.close) = numb B ∧ n + numb B ≤ numb B.close
  | 0, B => ⟨rfl, (Nat.zero_add _).le⟩
  | n + 1, B => by
    obtain ⟨h1, h2⟩ := strip_close n (.all B)
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      refine (congrArg strip h1).trans ?_
      rw [numb_all, strip, H_node, P1_node, ite_eq_left rfl]
    · have := (node_lt 8 (numb B) 0).1
      rw [← numb_all] at this
      change n + 1 + numb B ≤ numb (Fm.all B).close
      omega

/-- The set of the axioms of `PA` is primitive recursive. So the second incompleteness theorem may
be applied to `PA` itself. -/
theorem pa_theory : Theory IsAxiom paS := by
  refine ⟨fun _ h => h, fun A => ?_⟩
  have : paS.ev ![numb A] = axUp.ev ![numb A, numb A] := by simp [paS]
  rw [this, ev_axUp]
  constructor
  · rintro ⟨m, _, e⟩; rw [ev_axAt] at e; exact ax_of_strip m A (by rwa [Nat.zero_add])
  · rintro ⟨n, B, h, rfl⟩
    obtain ⟨h1, h2⟩ := strip_close n B
    exact ⟨n, by omega, by rw [ev_axAt, h1]; exact (axT_iff B).2 h⟩

/-! ### A larger theory, inside a model of `PA` -/

local notation:65 x:65 " ⊹ " y:66 => Interp.fn (Mod.toInterp _) add ![y, x]
local notation:65 x:65 " ∸ " y:66 => Interp.fn (Mod.toInterp _) sub ![y, x]

/-- In every model each successor is a pair. -/
lemma nd_surj (c : I.M) : I.fn nd ![I.fn hd ![I.S c], I.fn tl ![I.S c]] = I.S c := by
  refine Mod.ind_eq (f := fun c => I.fn nd ![I.fn hd ![I.S c], I.fn tl ![I.S c]])
    (g := fun c => I.S c) (by tm) (by tm) ?_ (fun c h => ?_) c
  · have : I.S I.z = I.fn nd ![I.z, I.z] := by rw [nd_S]; simp
    rw [this, hd_nd, tl_nd]
  · generalize I.fn hd ![I.S c] = x at h
    generalize I.fn tl ![I.S c] = y at h
    have : ∃ u v, I.S (I.S c) = I.fn nd ![u, v] := by
      rcases Mod.cases x with rfl | ⟨x, rfl⟩
      · refine ⟨I.S y, I.z, ?_⟩
        rw [← h, nd_S, nd_S]; simp only [z_add, add_z, tri_S]
      · refine ⟨x, I.S y, ?_⟩
        rw [← h, nd_S, nd_S]; simp only [S_add, add_S]
    obtain ⟨u, v, e⟩ := this
    rw [e, hd_nd, tl_nd]

lemma add_eq_z {x y : I.M} (h : x ⊹ y = I.z) : x = I.z ∧ y = I.z := by
  rcases Mod.cases y with rfl | ⟨y, rfl⟩
  · exact ⟨by simpa using h, rfl⟩
  · rw [add_S] at h; exact absurd h (Mod.S_ne _)

/-- If the model finds that `a` is an axiom for the test `t`, then also for the test `t'`. -/
lemma axS_mono {t t' : Sym 1} (H : ∀ a, I.fn t ![a] = I.z → I.fn t' ![a] = I.z) (a : I.M)
    (h : I.fn (axS t) ![a] = I.z) : I.fn (axS t') ![a] = I.z := by
  simp only [axS, pl, fn_lam, tm_a2] at h ⊢
  obtain ⟨h1, h2⟩ := add_eq_z h
  rw [h1]
  simp only [tm_a3, tm_a1, tm_x, tm_z, Matrix.cons_val_zero] at h2 ⊢
  rcases Mod.cases (I.fn logS ![a]) with e | ⟨y, e⟩
  · rw [e, cond_z]; simp
  · rw [e, cond_S] at h2 ⊢; rw [H a h2]; simp

/-- The value of `th` at a tree, for the three kinds of proofs, and in all other cases. -/
lemma th_cases (t : Sym 1) (s a b : I.M) : let v := I.fn (th t) ![I.fn nod ![s, a, b]]
    (s = I.num 0 ∧ I.fn (axS t) ![a] = I.z ∧ v = a) ∨
    (s = I.num 1 ∧ I.fn (th t) ![a] = imI I (I.fn (th t) ![b]) v) ∨
    (s = I.num 2 ∧ ∀ t', I.fn (th t') ![I.fn nod ![s, a, b]] = v) ∨ v = I.num (numb triv) := by
  intro v
  have C : ∀ x y w : I.M, (x = I.z ∧ I.fn cond ![x, y, w] = y) ∨ I.fn cond ![x, y, w] = w := by
    intro x y w
    rcases Mod.cases x with rfl | ⟨x, rfl⟩
    · exact .inl ⟨rfl, cond_z _ _⟩
    · exact .inr (cond_S _ _ _)
  have e := fun t' : Sym 1 => thS_nod (I := I) t' (numb triv) s a b
  simp only [fn_lam, tm_a3, tm_a2, tm_a1, tm_x, tm_num, p2, fn_impS, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at e
  have ev := e t
  change v = _ at ev
  rcases C (I.fn eqt ![s, I.num 0]) (I.fn cond ![I.fn (axS t) ![a], a, I.num (numb triv)]) _
    with ⟨h, h'⟩ | h
  · have ev := ev.trans h'
    rcases C (I.fn (axS t) ![a]) a (I.num (numb triv)) with ⟨k, k'⟩ | k
    · exact .inl ⟨eq_of_eqt h, k, ev.trans k'⟩
    · exact .inr (.inr (.inr (ev.trans k)))
  have ev := ev.trans h
  rcases C (I.fn eqt ![s, I.num 1]) _ _ with ⟨h1, h'⟩ | h1
  · have ev := ev.trans h'
    rcases C _ _ (I.num (numb triv)) with ⟨k, k'⟩ | k
    · refine .inr (.inl ⟨eq_of_eqt h1, ?_⟩)
      rw [ev, k']; exact eq_of_eqt k
    · exact .inr (.inr (.inr (ev.trans k)))
  have ev := ev.trans h1
  rcases C (I.fn eqt ![s, I.num 2]) _ _ with ⟨h2, h'⟩ | h2
  · refine .inr (.inr (.inl ⟨eq_of_eqt h2, fun t' => ?_⟩))
    refine (e t').trans (Eq.trans ?_ ev.symm)
    obtain rfl := eq_of_eqt h2
    simp
  · exact .inr (.inr (.inr (ev.trans h2)))

/-- `PA` proves: for each `p` the sentence that `p` proves from the smaller theory can be proved
from the larger one. Induction on `p` in the model, with the three kinds of proofs. The formula
for the induction says that this holds for all `p` below `n`. -/
lemma larger {T' : Fm Empty 0 → Prop} {t t' : Sym 1} (hT' : Theory T' t')
    (H : ∀ a, I.fn t ![a] = I.z → I.fn t' ![a] = I.z) (p : I.M) :
    ∃ q, I.fn (th t') ![q] = I.fn (th t) ![p] := by
  -- in the cases without a proof, `th` gives the number of `0 = 0`
  have dflt : ∀ p, I.fn (th t) ![p] = I.num (numb triv) →
      ∃ q, I.fn (th t') ![q] = I.fn (th t) ![p] := fun p h => by
    obtain ⟨q, hq⟩ := Pr.intro (I := I) hT' (triv_proves hT')
    exact ⟨q, hq.trans h.symm⟩
  let A : Fm I.M 1 := .all (.imp (.eq (a2 sub (x_ 0) (x_ 1).succ) .zero)
    (.ex (.eq (a1 (th t') (x_ 2)) (a1 (th t) (x_ 1)))))
  have key : ∀ n, I.Sat (Mod.cenv ![n]) A ↔
      ∀ p, I.S p ∸ n = I.z → ∃ q, I.fn (th t') ![q] = I.fn (th t) ![p] := by
    intro n
    simp only [A, Interp.Sat, I.sat_imp, tm_a2, tm_a1, tm_z, tm_S]
    exact Iff.rfl
  have all : ∀ n, I.Sat (Mod.cenv ![n]) A := by
    refine Mod.ind A ((key _).2 fun p h => ?_) fun n ih => (key _).2 fun p h => ?_
    · rw [sub_z] at h; exact absurd h (Mod.S_ne _)
    rw [S_sub_S] at h
    obtain ⟨c, hc⟩ := le_of_sub h
    have ih := (key n).1 ih
    -- the parts of a tree are smaller
    have small : ∀ x d, p = I.S x ⊹ d → I.S x ∸ n = I.z := by
      rintro x d rfl; rw [hc, TypesAndTruth.Models.add_assoc]; exact sub_add _ _
    have rz : ∀ x, I.fn (rec2 (stp t (numb triv))) ![x, I.z] = I.z →
        I.fn (th t) ![x] = I.num (numb triv) := fun x hx => by
      simp only [th, thS, fn_lam, tm_a1, tm_a2, tm_x, tm_z, Matrix.cons_val_zero, hx]
      simp [fixd, fn_lam]
    rcases Mod.cases p with rfl | ⟨p', rfl⟩
    · exact dflt _ (rz _ (rec2_z _ _))
    rw [← nd_surj p'] at small ⊢
    generalize I.fn hd ![I.S p'] = s at small ⊢
    generalize I.fn tl ![I.S p'] = r at small ⊢
    rcases Mod.cases r with rfl | ⟨r, rfl⟩
    · exact dflt _ (rz _ (rec2_nil _ _ _))
    rw [← nd_surj r] at small ⊢
    generalize I.fn hd ![I.S r] = a at small ⊢
    generalize I.fn tl ![I.S r] = b at small ⊢
    have lt : ∀ x, (∃ d, I.fn nd ![a, b] = I.S x ⊹ d) → I.S x ∸ n = I.z := by
      rintro x ⟨d, hd⟩
      obtain ⟨d', hd'⟩ := (lt_nd s (I.fn nd ![a, b])).2
      refine small x (I.S (d ⊹ d')) ?_
      rw [hd', S_add, hd, TypesAndTruth.Models.add_assoc, add_S]
    rw [← fn_nod]
    rcases th_cases t s a b with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨-, h1⟩ | h1
    · -- an axiom of the smaller theory is an axiom of the larger one
      refine ⟨I.fn nod ![I.num 0, a, I.z], ?_⟩
      rw [h2, th, th0, axS_mono H a h1, cond_z]
    · -- what is proved from the larger theory is closed under the rule
      obtain ⟨q1, h2⟩ := ih a (lt a (lt_nd a b).1)
      obtain ⟨q2, h3⟩ := ih b (lt b (lt_nd a b).2)
      exact ⟨_, th1 _ _ (h2.trans h1) h3⟩
    · exact ⟨_, h1 t'⟩
    · exact dflt _ h1
  exact (key _).1 (all (I.S p)) p (by simp)

/-! ### The three parts -/

/-- The axioms of `PA` and the sentence `¬Con_PA`. -/
def T (E : Fm Empty 0) : Prop := IsAxiom E ∨ E = (Con paS).neg
/-- The test for `T`: compare with the number of `¬Con_PA`, and then use the test for `PA`. -/
def tS : Sym 1 := lam (a3 cond (a2 eqt (x_ 0) (.num (numb (Con paS).neg))) .zero (a1 paS (x_ 0)))

lemma T_theory : Theory T tS := by
  refine ⟨fun _ h => .inl h, fun A => ?_⟩
  have : tS.ev ![numb A] = 0 ↔ numb A = numb (Con paS).neg ∨ paS.ev ![numb A] = 0 := by
    simp only [tS, ev_lam, ev_a3, ev_a2, ev_a1, ev_x, ev_z, ev_cond, ev_eqt, Tm.ev_num,
      Matrix.cons_val_zero]
    split_ifs <;> simp_all
  rw [this, pa_theory.dec, T, or_comm]
  exact or_congr Iff.rfl ⟨numb_inj, fun h => h ▸ rfl⟩

/-- `PA` does not prove `0 = S0`, since it proves only true sentences. -/
lemma pa_bot : ¬ Proves IsAxiom bot := fun h => holds_bot (h.sound N.toInterp N.pa)

/-- Step 1. -/
lemma part_a : ¬ Proves T bot := by
  intro h
  refine (secondIncompleteness pa_theory).2.2.2.1 pa_bot ((pa_iff _).2 fun I => ?_)
  by_contra c
  refine holds_bot (I := I) ((proves_iff T_theory.pa _).2.1 h I ?_)
  rintro B (hB | rfl)
  · exact I.pa B hB
  · exact (I.sat_neg _ _).2 c

/-- Step 2, the implication `¬Con_PA → ¬Con_T`. -/
lemma pa_imp : PA (.imp (Con paS).neg (Con tS).neg) := by
  refine (pa_iff _).2 fun I => (holds_imp _ _ _).2 ?_
  simp only [TypesAndTruth.SecondIncompleteness.Con, Fm.neg_neg]
  rw [holds_box, holds_box]
  rintro ⟨p, hp⟩
  obtain ⟨q, hq⟩ := larger (t := paS) T_theory (fun a ha => by
    simp only [tS, fn_lam, tm_a3, tm_a1, tm_a2, tm_x, tm_z, Matrix.cons_val_zero, ha]
    rcases Mod.cases (I.fn eqt ![a, I.tm (I.env ![a]) (.num (numb (Con paS).neg))]) with e | ⟨y, e⟩
    · rw [e, cond_z]
    · rw [e, cond_S]) p
  exact ⟨q, hq.trans hp⟩

/-- Step 2. -/
lemma part_b : Proves T (Con tS).neg := by
  refine (proves_iff T_theory.pa _).2.2 fun J hJ => ?_
  exact (holds_imp _ _ _).1 ((pa_iff _).1 pa_imp J) (hJ _ (.inr rfl))

/-- `x.logic.self.slander.solution`. The axioms of `PA` are primitive recursive, with the test
`paS`, and so is the set `T` of these axioms and `¬Con_PA`, with the test `tS`. (a) `T` does not
prove `0 = S0`. (b) `T` proves `¬Con_T`. (c) If a theory `T'` of this kind proves `Con_{T'}`, then
it proves `0 = S0` and every other sentence. Remark: `T` proves a sentence that is false in `ℕ`. -/
theorem slander : Theory IsAxiom paS ∧ Theory T tS ∧ ¬ Proves T bot ∧ Proves T (Con tS).neg ∧
    (∀ (T' : Fm Empty 0 → Prop) (t' : Sym 1), Theory T' t' → Proves T' (Con t') →
      Proves T' bot ∧ ∀ A, Proves T' A) ∧
    ∃ A, Proves T A ∧ ¬ N.Holds A := by
  refine ⟨pa_theory, T_theory, part_a, part_b, fun T' t' h c => ?_, (Con tS).neg, part_b, ?_⟩
  · have b : Proves T' bot := by_contra fun b => (secondIncompleteness h).2.2.2.1 b c
    exact ⟨b, fun A => (proves_iff h.pa A).2.2 fun J hJ =>
      absurd ((proves_iff h.pa _).2.1 b J hJ) holds_bot⟩
  · -- the sentence says that `T` proves `0 = S0`
    simp only [TypesAndTruth.SecondIncompleteness.Con, Fm.neg_neg]
    rw [holds_box]
    rintro ⟨p, hp⟩
    rw [N_num] at hp
    exact part_a (((secondIncompleteness T_theory).1.2 bot).2 ⟨p, hp⟩)

end Arche.Lessons.Next.N8Self.Slander
#print axioms Arche.Lessons.Next.N8Self.Slander.slander
