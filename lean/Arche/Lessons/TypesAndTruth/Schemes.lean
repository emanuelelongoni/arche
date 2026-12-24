import Arche.Lessons.TypesAndTruth.Recognise

/-!
# The numbering is one-to-one, and the logical axioms can be recognised
-/

noncomputable section
namespace Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Recognise

attribute [local irreducible] rec2 nd hd tl neg
variable {P : Type} {n : ℕ}

/-! ### Different formulas have different numbers -/

lemma args_inj {t s s' : ℕ} (hs : ∀ x y, s ≠ node t x y) (hs' : ∀ x y, s' ≠ node t x y) :
    ∀ (r r' : ℕ) (a : Fin r → ℕ) (a' : Fin r' → ℕ), args node t s r a = args node t s' r' a' →
      ∃ h : r = r', s = s' ∧ ∀ i, a i = a' (Fin.cast h i)
  | 0, 0, _, _, h => ⟨rfl, h, fun i => i.elim0⟩
  | 0, r' + 1, _, _, h => absurd h (hs _ _)
  | r + 1, 0, _, _, h => absurd h.symm (hs' _ _)
  | r + 1, r' + 1, a, a', h => by
    obtain ⟨-, h1, h2⟩ := node_inj h
    obtain ⟨rfl, h3, h4⟩ := args_inj hs hs' r r' _ _ h1
    exact ⟨rfl, h3, fun i => Fin.lastCases h2 (fun j => h4 j) i⟩

lemma args_tag {t s : ℕ} : ∀ (r : ℕ) (a : Fin r → ℕ), args node t s r a = s ∨
    H (args node t s r a) = t
  | 0, _ => .inl rfl
  | _ + 1, _ => .inr (H_node _ _ _)

lemma tag_ne {t a b t' a' b' : ℕ} (h : t ≠ t') : node t a b ≠ node t' a' b' :=
  fun e => h (node_inj e).1

lemma symN_inj {k : ℕ} (f : Sym k) : ∀ f' : Sym k, symN f = symN f' → f = f' := by
  induction f with
  | zero =>
    intro f' h
    cases f' with
    | zero => rfl
    | proj i => exact i.elim0
    | comp f u => exact absurd h (tag_ne (by decide))
  | succ =>
    intro f' h
    cases f' with
    | succ => rfl
    | proj i => exact absurd h (tag_ne (by decide))
    | comp f u => exact absurd h (tag_ne (by decide))
    | prec f u => exact absurd h (tag_ne (by decide))
  | proj i =>
    intro f' h
    cases f' with
    | zero => exact i.elim0
    | succ => exact absurd h (tag_ne (by decide))
    | proj j => rw [Fin.ext (node_inj h).2.2]
    | comp f u => exact absurd h (tag_ne (by decide))
    | prec f u => exact absurd h (tag_ne (by decide))
  | @comp k r f u hf hu =>
    intro f' h
    cases f' with
    | zero => exact absurd h (tag_ne (by decide))
    | succ => exact absurd h (tag_ne (by decide))
    | proj j => exact absurd h (tag_ne (by decide))
    | @comp _ r' f' u' =>
      obtain ⟨rfl, h1, h2⟩ := args_inj (fun _ _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))
        _ _ _ _ (node_inj h).2.1
      rw [hf f' (node_inj h1).2.2, funext fun i => hu i (u' i) (h2 i)]
    | prec f u => exact absurd h (tag_ne (by decide))
  | prec g h' hg hh =>
    intro f' h
    cases f' with
    | succ => exact absurd h (tag_ne (by decide))
    | proj j => exact absurd h (tag_ne (by decide))
    | comp f u => exact absurd h (tag_ne (by decide))
    | prec f u => rw [hg f (node_inj h).2.1, hh u (node_inj h).2.2]

lemma tmT_inj {p : P → ℕ} (hp : Function.Injective p) (t : Tm (P ⊕ Fin n)) :
    ∀ t' : Tm (P ⊕ Fin n), tmT id node (vars p) t = tmT id node (vars p) t' → t = t' := by
  have V : ∀ (x : P ⊕ Fin n) {k} (f : Sym k) (a : Fin k → Tm (P ⊕ Fin n)),
      tmT id node (vars p) (.var x) ≠ tmT id node (vars p) (.app f a) := by
    intro x k f a h
    have : H (tmT id node (vars p) (.app f a)) = 2 ∨ H (tmT id node (vars p) (.app f a)) = 3 := by
      rcases args_tag (t := 3) (s := node 2 (symN f) 0) k fun i => tmT id node (vars p) (a i)
        with e | e
      · left; exact (congrArg H e).trans (H_node _ _ _)
      · right; exact e
    rw [← h] at this
    rcases x with x | i
    · change H (node 17 _ _) = 2 ∨ H (node 17 _ _) = 3 at this; simp at this
    · change H (node 1 _ _) = 2 ∨ H (node 1 _ _) = 3 at this; simp at this
  induction t with
  | var x =>
    intro t' h
    cases t' with
    | var y =>
      rcases x with x | i <;> rcases y with y | j
      · rw [hp (node_inj h).2.1]
      · exact absurd h (tag_ne (by decide))
      · exact absurd h (tag_ne (by decide))
      · rw [Fin.ext (node_inj h).2.1]
    | app f a => exact absurd h (V _ _ _)
  | @app k f a ih =>
    intro t' h
    cases t' with
    | var y => exact absurd h.symm (V _ _ _)
    | @app k' f' a' =>
      obtain ⟨rfl, h1, h2⟩ := args_inj (fun _ _ => tag_ne (by decide)) (fun _ _ => tag_ne (by decide))
        _ _ _ _ h
      rw [symN_inj f f' (node_inj h1).2.1, funext fun i => ih i (a' i) (h2 i)]

lemma fmT_inj {p : P → ℕ} (hp : Function.Injective p) (A : Fm P n) :
    ∀ B : Fm P n, fmT id node (vars p) A = fmT id node (vars p) B → A = B := by
  induction A with
  | eq s t =>
    intro B h
    cases B with
    | eq s' t' => rw [tmT_inj hp s s' (node_inj h).2.1, tmT_inj hp t t' (node_inj h).2.2]
    | _ => exact absurd h (tag_ne (by decide))
  | ne s t =>
    intro B h
    cases B with
    | ne s' t' => rw [tmT_inj hp s s' (node_inj h).2.1, tmT_inj hp t t' (node_inj h).2.2]
    | _ => exact absurd h (tag_ne (by decide))
  | and A A' ih ih' =>
    intro B h
    cases B with
    | and B B' => rw [ih B (node_inj h).2.1, ih' B' (node_inj h).2.2]
    | _ => exact absurd h (tag_ne (by decide))
  | or A A' ih ih' =>
    intro B h
    cases B with
    | or B B' => rw [ih B (node_inj h).2.1, ih' B' (node_inj h).2.2]
    | _ => exact absurd h (tag_ne (by decide))
  | all A ih =>
    intro B h
    cases B with
    | all B => rw [ih B (node_inj h).2.1]
    | _ => exact absurd h (tag_ne (by decide))
  | ex A ih =>
    intro B h
    cases B with
    | ex B => rw [ih B (node_inj h).2.1]
    | _ => exact absurd h (tag_ne (by decide))

/-- There are only countably many formulas with natural numbers as parameters. -/
instance : Countable (Fm ℕ n) :=
  Function.Injective.countable (f := fmT id node (vars id)) fun A B => fmT_inj (fun _ _ h => h) A B

lemma numb_inj {A B : Fm Empty n} (h : numb A = numb B) : A = B :=
  fmT_inj (fun x => x.elim) A B h

/-! ### The form of a formula can be read from its number -/

section
variable {B : Fm Empty n} {u v : ℕ}
lemma inv_eq (h : numb B = node 4 u v) : ∃ s t, B = .eq s t ∧ u = tmN s ∧ v = tmN t := by
  cases B with
  | eq s t => exact ⟨s, t, rfl, (node_inj h).2.1.symm, (node_inj h).2.2.symm⟩
  | _ => exact absurd h (tag_ne (by decide))
lemma inv_ne (h : numb B = node 5 u v) : ∃ s t, B = .ne s t ∧ u = tmN s ∧ v = tmN t := by
  cases B with
  | ne s t => exact ⟨s, t, rfl, (node_inj h).2.1.symm, (node_inj h).2.2.symm⟩
  | _ => exact absurd h (tag_ne (by decide))
lemma inv_and (h : numb B = node 6 u v) : ∃ C D, B = .and C D ∧ u = numb C ∧ v = numb D := by
  cases B with
  | and s t => exact ⟨s, t, rfl, (node_inj h).2.1.symm, (node_inj h).2.2.symm⟩
  | _ => exact absurd h (tag_ne (by decide))
lemma inv_or (h : numb B = node 7 u v) : ∃ C D, B = .or C D ∧ u = numb C ∧ v = numb D := by
  cases B with
  | or s t => exact ⟨s, t, rfl, (node_inj h).2.1.symm, (node_inj h).2.2.symm⟩
  | _ => exact absurd h (tag_ne (by decide))
lemma inv_all (h : numb B = node 8 u v) : ∃ C, B = .all C ∧ u = numb C := by
  cases B with
  | all s => exact ⟨s, rfl, (node_inj h).2.1.symm⟩
  | _ => exact absurd h (tag_ne (by decide))
lemma inv_ex (h : numb B = node 9 u v) : ∃ C, B = .ex C ∧ u = numb C := by
  cases B with
  | ex s => exact ⟨s, rfl, (node_inj h).2.1.symm⟩
  | _ => exact absurd h (tag_ne (by decide))
end

lemma numb_or (A B : Fm Empty n) : numb (.or A B) = node 7 (numb A) (numb B) := rfl
lemma numb_all (A : Fm Empty (n + 1)) : numb (.all A) = node 8 (numb A) 0 := rfl

/-! ### Negation and implication -/

/-- `ng c` is the number of `¬A` if `c` is the number of `A`. -/
def ng (c : ℕ) : ℕ := neg.ev ![c]
@[simp] lemma ev_neg (c : ℕ) : neg.ev ![c] = ng c := rfl

lemma nodI_N (t a b : ℕ) : nodI N t a b = node t a b := (node_def t a b).symm
lemma num_neg {I : Mod} (A : Fm Empty n) : I.fn neg ![I.num (numb A)] = I.num (numb A.neg) := by
  rw [num_code, num_code, fmI_neg]
@[simp] lemma ng_numb (A : Fm Empty n) : ng (numb A) = numb A.neg := by
  have := num_neg (I := N) A
  rw [N_num, N_num] at this; exact this
lemma ng4 (a b : ℕ) : ng (node 4 a b) = node 5 a b := by
  have := neg4 (I := N) a b
  rw [N_num, N_num] at this; simp only [nodI_N] at this; exact this
lemma ng7 (a b : ℕ) : ng (node 7 a b) = node 6 (ng a) (ng b) := by
  have := neg7 (I := N) a b
  rw [N_num, N_num] at this; rw [nodI_N] at this; exact this.trans (nodI_N _ _ _)
lemma ng8 (a b : ℕ) : ng (node 8 a b) = node 9 (ng a) 0 := by
  have := neg8 (I := N) a b
  rw [N_num, N_num] at this; rw [nodI_N] at this; exact this.trans (nodI_N _ _ _)

lemma ng5 (a b : ℕ) : ng (node 5 a b) = node 4 a b := by
  have := neg5 (I := N) a b
  rw [N_num, N_num] at this; simp only [nodI_N] at this; exact this
lemma ng6 (a b : ℕ) : ng (node 6 a b) = node 7 (ng a) (ng b) := by
  have := neg6 (I := N) a b
  rw [N_num, N_num] at this; rw [nodI_N] at this; exact this.trans (nodI_N _ _ _)
lemma ng9 (a b : ℕ) : ng (node 9 a b) = node 8 (ng a) 0 := by
  have := neg9 (I := N) a b
  rw [N_num, N_num] at this; rw [nodI_N] at this; exact this.trans (nodI_N _ _ _)

/-- The number of `A → B` from the numbers of `A` and `B`. -/
def impS : Sym 2 := lam (a3 nod (.num 7) (a1 neg (x_ 0)) (x_ 1))
def im (u v : ℕ) : ℕ := node 7 (ng u) v
@[simp] lemma ev_impS (u v : ℕ) : impS.ev ![u, v] = im u v := by simp [impS, im]
lemma numb_imp (A B : Fm Empty n) : numb (.imp A B) = im (numb A) (numb B) := by
  rw [im, ng_numb]; rfl

/-! ### Changing the variables -/

section
variable (s : Sym 2) (e : ℕ)
/-- The function of `mapv s`. -/
def mv (c : ℕ) : ℕ := (mapv s).ev ![c, e]
lemma mv_node (t a b : ℕ) : mv s e (node t a b) = if t = 1 then s.ev ![a, e] else
    if t = 2 then node 2 a b else node t (mv s e a) (mv s e b) := by
  simp only [mv, mapv, rec2_node, ev_lam, ev_a3, ev_a2, ev_cond, ev_eqt, ev_x, Tm.ev_num, ev_nod]
  by_cases h : t = 1
  · simp [h]
  by_cases h' : t = 2
  · simp [h']
  simp [h, h']
lemma mv_node' {t : ℕ} (a b : ℕ) (h1 : t ≠ 1) (h2 : t ≠ 2) :
    mv s e (node t a b) = node t (mv s e a) (mv s e b) := by
  rw [mv_node, ite_eq_right h1, ite_eq_right h2]
lemma mv_0 : mv s e 0 = 0 := rec2_zero _ _

lemma mv_args (c : ℕ) : ∀ (r : ℕ) (a : Fin r → ℕ), mv s e c = c →
    mv s e (args node 3 c r a) = args node 3 c r fun i => mv s e (a i)
  | 0, _, h => h
  | r + 1, a, h => by simp only [args]; rw [mv_node]; simp [mv_args c r _ h]

variable {s e}
lemma mv_tm {m : ℕ} {σ : Empty ⊕ Fin n → Tm (Empty ⊕ Fin m)}
    (h : ∀ i : Fin n, tmN (σ (.inr i)) = s.ev ![i, e]) (t : Tm (Empty ⊕ Fin n)) :
    tmN (t.bind σ) = mv s e (tmN t) := by
  induction t with
  | var x =>
    rcases x with x | i
    · exact x.elim
    · refine (h i).trans ?_
      change _ = mv s e (node 1 i 0)
      rw [mv_node]; simp
  | @app k f a ih =>
    refine Eq.trans ?_ (mv_args s e _ k _ ?_).symm
    · simp only [tmN] at ih; simp only [Tm.bind, tmN, tmT, ih]; rfl
    · simp only [id]; rw [mv_node]; simp

lemma tmN_wk (t : Tm (Empty ⊕ Fin n)) : tmN (t.bind wk) = tmN t := by
  induction t with
  | var x =>
    rcases x with x | i
    · exact x.elim
    · rfl
  | app f a ih => simp only [tmN] at ih; simp only [Tm.bind, tmN, tmT, ih]

lemma mv_fm (A : Fm Empty n) : ∀ {m : ℕ} {σ : Empty ⊕ Fin n → Tm (Empty ⊕ Fin m)},
    (∀ i : Fin n, tmN (σ (.inr i)) = s.ev ![i, e]) →
    (∀ j, s.ev ![n + j, e] = node 1 (m + j) 0) → numb (A.sub σ) = mv s e (numb A) := by
  have L : ∀ {n m : ℕ} {σ : Empty ⊕ Fin n → Tm (Empty ⊕ Fin m)},
      (∀ i : Fin n, tmN (σ (.inr i)) = s.ev ![i, e]) →
      (∀ j, s.ev ![n + j, e] = node 1 (m + j) 0) →
      (∀ i : Fin (n + 1), tmN (lift σ (.inr i)) = s.ev ![i, e]) ∧
      ∀ j, s.ev ![n + 1 + j, e] = node 1 (m + 1 + j) 0 := by
    intro n m σ h1 h2
    refine ⟨fun i => ?_, fun j => ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [lift, snoc_last]; exact (h2 0).symm
      | cast j => rw [lift, snoc_cast, tmN_wk]; exact h1 j
    · rw [_root_.add_assoc, _root_.add_assoc, h2]
  induction A with
  | eq s t =>
    intro m σ h1 h2
    refine Eq.trans ?_ (mv_node' (t := 4) _ _ _ _ (by decide) (by decide)).symm
    exact congrArg₂ (node 4) (mv_tm h1 s) (mv_tm h1 t)
  | ne s t =>
    intro m σ h1 h2
    refine Eq.trans ?_ (mv_node' (t := 5) _ _ _ _ (by decide) (by decide)).symm
    exact congrArg₂ (node 5) (mv_tm h1 s) (mv_tm h1 t)
  | and A B ia ib =>
    intro m σ h1 h2
    refine Eq.trans ?_ (mv_node' (t := 6) _ _ _ _ (by decide) (by decide)).symm
    exact congrArg₂ (node 6) (ia h1 h2) (ib h1 h2)
  | or A B ia ib =>
    intro m σ h1 h2
    refine Eq.trans ?_ (mv_node' (t := 7) _ _ _ _ (by decide) (by decide)).symm
    exact congrArg₂ (node 7) (ia h1 h2) (ib h1 h2)
  | all A ih =>
    intro m σ h1 h2
    refine Eq.trans ?_ (mv_node' (t := 8) _ _ _ _ (by decide) (by decide)).symm
    simp only [id, mv_0]
    exact congrArg (node 8 · 0) (ih (L h1 h2).1 (L h1 h2).2)
  | ex A ih =>
    intro m σ h1 h2
    refine Eq.trans ?_ (mv_node' (t := 9) _ _ _ _ (by decide) (by decide)).symm
    simp only [id, mv_0]
    exact congrArg (node 9 · 0) (ih (L h1 h2).1 (L h1 h2).2)
end

/-- `A` as a formula with a further variable, whose number is `n`. -/
def wkS : Sym 2 := lam (a3 nod (.num 1)
  (a3 cond (a2 sub (x_ 1) (x_ 0).succ) (x_ 0) (x_ 0).succ) .zero)
/-- Insert `t` for the variable `n`, where `e` is the number of the pair `(n, t)`. -/
def atS : Sym 2 := lam (a3 cond (a2 sub (a1 hd (x_ 1)) (x_ 0).succ) (a3 nod (.num 1) (x_ 0) .zero)
  (a3 cond (a2 eqt (x_ 0) (a1 hd (x_ 1))) (a1 tl (x_ 1))
    (a3 nod (.num 1) (a1 pred (x_ 0)) .zero)))

lemma ev_wkS (a e : ℕ) : wkS.ev ![a, e] = node 1 (if a < e then a else a + 1) 0 := by
  simp [wkS, Nat.sub_eq_zero_iff_le]
lemma ev_atS (a n t : ℕ) : atS.ev ![a, D n t] =
    if a < n then node 1 a 0 else if a = n then t else node 1 (a - 1) 0 := by
  simp [atS, Nat.sub_eq_zero_iff_le]

lemma numb_wk (A : Fm Empty n) : numb (A.sub wk) = mv wkS n (numb A) :=
  mv_fm A (fun i => by rw [ev_wkS, ite_eq_left i.2]; rfl) fun j => by
    rw [ev_wkS, ite_eq_right (by omega)]; congr 1; omega

lemma numb_at (A : Fm Empty (n + 1)) (t : Tm (Empty ⊕ Fin n)) :
    numb (A.at_ t) = mv atS (D n (tmN t)) (numb A) := by
  refine mv_fm A (fun i => ?_) fun j => ?_
  · rw [ev_atS]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [snoc_cast, Fin.val_castSucc, j.2, ite_true]; rfl
  · rw [ev_atS, ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega



/-! ### The schemes of logic -/

section
variable {X : Type}
def p1 (s : Tm X) : Tm X := a1 hd (a1 tl s)
def p2 (s : Tm X) : Tm X := a1 tl (a1 tl s)
end
/-- The first and the second part of a node. -/
def P1 (c : ℕ) : ℕ := H (L c)
def P2 (c : ℕ) : ℕ := L (L c)
@[simp] lemma P1_node (t a b) : P1 (node t a b) = a := HL_node _ _ _
@[simp] lemma P2_node (t a b) : P2 (node t a b) = b := LL_node _ _ _
@[simp] lemma P2_im (a b) : P2 (im a b) = b := LL_node _ _ _

/-- Each test is `0` exactly if `b`, the argument `0`, arises from the scheme with the formulas that
are read off from `b`. The argument `1` is the number `n` of the free variables. -/
def tk : Sym 2 := lam (let A := a1 neg (p1 (x_ 0)); let B := a1 neg (p1 (p2 (x_ 0)))
  a2 eqt (x_ 0) (a2 impS A (a2 impS B A)))
def ts : Sym 2 := lam (let u := p2 (x_ 0); let p := a1 neg (p1 u); let A := a1 neg (p1 p)
  let B := p2 p; let C := p2 (p2 u)
  a2 eqt (x_ 0) (a2 impS (a2 impS A (a2 impS B C)) (a2 impS (a2 impS A B) (a2 impS A C))))
def tc : Sym 2 := lam (let r := p2 (x_ 0); let B := a1 neg (p1 r); let A := p2 r
  a2 eqt (x_ 0) (a2 impS (a2 impS (a1 neg A) (a1 neg B)) (a2 impS B A)))
def td : Sym 2 := lam (let r := p2 (x_ 0); let A := p1 (a1 neg (p1 r)); let B := p1 (p2 r)
  a2 eqt (x_ 0) (a2 impS (a3 nod (.num 8) (a2 impS A B) .zero)
    (a2 impS (a3 nod (.num 8) A .zero) (a3 nod (.num 8) B .zero))))
def tv : Sym 2 := lam (let A := a1 neg (p1 (x_ 0))
  a2 eqt (x_ 0) (a2 impS A (a3 nod (.num 8) (a2 (mapv wkS) A (x_ 1)) .zero)))
def ti : Sym 2 := lam (let A := p1 (a1 neg (p1 (x_ 0)))
  let t := p1 (p2 (a1 neg (p1 (p2 (x_ 0)))))
  let E := a3 nod (.num 4) t t
  a2 eqt (x_ 0) (a2 impS (a3 nod (.num 8) A .zero)
    (a2 impS (a2 impS E E) (a2 (mapv atS) A (a2 nd (x_ 1) t)))))

lemma ev_tk (b n : ℕ) : tk.ev ![b, n] = 0 ↔
    b = im (ng (P1 b)) (im (ng (P1 (P2 b))) (ng (P1 b))) := by simp [tk, p1, p2, P1, P2]
lemma ev_ts (b n : ℕ) : ts.ev ![b, n] = 0 ↔ b =
    let p := ng (P1 (P2 b)); let A := ng (P1 p); let B := P2 p; let C := P2 (P2 (P2 b))
    im (im A (im B C)) (im (im A B) (im A C)) := by simp [ts, p1, p2, P1, P2]
lemma ev_tc (b n : ℕ) : tc.ev ![b, n] = 0 ↔ b =
    let B := ng (P1 (P2 b)); let A := P2 (P2 b)
    im (im (ng A) (ng B)) (im B A) := by simp [tc, p1, p2, P1, P2]
lemma ev_td (b n : ℕ) : td.ev ![b, n] = 0 ↔ b =
    let A := P1 (ng (P1 (P2 b))); let B := P1 (P2 (P2 b))
    im (node 8 (im A B) 0) (im (node 8 A 0) (node 8 B 0)) := by simp [td, p1, p2, P1, P2]
lemma ev_tv (b n : ℕ) : tv.ev ![b, n] = 0 ↔ b =
    let A := ng (P1 b); im A (node 8 (mv wkS n A) 0) := by simp [tv, p1, P1, mv]
lemma ev_ti (b n : ℕ) : ti.ev ![b, n] = 0 ↔ b =
    let A := P1 (ng (P1 b)); let t := P1 (P2 (ng (P1 (P2 b)))); let E := node 4 t t
    im (node 8 A 0) (im (im E E) (mv atS (D n t) A)) := by
  have q : ∀ a b, nd.ev ![a, b] = D a b := fun _ _ => rfl
  simp [ti, p1, p2, P1, P2, mv, q, -ev_nd]

/-- The product of the six tests. -/
def tst : Sym 2 := lam (a3 cond (.app tk x_) .zero (a3 cond (.app ts x_) .zero
  (a3 cond (.app tc x_) .zero (a3 cond (.app td x_) .zero (a3 cond (.app tv x_) .zero
  (.app ti x_))))))
lemma ev_tst (b n : ℕ) : tst.ev ![b, n] = 0 ↔ tk.ev ![b, n] = 0 ∨ ts.ev ![b, n] = 0 ∨
    tc.ev ![b, n] = 0 ∨ td.ev ![b, n] = 0 ∨ tv.ev ![b, n] = 0 ∨ ti.ev ![b, n] = 0 := by
  have x : ∀ (g : Sym 2) (v : Fin 2 → ℕ),
      (Tm.app g x_ : Tm (Empty ⊕ Fin 2)).ev (Sum.elim Empty.elim v) = g.ev v := fun _ _ => rfl
  simp only [tst, ev_lam, ev_a3, ev_cond, x, ev_z]
  split_ifs <;> simp_all

lemma im_node (a b : ℕ) : im a b = node 7 (ng a) b := rfl
lemma tst_0 (n : ℕ) : tst.ev ![0, n] ≠ 0 := by
  have h : ∀ a b, (0 : ℕ) ≠ im a b := fun a b h => by
    rw [im_node, node_eq] at h; exact D_pos _ _ h.symm
  rw [ne_eq, ev_tst, ev_tk, ev_ts, ev_tc, ev_td, ev_tv, ev_ti]
  rintro (e | e | e | e | e | e) <;> exact h _ _ e

/-- The tests recognise the instances of the schemes. -/
lemma tst_iff (B : Fm Empty n) : tst.ev ![numb B, n] = 0 ↔ Sch B := by
  rw [ev_tst, ev_tk, ev_ts, ev_tc, ev_td, ev_tv, ev_ti]
  constructor
  · have O : ∀ {B : Fm Empty n} {u v : ℕ}, numb B = im u v →
        ∃ C D : Fm Empty n, B = .or C D ∧ ng u = numb C ∧ v = numb D := fun h => inv_or h
    rintro (e | e | e | e | e | e)
    · obtain ⟨B1, B2, rfl, h1, h2⟩ := O e
      simp only [numb_or, P1_node, P2_node] at h2
      obtain ⟨C1, C2, rfl, h3, h4⟩ := O h2.symm
      simp only [numb_or, P1_node, P2_node, ng_numb] at e
      rw [← numb_or, ← numb_or, ← numb_imp, ← numb_imp] at e
      rw [numb_inj e]; exact .k _ _
    · obtain ⟨B1, B2, rfl, h1, h2⟩ := O e
      simp only [numb_or, P2_node] at h2 e
      obtain ⟨C1, C2, rfl, h3, h4⟩ := O h2.symm
      simp only [numb_or, P1_node, P2_node, ng_numb] at h3 h4 e
      rw [im_node, ng7] at h3
      obtain ⟨E1, E2, rfl, h5, h6⟩ := inv_and h3.symm
      simp only [Fm.neg, numb_or, P1_node, P2_node, ng_numb, Fm.neg_neg] at h4 e
      obtain ⟨F1, F2, rfl, h7, h8⟩ := O h4.symm
      simp only [numb_or, P2_node] at e
      rw [← numb_or, ← numb_or, ← numb_or] at e
      simp only [← numb_imp] at e
      rw [numb_inj e]; exact .s _ _ _
    · obtain ⟨B1, B2, rfl, h1, h2⟩ := O e
      simp only [numb_or, P2_node] at h2 e
      obtain ⟨C1, C2, rfl, h3, h4⟩ := O h2.symm
      simp only [numb_or, P1_node, P2_node, ng_numb] at e
      rw [← numb_or, ← numb_or] at e
      simp only [← numb_imp] at e
      rw [numb_inj e]; exact .cp _ _
    · obtain ⟨B1, B2, rfl, h1, h2⟩ := O e
      simp only [numb_or, P2_node] at h2 e
      obtain ⟨C1, C2, rfl, h3, h4⟩ := O h2.symm
      rw [ng8] at h3
      obtain ⟨E, rfl, h5⟩ := inv_ex h3.symm
      obtain ⟨F, rfl, h6⟩ := inv_all h4.symm
      simp only [numb_or, P1_node, P2_node, ng_numb, Fm.neg, numb_all] at e
      rw [← numb_all, ← numb_or, ← numb_or] at e
      simp only [← numb_imp, ← numb_all] at e
      rw [numb_inj e]; exact .dist _ _
    · obtain ⟨B1, B2, rfl, h1, h2⟩ := O e
      simp only [numb_or, P1_node, ng_numb] at e
      rw [← numb_or, ← numb_wk, ← numb_all, ← numb_imp] at e
      rw [numb_inj e]; exact .vac _
    · obtain ⟨B1, B2, rfl, h1, h2⟩ := O e
      rw [ng8] at h1
      obtain ⟨E, rfl, h5⟩ := inv_ex h1.symm
      simp only [numb_or, P2_node] at h2 e
      obtain ⟨C1, C2, rfl, h3, h4⟩ := O h2.symm
      rw [im_node, ng7, ng4] at h3
      obtain ⟨G1, G2, rfl, h6, h7⟩ := inv_and h3.symm
      obtain ⟨t, t', rfl, h8, h9⟩ := inv_ne h7.symm
      have q : ∀ s t : Tm (Empty ⊕ Fin n), numb (.eq s t) = node 4 (tmN s) (tmN t) := fun _ _ => rfl
      simp only [numb_or, P1_node, P2_node, ng_numb, Fm.neg, numb_all, q] at e
      rw [← numb_at, ← q, ← numb_all] at e
      rw [← numb_or, ← numb_or] at e
      simp only [← numb_imp] at e
      rw [numb_inj e]; exact .inst _ _
  · intro h
    cases h with
    | k A B => left; simp [numb_imp, im_node, Fm.neg_neg]
    | s A B C => right; left; simp [numb_imp, im_node, ng6, ng7, Fm.neg_neg]
    | cp A B => right; right; left; simp [numb_imp, im_node, ng7, Fm.neg_neg]
    | dist A B =>
      right; right; right; left
      simp [numb_imp, numb_all, im_node, ng7, ng8, ng9, Fm.neg_neg]
    | vac A => right; right; right; right; left; simp [numb_imp, numb_all, im_node, numb_wk, Fm.neg_neg]
    | inst A t =>
      right; right; right; right; right
      have q : ∀ s t : Tm (Empty ⊕ Fin n), numb (.eq s t) = node 4 (tmN s) (tmN t) := fun _ _ => rfl
      simp only [numb_imp, numb_all, q, numb_at]
      simp [im_node, ng5, ng6, ng7, ng8, ng9, ng4, Fm.neg_neg]


/-! ### The logical axioms -/

/-- The part of `c` if `c` is the number of a formula `∀ A`, and `0` otherwise. -/
def strip (c : ℕ) : ℕ := if H c = 8 then P1 c else 0
def stripS : Sym 1 := lam (a3 cond (a2 eqt (a1 hd (x_ 0)) (.num 8)) (p1 (x_ 0)) .zero)
/-- Remove `m` signs `∀`, with the arguments `(m, a)`. -/
def strips : Sym 2 := .prec (.proj 0) (lam (a1 stripS (x_ 0)))
/-- Does a scheme appear after `m` signs `∀` have been removed from `a`? -/
def tstAt : Sym 2 := lam (a2 tst (a2 strips (x_ 0) (x_ 1)) (x_ 0))
/-- The value is `0` if `tstAt (i, a) = 0` for some `i ≤ m`. -/
def upTo : Sym 2 := .prec (lam (a2 tstAt .zero (x_ 0)))
  (lam (a3 cond (x_ 0) .zero (a2 tstAt (x_ 1).succ (x_ 2))))
/-- The value is `0` exactly at the numbers of the logical axioms. -/
def logS : Sym 1 := lam (a2 upTo (x_ 0) (x_ 0))

lemma ev_prec0 {k : ℕ} (g : Sym k) (h : Sym (k + 2)) (v : Fin k → ℕ) :
    (Sym.prec g h).ev (Matrix.vecCons 0 v) = g.ev v := rfl
lemma ev_precS {k : ℕ} (g : Sym k) (h : Sym (k + 2)) (a : ℕ) (v : Fin k → ℕ) :
    (Sym.prec g h).ev (Matrix.vecCons (a + 1) v) =
      h.ev (Matrix.vecCons ((Sym.prec g h).ev (Matrix.vecCons a v)) (Matrix.vecCons a v)) := rfl

lemma ev_stripS (c : ℕ) : stripS.ev ![c] = strip c := by simp [stripS, strip, p1, P1]
lemma ev_strips (a : ℕ) : ∀ m, strips.ev ![m, a] = strip^[m] a
  | 0 => rfl
  | m + 1 => by
    refine Eq.trans (b := (lam (a1 stripS (x_ 0)) : Sym 3).ev ![strips.ev ![m, a], m, a]) ?_ ?_
    · exact ev_precS _ _ m ![a]
    · rw [ev_lam]
      simp only [ev_a1, ev_x, Matrix.cons_val_zero, ev_stripS]
      rw [ev_strips a m, Function.iterate_succ_apply']
lemma ev_tstAt (m a : ℕ) : tstAt.ev ![m, a] = tst.ev ![strip^[m] a, m] := by
  simp [tstAt, ev_strips]
lemma ev_upTo (a : ℕ) : ∀ m, upTo.ev ![m, a] = 0 ↔ ∃ i ≤ m, tst.ev ![strip^[i] a, i] = 0
  | 0 => by
    have : upTo.ev ![0, a] = (lam (a2 tstAt .zero (x_ 0)) : Sym 1).ev ![a] :=
      ev_prec0 _ _ ![a]
    rw [this]; simp [ev_tstAt]
  | m + 1 => by
    have : upTo.ev ![m + 1, a] =
      (lam (a3 cond (x_ 0) .zero (a2 tstAt (x_ 1).succ (x_ 2))) : Sym 3).ev
        ![upTo.ev ![m, a], m, a] := ev_precS _ _ m ![a]
    rw [this, ev_lam]
    simp only [ev_a3, ev_x, ev_cond, ev_z, ev_a2, ev_S, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ev_tstAt]
    split_ifs with h
    · obtain ⟨i, hi, e⟩ := (ev_upTo a m).1 h
      exact ⟨fun _ => ⟨i, by omega, e⟩, fun _ => rfl⟩
    · refine ⟨fun e => ⟨m + 1, le_rfl, e⟩, fun ⟨i, hi, e⟩ => ?_⟩
      rcases hi.lt_or_eq with hi | rfl
      · exact absurd ((ev_upTo a m).2 ⟨i, by omega, e⟩) h
      · exact e

lemma strip_0 : ∀ m, strip^[m] 0 = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply, strip, H_0]; exact strip_0 m

lemma lg_iff (m : ℕ) : ∀ {n : ℕ} (B : Fm Empty n), tst.ev ![strip^[m] (numb B), n + m] = 0 → Lg B := by
  induction m with
  | zero => exact fun B h => .sch ((tst_iff B).1 h)
  | succ m ih =>
    intro n B h
    rw [Function.iterate_succ_apply] at h
    by_cases hB : H (numb B) = 8
    · cases B with
      | all A =>
        refine .all (ih A ?_)
        rw [numb_all, strip, H_node, P1_node, ite_eq_left rfl] at h
        rw [show n + 1 + m = n + (m + 1) by omega]; exact h
      | eq s t => exact absurd ((H_node 4 _ _).symm.trans hB) (by decide)
      | ne s t => exact absurd ((H_node 5 _ _).symm.trans hB) (by decide)
      | and s t => exact absurd ((H_node 6 _ _).symm.trans hB) (by decide)
      | or s t => exact absurd ((H_node 7 _ _).symm.trans hB) (by decide)
      | ex s => exact absurd ((H_node 9 _ _).symm.trans hB) (by decide)
    · rw [strip, ite_eq_right hB, strip_0] at h
      exact absurd h (tst_0 _)

lemma lg_strip {n : ℕ} {B : Fm Empty n} (h : Lg B) :
    ∃ m ≤ numb B, tst.ev ![strip^[m] (numb B), n + m] = 0 := by
  induction h with
  | sch h => exact ⟨0, Nat.zero_le _, (tst_iff _).2 h⟩
  | @all n A _ ih =>
    obtain ⟨m, hm, e⟩ := ih
    refine ⟨m + 1, ?_, ?_⟩
    · rw [numb_all]; have := (node_lt 8 (numb A) 0).1; omega
    · rw [Function.iterate_succ_apply, numb_all, strip, H_node, P1_node, ite_eq_left rfl]
      rw [show n + (m + 1) = n + 1 + m by omega]; exact e

/-- The set of the logical axioms is primitive recursive. -/
lemma logS_iff (A : Fm Empty 0) : logS.ev ![numb A] = 0 ↔ Lg A := by
  have : logS.ev ![numb A] = upTo.ev ![numb A, numb A] := by simp [logS]
  rw [this, ev_upTo]
  constructor
  · rintro ⟨m, _, e⟩; exact lg_iff m A (by rwa [Nat.zero_add])
  · intro h
    obtain ⟨m, hm, e⟩ := lg_strip h
    exact ⟨m, hm, by rwa [Nat.zero_add] at e⟩

end Arche.Lessons.TypesAndTruth.Schemes
