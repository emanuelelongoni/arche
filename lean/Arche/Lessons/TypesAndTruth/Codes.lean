import Arche.Lessons.TypesAndTruth.Pairs

/-!
# The numbers of formulas

A symbol, a term or a formula is written as a binary tree with nodes `(t, a, b)`, where the tag `t`
tells the kind of the node, and trees are numbered with the pairs of `Pairs.lean`. The same
description gives the number of a formula and, in a model of `PA`, the element that `PA` takes for
the number of a formula into which numerals have been inserted.
-/

noncomputable section
namespace Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models

variable {P Q : Type} {n m : ℕ} {I : Mod}

/-! ### More symbols -/

lemma eqt_def (x y : I.M) : I.fn eqt ![x, y] =
    I.fn add ![I.fn sub ![x, y], I.fn sub ![y, x]] := by simp [eqt, fn_lam]

lemma eq_of_eqt {x y : I.M} (h : I.fn eqt ![x, y] = I.z) : x = y := by
  rw [eqt_def] at h
  obtain ⟨c, e | e⟩ := total x y
  · rw [e, add_sub', Models.sub_add, add_z] at h
    rw [e, h, add_z]
  · rw [e, add_sub', Models.sub_add, z_add] at h
    rw [e, h, add_z]

lemma num_inj {i j : ℕ} (h : I.num i = I.num j) : i = j := by
  induction i generalizing j with
  | zero => cases j with
    | zero => rfl
    | succ j => exact absurd h.symm (Mod.S_ne _)
  | succ i ih => cases j with
    | zero => exact absurd h (Mod.S_ne _)
    | succ j => exact congrArg _ (ih (Mod.S_inj h))

/-- Compare a tag. -/
@[simp] lemma cond_eqt (i j : ℕ) (a b : I.M) :
    I.fn cond ![I.fn eqt ![I.num i, I.num j], a, b] = if i = j then a else b := by
  split_ifs with h
  · rw [h, eqt_self, cond_z]
  · rcases Mod.cases (I.fn eqt ![I.num i, I.num j]) with e | ⟨y, e⟩
    · exact absurd (num_inj (eq_of_eqt e)) h
    · rw [e, cond_S]

lemma num0 : I.num 0 = I.z := rfl

/-- A node of a tree. -/
def nod : Sym 3 := lam (a2 nd (x_ 0) (a2 nd (x_ 1) (x_ 2)))
@[simp] lemma fn_nod (t a b : I.M) : I.fn nod ![t, a, b] = I.fn nd ![t, I.fn nd ![a, b]] := by
  simp [nod, fn_lam]

/-- The recursion for `rec2`: the values at the two parts are kept beside the value. -/
def rstep (g : Sym 6) : Sym 5 := lam (a2 nd
  (a3 cond (x_ 1) .zero (.app g ![x_ 0, a1 hd (x_ 1), a1 tl (x_ 1), a1 hd (a1 tl (x_ 3)),
    a1 tl (a1 tl (x_ 3)), x_ 4]))
  (a2 nd (a1 hd (x_ 2)) (a1 hd (x_ 3))))

/-- Recursion over trees: the value at the node `(t, a, b)` is `g (t, a, b, f a, f b, e)`. -/
def rec2 (g : Sym 6) : Sym 2 := lam (a1 hd (a2 (trec (rstep g)) (x_ 0) (x_ 1)))

lemma fn_rstep (g : Sym 6) (x y u v e : I.M) : I.fn (rstep g) ![x, y, u, v, e] = I.fn nd
    ![I.fn cond ![y, I.z, I.fn g ![x, I.fn hd ![y], I.fn tl ![y], I.fn hd ![I.fn tl ![v]],
      I.fn tl ![I.fn tl ![v]], e]], I.fn nd ![I.fn hd ![u], I.fn hd ![v]]] := by
  simp only [rstep, fn_lam, tm_a2, tm_a3, tm_a1, tm_x, tm_z, Interp.tm]
  have : ∀ {a b c : I.M}, a = b → I.fn nd ![I.fn cond ![y, I.z, a], c] =
    I.fn nd ![I.fn cond ![y, I.z, b], c] := fun h => h ▸ rfl
  refine this (congrArg (I.fn g) ?_); funext i; fin_cases i <;> simp

@[simp] lemma hd_z : I.fn hd ![I.z] = I.z := by simp [hd, fst', snd', root, fn_lam, prec0]
@[simp] lemma tl_z : I.fn tl ![I.z] = I.z := by simp [tl, snd', root, fn_lam, prec0]

@[simp] lemma rec2_z (g : Sym 6) (e : I.M) : I.fn (rec2 g) ![I.z, e] = I.z := by
  simp [rec2, fn_lam, trec_z]
lemma rec2_nil (g : Sym 6) (t e : I.M) : I.fn (rec2 g) ![I.fn nd ![t, I.z], e] = I.z := by
  simp [rec2, fn_lam, trec_nd, fn_rstep]
lemma rec2_nod (g : Sym 6) (t a b e : I.M) : I.fn (rec2 g) ![I.fn nod ![t, a, b], e] =
    I.fn g ![t, a, b, I.fn (rec2 g) ![a, e], I.fn (rec2 g) ![b, e], e] := by
  have : ∀ u v : I.M, I.fn cond ![I.fn nd ![a, b], u, v] = v := fun u v => by rw [nd_S, cond_S]
  simp only [rec2, fn_lam, tm_a1, tm_a2, tm_x, Matrix.cons_val_zero, Matrix.cons_val_one,
    fn_nod, trec_nd, fn_rstep, hd_nd, tl_nd, this]

/-! ### Trees for symbols, terms and formulas -/

section trees
variable {C D : Type} (nu : ℕ → C) (c : C → C → C → C)

/-- `k` arguments, one after the other. -/
def args (t : C) (s : C) : (k : ℕ) → (Fin k → C) → C
  | 0, _ => s
  | k + 1, a => c t (args t s k fun i => a i.castSucc) (a (Fin.last k))

def symT : {k : ℕ} → Sym k → C
  | _, .zero => c (nu 10) (nu 0) (nu 0)
  | _, .succ => c (nu 11) (nu 0) (nu 0)
  | k, .proj i => c (nu 12) (nu k) (nu i)
  | k, .comp (r := r) f u =>
      c (nu 15) (args c (nu 14) (c (nu 13) (nu k) (symT f)) r fun j => symT (u j)) (nu 0)
  | _, .prec g h => c (nu 16) (symT g) (symT h)

def tmT (ρ : P ⊕ ℕ → C) : Tm (P ⊕ Fin n) → C
  | .var (.inl p) => ρ (.inl p)
  | .var (.inr i) => ρ (.inr i)
  | .app (k := k) f a => args c (nu 3) (c (nu 2) (symT nu c f) (nu 0)) k fun i => tmT ρ (a i)

/-- The tree of a formula, where `ρ` stands at the places of the constants and variables. -/
def fmT (ρ : P ⊕ ℕ → C) : {n : ℕ} → Fm P n → C
  | _, .eq s t => c (nu 4) (tmT nu c ρ s) (tmT nu c ρ t)
  | _, .ne s t => c (nu 5) (tmT nu c ρ s) (tmT nu c ρ t)
  | _, .and A B => c (nu 6) (fmT ρ A) (fmT ρ B)
  | _, .or A B => c (nu 7) (fmT ρ A) (fmT ρ B)
  | _, .all A => c (nu 8) (fmT ρ A) (nu 0)
  | _, .ex A => c (nu 9) (fmT ρ A) (nu 0)

variable {nu c} {nu' : ℕ → D} {c' : D → D → D → D} (φ : C → D) (h1 : ∀ n, φ (nu n) = nu' n)
  (h2 : ∀ t a b, φ (c t a b) = c' (φ t) (φ a) (φ b))
include h1 h2

omit h1 in
lemma map_args (t s : C) : ∀ (k : ℕ) (a : Fin k → C),
    φ (args c t s k a) = args c' (φ t) (φ s) k fun i => φ (a i)
  | 0, _ => rfl
  | k + 1, a => by simp only [args, h2, map_args t s k]

lemma map_sym {k : ℕ} (f : Sym k) : φ (symT nu c f) = symT nu' c' f := by
  induction f with
  | zero => simp only [symT, h1, h2]
  | succ => simp only [symT, h1, h2]
  | proj i => simp only [symT, h1, h2]
  | comp f u hf hu => simp only [symT, h1, h2, map_args φ h2, hf, hu]
  | prec g h hg hh => simp only [symT, h1, h2, hg, hh]

lemma map_tm (ρ : P ⊕ ℕ → C) (t : Tm (P ⊕ Fin n)) :
    φ (tmT nu c ρ t) = tmT nu' c' (fun x => φ (ρ x)) t := by
  induction t with
  | var x => rcases x with p | i <;> rfl
  | app f a ih => simp only [tmT, h1, h2, map_args φ h2, map_sym φ h1 h2, ih]

lemma map_fm (ρ : P ⊕ ℕ → C) (A : Fm P n) :
    φ (fmT nu c ρ A) = fmT nu' c' (fun x => φ (ρ x)) A := by
  induction A with
  | eq s t => simp only [fmT, h1, h2, map_tm φ h1 h2]
  | ne s t => simp only [fmT, h1, h2, map_tm φ h1 h2]
  | and A B ia ib => simp only [fmT, h1, h2, ia, ib]
  | or A B ia ib => simp only [fmT, h1, h2, ia, ib]
  | all A ih => simp only [fmT, h1, h2, ih]
  | ex A ih => simp only [fmT, h1, h2, ih]
end trees

/-! ### Numbers, in `ℕ` and in a model -/

/-- The number of a node. It is sealed, so that Lean does not compute with these large numbers. -/
opaque sealedNode : {f : ℕ → ℕ → ℕ → ℕ // ∀ t a b, f t a b = nod.ev ![t, a, b]} :=
  ⟨fun t a b => nod.ev ![t, a, b], fun _ _ _ => rfl⟩
/-- The number of the node `(t, a, b)`. -/
def node (t a b : ℕ) : ℕ := sealedNode.1 t a b
lemma node_def (t a b : ℕ) : node t a b = nod.ev ![t, a, b] := sealedNode.2 t a b
/-- The number of a symbol. -/
def symN {k : ℕ} (f : Sym k) : ℕ := symT id node f
/-- Constants are used only for formulas with parameters. Here a parameter is a number. -/
def vars (p : P → ℕ) : P ⊕ ℕ → ℕ := Sum.elim (fun x => node 17 (p x) 0) fun i => node 1 i 0
def tmN (t : Tm (Empty ⊕ Fin n)) : ℕ := tmT id node (vars Empty.elim) t
/-- The number of a formula. -/
def numb (A : Fm Empty n) : ℕ := fmT id node (vars Empty.elim) A

variable (I) in
def nodI (t a b : I.M) : I.M := I.fn nod ![t, a, b]
variable (I) in
/-- What `PA` takes for the number of the formula into which the trees `ρ` are inserted. -/
def fmI (ρ : ℕ → I.M) (A : Fm Empty n) : I.M := fmT I.num (nodI I) (Sum.elim Empty.elim ρ) A
variable (I) in
def tmI (ρ : ℕ → I.M) (t : Tm (Empty ⊕ Fin n)) : I.M :=
  tmT I.num (nodI I) (Sum.elim Empty.elim ρ) t

lemma num_node (t a b : ℕ) : I.num (node t a b) = nodI I (I.num t) (I.num a) (I.num b) := by
  rw [node_def, nodI, ← fn_num]; congr 1; funext i; fin_cases i <;> rfl

lemma num_code (A : Fm Empty n) :
    I.num (numb A) = fmI I (fun i => nodI I (I.num 1) (I.num i) I.z) A := by
  rw [numb, map_fm (nu := id) (nu' := I.num) (c' := nodI I) I.num (fun _ => rfl) num_node, fmI]
  congr 1; funext x; rcases x with x | i
  · exact x.elim
  · exact num_node 1 i 0

/-- The function with the value `p` at `0` that puts a node with the tag `3` and the first part
`q` before the last value. -/
def pre (p q : ℕ) : Sym 1 := .prec (lam (.num p)) (lam (a3 nod (.num 3) (.num q) (x_ 0)))
lemma pre_z (p q : ℕ) : I.fn (pre p q) ![I.z] = I.num p := by simp [pre, prec0, fn_lam]
lemma pre_S (p q : ℕ) (x : I.M) : I.fn (pre p q) ![I.S x] =
    nodI I (I.num 3) (I.num q) (I.fn (pre p q) ![x]) := by
  simp only [pre]; rw [precS]; simp [fn_lam, nodI]

/-- The number of the numeral of `x`: the letter `S` is written before the numeral of `x`. -/
def numS : Sym 1 := pre (tmN (n := 0) .zero) (node 2 (symN .succ) 0)

lemma numS_z : I.fn numS ![I.z] = I.num (tmN (n := 0) .zero) := pre_z _ _
lemma numS_S (x : I.M) : I.fn numS ![I.S x] =
    nodI I (I.num 3) (I.num (node 2 (symN .succ) 0)) (I.fn numS ![x]) := pre_S _ _ _

lemma tmN_zero : tmN (n := n) .zero = node 2 (symN .zero) 0 := rfl
lemma tmN_succ (t : Tm (Empty ⊕ Fin n)) :
    tmN t.succ = node 3 (node 2 (symN .succ) 0) (tmN t) := rfl
lemma numS_num (n k : ℕ) : I.fn numS ![I.num k] = I.num (tmN (n := n) (.num k)) := by
  induction k with
  | zero => rw [num0, numS_z, Tm.num, tmN_zero, tmN_zero]
  | succ k ih => rw [Mod.num, numS_S, ih, Tm.num, tmN_succ, ← num_node]

/-- The negation, formed by exchanging. -/
def neg : Sym 1 := lam (a2 (rec2 (lam
  (a3 cond (a2 eqt (x_ 0) (.num 4)) (a3 nod (.num 5) (x_ 1) (x_ 2))
  (a3 cond (a2 eqt (x_ 0) (.num 5)) (a3 nod (.num 4) (x_ 1) (x_ 2))
  (a3 cond (a2 eqt (x_ 0) (.num 6)) (a3 nod (.num 7) (x_ 3) (x_ 4))
  (a3 cond (a2 eqt (x_ 0) (.num 7)) (a3 nod (.num 6) (x_ 3) (x_ 4))
  (a3 cond (a2 eqt (x_ 0) (.num 8)) (a3 nod (.num 9) (x_ 3) .zero)
    (a3 nod (.num 8) (x_ 3) .zero)))))))) (x_ 0) .zero)

section
variable (a b : I.M)
@[simp] lemma neg4 : I.fn neg ![nodI I (I.num 4) a b] = nodI I (I.num 5) a b := by
  simp [neg, fn_lam, nodI, rec2_nod, -fn_nod]
@[simp] lemma neg5 : I.fn neg ![nodI I (I.num 5) a b] = nodI I (I.num 4) a b := by
  simp [neg, fn_lam, nodI, rec2_nod, -fn_nod]
@[simp] lemma neg6 : I.fn neg ![nodI I (I.num 6) a b] =
    nodI I (I.num 7) (I.fn neg ![a]) (I.fn neg ![b]) := by
  simp [neg, fn_lam, nodI, rec2_nod, -fn_nod]
@[simp] lemma neg7 : I.fn neg ![nodI I (I.num 7) a b] =
    nodI I (I.num 6) (I.fn neg ![a]) (I.fn neg ![b]) := by
  simp [neg, fn_lam, nodI, rec2_nod, -fn_nod]
@[simp] lemma neg8 : I.fn neg ![nodI I (I.num 8) a b] =
    nodI I (I.num 9) (I.fn neg ![a]) I.z := by
  simp [neg, fn_lam, nodI, rec2_nod, -fn_nod]
@[simp] lemma neg9 : I.fn neg ![nodI I (I.num 9) a b] =
    nodI I (I.num 8) (I.fn neg ![a]) I.z := by
  simp [neg, fn_lam, nodI, rec2_nod, -fn_nod]
end

lemma fmI_neg (ρ : ℕ → I.M) (A : Fm Empty n) : fmI I ρ A.neg = I.fn neg ![fmI I ρ A] := by
  induction A <;> simp_all [fmI, Fm.neg, fmT, num0]

/-- Replace the tree at each variable, and leave the symbols unchanged. -/
def mapv (s : Sym 2) : Sym 2 := rec2 (lam
  (a3 cond (a2 eqt (x_ 0) (.num 1)) (a2 s (x_ 1) (x_ 5))
  (a3 cond (a2 eqt (x_ 0) (.num 2)) (a3 nod (x_ 0) (x_ 1) (x_ 2)) (a3 nod (x_ 0) (x_ 3) (x_ 4)))))

/-- Insert the numeral of `x` for the variable `0`, and renumber the other variables. The symbol
`s` belongs to the function that gives the number of a numeral. -/
def insS (s : Sym 1) : Sym 2 :=
  lam (a3 cond (x_ 0) (a1 s (x_ 1)) (a3 nod (.num 1) (a1 pred (x_ 0)) .zero))
def sbt' (s : Sym 1) : Sym 2 := mapv (insS s)

section
variable (a b x : I.M)
section
variable (s : Sym 1)
lemma sbt'_var0 : I.fn (sbt' s) ![nodI I (I.num 1) I.z b, x] = I.fn s ![x] := by
  simp [sbt', mapv, insS, fn_lam, nodI, rec2_nod, -fn_nod]
lemma sbt'_varS : I.fn (sbt' s) ![nodI I (I.num 1) (I.S a) b, x] = nodI I (I.num 1) a I.z := by
  simp [sbt', mapv, insS, fn_lam, nodI, rec2_nod, -fn_nod]
lemma sbt'_sym : I.fn (sbt' s) ![nodI I (I.num 2) a b, x] = nodI I (I.num 2) a b := by
  simp [sbt', mapv, insS, fn_lam, nodI, rec2_nod, -fn_nod]
lemma sbt'_nod (t : ℕ) (h1 : t ≠ 1) (h2 : t ≠ 2) : I.fn (sbt' s) ![nodI I (I.num t) a b, x] =
    nodI I (I.num t) (I.fn (sbt' s) ![a, x]) (I.fn (sbt' s) ![b, x]) := by
  simp [sbt', mapv, insS, fn_lam, nodI, rec2_nod, -fn_nod, h1, h2]
end

/-- `sbt (a, x)` -/
def sbt : Sym 2 := sbt' numS
@[simp] lemma sbt_z : I.fn sbt ![I.z, x] = I.z := rec2_z _ _
lemma sbt_var0 : I.fn sbt ![nodI I (I.num 1) I.z b, x] = I.fn numS ![x] := sbt'_var0 _ _ _
lemma sbt_varS : I.fn sbt ![nodI I (I.num 1) (I.S a) b, x] = nodI I (I.num 1) a I.z :=
  sbt'_varS _ _ _ _
lemma sbt_sym : I.fn sbt ![nodI I (I.num 2) a b, x] = nodI I (I.num 2) a b := sbt'_sym _ _ _ _
lemma sbt_nod (t : ℕ) (h1 : t ≠ 1) (h2 : t ≠ 2) : I.fn sbt ![nodI I (I.num t) a b, x] =
    nodI I (I.num t) (I.fn sbt ![a, x]) (I.fn sbt ![b, x]) := sbt'_nod _ _ _ _ t h1 h2

lemma sbt_args (s : I.M) : ∀ (k : ℕ) (a : Fin k → I.M),
    I.fn sbt ![args (nodI I) (I.num 3) s k a, x] =
      args (nodI I) (I.num 3) (I.fn sbt ![s, x]) k fun i => I.fn sbt ![a i, x]
  | 0, _ => rfl
  | k + 1, a => by simp only [args, sbt_nod _ _ _ 3 (by decide) (by decide), sbt_args s k]

/-- Nothing is inserted into a numeral. -/
lemma sbt_numS (y : I.M) : I.fn sbt ![I.fn numS ![y], x] = I.fn numS ![y] := by
  refine Mod.ind_eq (f := fun y => I.fn sbt ![I.fn numS ![y], x]) (g := fun y => I.fn numS ![y])
    (by tm) (by tm) ?_ (fun y ih => ?_) y
  · simp only [numS_z, tmN_zero, num_node, sbt_sym]
  · simp only [numS_S, sbt_nod _ _ _ 3 (by decide) (by decide), num_node, sbt_sym, ih]

lemma sbt_tm (ρ : ℕ → I.M) (t : Tm (Empty ⊕ Fin n)) :
    I.fn sbt ![tmI I ρ t, x] = tmI I (fun i => I.fn sbt ![ρ i, x]) t := by
  induction t with
  | var y => rcases y with y | i
             · exact y.elim
             · rfl
  | app f a ih => simp only [tmI, tmT, sbt_args, sbt_sym] at ih ⊢; simp only [ih]

lemma sbt_fm (ρ : ℕ → I.M) (A : Fm Empty n) :
    I.fn sbt ![fmI I ρ A, x] = fmI I (fun i => I.fn sbt ![ρ i, x]) A := by
  induction A with
  | eq s t =>
    have := sbt_tm x ρ s; have := sbt_tm x ρ t
    simp_all only [fmI, tmI, fmT, sbt_nod _ _ _ 4 (by decide) (by decide)]
  | ne s t =>
    have := sbt_tm x ρ s; have := sbt_tm x ρ t
    simp_all only [fmI, tmI, fmT, sbt_nod _ _ _ 5 (by decide) (by decide)]
  | and A B ia ib => simp_all only [fmI, fmT, sbt_nod _ _ _ 6 (by decide) (by decide)]
  | or A B ia ib => simp_all only [fmI, fmT, sbt_nod _ _ _ 7 (by decide) (by decide)]
  | all A ih => simp_all only [fmI, fmT, sbt_nod _ _ _ 8 (by decide) (by decide), num0, sbt_z]
  | ex A ih => simp_all only [fmI, fmT, sbt_nod _ _ _ 9 (by decide) (by decide), num0, sbt_z]
end

/-- The trees at the variables after `e` has been inserted for the first `j` variables. -/
def ins (I : Mod) (e : ℕ → I.M) (j i : ℕ) : I.M :=
  if i < j then I.fn numS ![e i] else nodI I (I.num 1) (I.num (i - j)) I.z

lemma sbt_ins (e : ℕ → I.M) (j i : ℕ) : I.fn sbt ![ins I e j i, e j] = ins I e (j + 1) i := by
  unfold ins
  split_ifs with h h' h'
  · exact sbt_numS _ _
  · omega
  · obtain rfl : i = j := by omega
    rw [Nat.sub_self]; exact sbt_var0 _ _
  · obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - (j + 1), by omega⟩
    rw [show j + 1 + d - j = d + 1 by omega, show j + 1 + d - (j + 1) = d by omega]
    exact sbt_varS _ _ _

lemma sbt_fmI (e : ℕ → I.M) (j : ℕ) (A : Fm Empty n) :
    I.fn sbt ![fmI I (ins I e j) A, e j] = fmI I (ins I e (j + 1)) A := by
  rw [sbt_fm]; congr 1; funext i; exact sbt_ins e j i

lemma num_code' (e : ℕ → I.M) (A : Fm Empty n) : I.num (numb A) = fmI I (ins I e 0) A := by
  rw [num_code]; congr 1

end Arche.Lessons.TypesAndTruth.Codes
