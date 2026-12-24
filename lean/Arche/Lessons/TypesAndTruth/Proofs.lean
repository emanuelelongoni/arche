import Arche.Lessons.TypesAndTruth.FixedPoint

/-!
# The numbers of proofs

Steps 1 to 3 of `logic.diagonal.second-incompleteness.proof`: the symbol `th`, the first two
conditions, and the provability of the computations.
-/

noncomputable section
namespace Arche.Lessons.TypesAndTruth.Proofs
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Recognise
open Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.TypesAndTruth.FixedPoint

attribute [local irreducible] rec2 nd hd tl neg srt sbt logS
variable {n : ℕ} {I : Mod}

/-! ### Step 1: the symbol `th` -/

/-- `0` at the kind of a formula with at most one free variable. -/
def one : Sym 1 := lam (pl (eqn (kd (x_ 0)) 4) (a2 sub (.num 1) (vr (x_ 0))))
/-- `0` exactly at the numbers of the sentences that are logical axioms or belong to `T`, where
`t` decides whether a sentence belongs to `T`. -/
def axS (t : Sym 1) : Sym 1 := lam (pl (pl (eqn (kd (a1 srt (x_ 0))) 4) (vr (a1 srt (x_ 0))))
  (a3 cond (a1 logS (x_ 0)) .zero (a1 t (x_ 0))))
/-- The recursion gives one more than the number of the sentence, and `0` if there is no proof.
In this case the number `d` of `0 = 0` is taken. -/
def fixd (d : ℕ) : Sym 1 := lam (a3 cond (x_ 0) (.num d) (a1 pred (x_ 0)))

/-- The number of the sentence that is proved by a tree: `(0, a, _)` is an axiom, `(1, p, q)` is an
application of the rule, and `(2, a, x)` is the proof of `∀z A(z) → A(x)`. -/
def stp (t : Sym 1) (d : ℕ) : Sym 6 := lam
  (a3 cond (a2 eqt (x_ 0) (.num 0)) (a3 cond (a1 (axS t) (x_ 1)) (x_ 1) (.num d))
  (a3 cond (a2 eqt (x_ 0) (.num 1))
    (a3 cond (a2 eqt (a1 (fixd d) (x_ 3)) (a2 impS (a1 (fixd d) (x_ 4)) (p2 (a1 (fixd d) (x_ 3)))))
      (p2 (a1 (fixd d) (x_ 3))) (.num d))
  (a3 cond (a2 eqt (x_ 0) (.num 2))
    (a3 cond (a1 one (a1 srt (x_ 1))) (a2 impS (a3 nod (.num 8) (x_ 1) .zero) (a2 sbt (x_ 1) (x_ 2)))
      (.num d)) (.num d)))).succ
def thS (t : Sym 1) (d : ℕ) : Sym 1 := lam (a1 (fixd d) (a2 (rec2 (stp t d)) (x_ 0) .zero))

variable (I) in
/-- What `PA` takes for the number of `A → B`. -/
def imI (u v : I.M) : I.M := nodI I (I.num 7) (I.fn neg ![u]) v

lemma fn_impS (u v : I.M) : I.fn impS ![u, v] = imI I u v := by
  simp [impS, fn_lam, imI, nodI, -fn_nod]

section
variable (t : Sym 1) (d : ℕ)
lemma fixd_S (x : I.M) : I.fn (fixd d) ![I.S x] = x := by simp [fixd, fn_lam]

lemma thS_nod (s a b : I.M) : I.fn (thS t d) ![I.fn nod ![s, a, b]] = I.fn (lam
  (a3 cond (a2 eqt (x_ 0) (.num 0)) (a3 cond (a1 (axS t) (x_ 1)) (x_ 1) (.num d))
  (a3 cond (a2 eqt (x_ 0) (.num 1))
    (a3 cond (a2 eqt (x_ 3) (a2 impS (x_ 4) (p2 (x_ 3)))) (p2 (x_ 3)) (.num d))
  (a3 cond (a2 eqt (x_ 0) (.num 2))
    (a3 cond (a1 one (a1 srt (x_ 1))) (a2 impS (a3 nod (.num 8) (x_ 1) .zero) (a2 sbt (x_ 1) (x_ 2)))
      (.num d)) (.num d)))) : Sym 5)
      ![s, a, b, I.fn (thS t d) ![a], I.fn (thS t d) ![b]] := by
  have h : ∀ c, I.fn (thS t d) ![c] = I.fn (fixd d) ![I.fn (rec2 (stp t d)) ![c, I.z]] :=
    fun c => by simp [thS, fn_lam]
  rw [h, h, h, rec2_nod, stp, fn_lam, tm_S, fixd_S, fn_lam]
  simp [p2]

lemma th0 (a b : I.M) : I.fn (thS t d) ![I.fn nod ![I.num 0, a, b]] =
    I.fn cond ![I.fn (axS t) ![a], a, I.num d] := by
  rw [thS_nod, fn_lam]; simp
/-- The equation at the end of the first step. -/
lemma th1 {p q u v : I.M} (h : I.fn (thS t d) ![p] = imI I u v) (h' : I.fn (thS t d) ![q] = u) :
    I.fn (thS t d) ![I.fn nod ![I.num 1, p, q]] = v := by
  rw [thS_nod, fn_lam, h, h']
  have : ∀ w : I.M, I.fn tl ![I.fn tl ![imI I u w]] = w := fun w => by simp [imI, nodI]
  simp [p2, this, fn_impS]
lemma th2 {a : I.M} (x : I.M) (h : I.fn one ![I.fn srt ![a]] = I.z) :
    I.fn (thS t d) ![I.fn nod ![I.num 2, a, x]] =
      imI I (nodI I (I.num 8) a I.z) (I.fn sbt ![a, x]) := by
  rw [thS_nod, fn_lam]
  simp [h, fn_impS, nodI, -fn_nod]
end

lemma ev_one (s : ℕ) : one.ev ![s] = 0 ↔ kk s = 4 ∧ kv s ≤ 1 := by
  simp [one, Nat.sub_eq_zero_iff_le]

lemma ev_fixd (d c : ℕ) : (fixd d).ev ![c] = if c = 0 then d else c - 1 := by simp [fixd]

lemma ev_thS (t : Sym 1) (d s a b : ℕ) : (thS t d).ev ![node s a b] =
    if s = 0 then (if (axS t).ev ![a] = 0 then a else d) else
    if s = 1 then (if (thS t d).ev ![a] = im ((thS t d).ev ![b]) (P2 ((thS t d).ev ![a])) then
      P2 ((thS t d).ev ![a]) else d) else
    if s = 2 then (if kk (sr a) = 4 ∧ kv (sr a) ≤ 1 then im (node 8 a 0) (sbt.ev ![a, b])
      else d) else d := by
  have h : ∀ c, (thS t d).ev ![c] = (fixd d).ev ![(rec2 (stp t d)).ev ![c, 0]] :=
    fun c => by simp only [thS, ev_lam, ev_a1, ev_a2, ev_x, ev_z, Matrix.cons_val_zero]
  have o : ∀ c, (one.ev ![srt.ev ![c]] = 0) = (kk (sr c) = 4 ∧ kv (sr c) ≤ 1) :=
    fun c => propext (ev_one _)
  rw [h, rec2_node, h a, h b]
  generalize (rec2 (stp t d)).ev ![a, 0] = u
  generalize (rec2 (stp t d)).ev ![b, 0] = v
  rw [stp, ev_lam, ev_S, ev_fixd (c := _ + 1), ite_eq_right (Nat.succ_ne_zero _),
    Nat.add_sub_cancel]
  simp only [ev_a1, ev_a2, ev_a3, ev_x, ev_z, ev_cond, ev_eqt, Tm.ev_num, p2, ev_impS,
    ev_nod, o, P2, ev_tl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr!

/-! ### The values of `th` in `ℕ` -/

/-- The assumptions on `T`: it contains the axioms of `PA`, and a primitive recursive function
decides from the number of a sentence whether it belongs to `T`. -/
structure Theory (T : Fm Empty 0 → Prop) (t : Sym 1) : Prop where
  pa : ∀ E, IsAxiom E → T E
  dec : ∀ A, t.ev ![numb A] = 0 ↔ T A

/-- The sentence `0 = 0`. -/
def triv : Fm Empty 0 := .eq .zero .zero
/-- `th` for the theory with the test `t` -/
def th (t : Sym 1) : Sym 1 := thS t (numb triv)

section standard
variable {T : Fm Empty 0 → Prop} {t : Sym 1} (hT : Theory T t)
include hT

lemma axS_iff (c : ℕ) : (axS t).ev ![c] = 0 ↔ ∃ A : Fm Empty 0, numb A = c ∧ (Lg A ∨ T A) := by
  have e : (axS t).ev ![c] = 0 ↔ (kk (sr c) = 4 ∧ kv (sr c) ≤ 0) ∧
      (logS.ev ![c] = 0 ∨ t.ev ![c] = 0) := by
    simp only [axS, ev_lam, ev_pl, ev_eqn, ev_kd, ev_vr, ev_a1, ev_a3, ev_cond, ev_z, ev_x,
      Nat.add_eq_zero_iff, Matrix.cons_val_zero, Nat.le_zero, sr]
    refine and_congr Iff.rfl ?_
    split_ifs with h <;> simp [h]
  rw [e, is_code]
  constructor
  · rintro ⟨⟨A, rfl⟩, h⟩; rw [logS_iff, hT.dec] at h; exact ⟨A, rfl, h⟩
  · rintro ⟨A, rfl, h⟩; exact ⟨⟨A, rfl⟩, by rwa [logS_iff, hT.dec]⟩

lemma triv_proves : Hil {B | T B} triv := complete hT.pa fun _I _ => rfl

/-- Each number is the number of a proof, and `th` gives the number of a provable sentence. -/
lemma th_sound (p : ℕ) : ∃ A, Hil {B | T B} A ∧ (th t).ev ![p] = numb A := by
  have dflt : ∃ A, Hil {B | T B} A ∧ numb triv = numb A := ⟨_, triv_proves hT, rfl⟩
  induction p using Nat.strong_induction_on with | _ p ih =>
  rcases node_or p with ⟨s, a, b, rfl⟩ | h
  swap
  · have : (th t).ev ![p] = numb triv := by
      simp only [th, thS, ev_lam, ev_a1, ev_a2, ev_x, ev_z, Matrix.cons_val_zero, h, fixd, ev_a3,
        ev_cond, Tm.ev_num, ite_true]
    rw [this]; exact dflt
  obtain ⟨A, hA, eA⟩ := ih a (node_lt s a b).1
  obtain ⟨B, hB, eB⟩ := ih b (node_lt s a b).2
  have e := ev_thS t (numb triv) s a b
  rw [← th, eA, eB] at e
  rw [e]
  split_ifs with h0 h1 h1 h2 h2 h3
  · obtain ⟨A, rfl, h | h⟩ := (axS_iff hT a).1 h1
    · exact ⟨A, .log h, rfl⟩
    · exact ⟨A, .mem h, rfl⟩
  · exact dflt
  · obtain ⟨C, D, rfl, h3, h4⟩ := inv_or h2
    rw [numb_or, P2_node] at h2 ⊢
    rw [← numb_or, ← numb_imp] at h2
    rw [numb_inj h2] at hA
    exact ⟨D, .mp hA hB, rfl⟩
  · exact dflt
  · obtain ⟨A, rfl⟩ := (is_code _ _).1 h3
    refine ⟨.imp (.all A) (A.at_ (.num b)), .ded (.mp (.mp (.log (.sch (.inst A _)))
      (.mem (Set.mem_insert _ _))) (.self _)), ?_⟩
    rw [ev_sbt, ← numb_all, ← numb_imp]
  · exact dflt
  · exact dflt

lemma th_complete {A : Fm Empty 0} (h : Hil {B | T B} A) : ∃ p, (th t).ev ![p] = numb A := by
  have ax : ∀ A : Fm Empty 0, Lg A ∨ T A → ∃ p, (th t).ev ![p] = numb A := by
    intro A h
    refine ⟨node 0 (numb A) 0, ?_⟩
    rw [th, ev_thS, ite_eq_left rfl, ite_eq_left ((axS_iff hT _).2 ⟨A, rfl, h⟩)]
  induction h with
  | log h => exact ax _ (.inl h)
  | mem h => exact ax _ (.inr h)
  | @mp A B _ _ i1 i2 =>
    obtain ⟨p, hp⟩ := i1; obtain ⟨q, hq⟩ := i2
    refine ⟨node 1 p q, ?_⟩
    rw [th] at hp hq ⊢
    rw [ev_thS, hp, hq, ite_eq_right (by decide), ite_eq_left rfl, numb_imp, P2_im, ite_eq_left rfl]
end standard

/-! ### Step 2: the first two conditions, with free variables -/

variable (I) in
/-- `Pr(u)`: there is `p` with `th(p) = u`. -/
def Pr (t : Sym 1) (u : I.M) : Prop := ∃ p, I.fn (th t) ![p] = u

lemma Pr.mp {t : Sym 1} {u v : I.M} (h : Pr I t (imI I u v)) (h' : Pr I t u) : Pr I t v := by
  obtain ⟨p, hp⟩ := h; obtain ⟨q, hq⟩ := h'
  exact ⟨_, th1 _ _ hp hq⟩

lemma num_ev1 (f : Sym 1) (p : ℕ) : I.fn f ![I.num p] = I.num (f.ev ![p]) := by
  rw [← fn_num]; congr 1; funext i; fin_cases i; rfl

/-- A provable sentence is provable in the sense of the model. -/
lemma Pr.intro {T : Fm Empty 0 → Prop} {t : Sym 1} (hT : Theory T t) {A : Fm Empty 0}
    (h : Hil {B | T B} A) : Pr I t (I.num (numb A)) := by
  obtain ⟨p, hp⟩ := th_complete hT h
  exact ⟨I.num p, by rw [num_ev1, hp]⟩

lemma num_imp (A B : Fm Empty n) :
    I.num (numb (.imp A B)) = imI I (I.num (numb A)) (I.num (numb B)) := by
  rw [imI, num_neg, ← num_node]; rfl

end Arche.Lessons.TypesAndTruth.Proofs
