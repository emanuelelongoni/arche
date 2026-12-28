import Arche.Lessons.Astra.FldFormulas1.Continue

/-! Building genuine lists of steps from expressions, retaining earlier results. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Expressions
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared

open Polynomial

variable {b : Prop} {D U : Set ℂ} {f g h : Fn}

structure Prefix (b : Prop) (D : Set ℂ) where
  N : ℕ
  s : Steps
  u : ℕ → Fn
  form : Formula N D s u
  perm : ∀ j < N, b → (s j).basic

def Ext (P Q : Prefix b D) : Prop :=
  P.N ≤ Q.N ∧ ∀ j < P.N, Q.u j = P.u j

lemma Ext.trans {P Q R : Prefix b D} (h : Ext P Q) (k : Ext Q R) : Ext P R :=
  ⟨le_trans h.1 k.1, fun j hj => (k.2 j (hj.trans_le h.1)).trans (h.2 j hj)⟩

lemma push (P : Prefix b D) (d : Step P.N) (perm : b → d.basic)
    (df : DifferentiableOn ℂ f D) (hf : ∀ z ∈ D, d.Holds P.u f z) :
    ∃ Q, Ext P Q ∧ Q.N = P.N+1 ∧ Q.u P.N = f := by
  let s := Function.update P.s P.N d
  let u := Function.update P.u P.N f
  have old (j : ℕ) (hj : j < P.N) : u j = P.u j := Function.update_of_ne hj.ne _ _
  have ok : Formula (P.N+1) D s u := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [old i hi, show s i = P.s i from Function.update_of_ne hi.ne _ _]
      exact ⟨(P.form i hi).1, fun z hz => (Continue.same_step _
        (fun j hj => old j (hj.trans hi))).mpr ((P.form i hi).2 z hz)⟩
    · simp only [s, u, Function.update_self]
      exact ⟨df, fun z hz => (Continue.same_step d old).mpr (hf z hz)⟩
  have allowed : ∀ j < P.N+1, b → (s j).basic := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [show s j = P.s j from Function.update_of_ne hj.ne _ _]
      exact P.perm j hj
    · simpa only [s, Function.update_self] using perm
  exact ⟨⟨P.N+1, s, u, ok, allowed⟩, ⟨Nat.le_succ _, old⟩, rfl, Function.update_self ..⟩

/-- Extensibility over any prefix avoids capture of indices when two formulas
are put one after the other. The last index records the result. -/
structure Build (b : Prop) (D : Set ℂ) (f : Fn) : Prop where
  hol : DifferentiableOn ℂ f D
  append : ∀ {U : Set ℂ}, U ⊆ D → ∀ P : Prefix b U, ∃ Q, Ext P Q ∧
    ∃ i : Fin Q.N, Q.N = i.val+1 ∧ Q.u i = f

lemma Build.mono (hf : Build b D f) (sub : U ⊆ D) : Build b U f :=
  ⟨hf.hol.mono sub, fun h => hf.append (h.trans sub)⟩

lemma Build.output (hf : Build b D f) : Output b D f := by
  let P : Prefix b D := ⟨0, fun _ => .direct .param, fun _ => id,
    fun _ hi => False.elim (Nat.not_lt_zero _ hi), fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  obtain ⟨Q, _, i, e, hi⟩ := hf.append Subset.rfl P
  exact ⟨i.val, Q.s, Q.u, e ▸ Q.form, e ▸ Q.perm, hi⟩

lemma done {P Q : Prefix b D} (e : Q.N = P.N+1) (h : Q.u P.N = f) :
    ∃ i : Fin Q.N, Q.N = i.val+1 ∧ Q.u i = f :=
  ⟨⟨P.N, by omega⟩, e, h⟩

lemma const (b : Prop) (D : Set ℂ) (a : ℂ) : Build b D (fun _ => a) := by
  refine ⟨differentiableOn_const _, fun {U} _ P => ?_⟩
  obtain ⟨Q, h, e, k⟩ := push (f := fun _ => a) P (.direct (.const a)) (fun _ => trivial)
    (differentiableOn_const _) (fun _ _ => ⟨one_ne_zero, rfl⟩)
  exact ⟨Q, h, done e k⟩

lemma param (b : Prop) (D : Set ℂ) : Build b D id := by
  refine ⟨differentiableOn_id, fun {U} _ P => ?_⟩
  obtain ⟨Q, h, e, k⟩ := push (f := id) P (.direct .param) (fun _ => trivial)
    differentiableOn_id (fun _ _ => ⟨one_ne_zero, rfl⟩)
  exact ⟨Q, h, done e k⟩

lemma unary (hf : Build b D f) (dg : DifferentiableOn ℂ g D)
    (op : ∀ {n}, Fin n → Step n) (ok : ∀ {n} (i : Fin n), b → (op i).basic)
    (v : ∀ {n} (i : Fin n) (u : ℕ → Fn), u i = f → ∀ z ∈ D, (op i).Holds u g z) :
    Build b D g := by
  refine ⟨dg, fun {U} sub P => ?_⟩
  obtain ⟨Q, pq, i, _, e⟩ := hf.append sub P
  obtain ⟨R, qr, l, k⟩ := push Q (op i) (ok i) (dg.mono sub) (fun z hz => v i Q.u e z (sub hz))
  exact ⟨R, pq.trans qr, done l k⟩

lemma binary (hf : Build b D f) (hg : Build b D g) (dh : DifferentiableOn ℂ h D)
    (op : ∀ {n}, Fin n → Fin n → Direct n)
    (ok : ∀ {n} (i j : Fin n), b → (Step.direct (op i j)).basic)
    (v : ∀ {n} (i j : Fin n) (u : ℕ → Fn), u i = f → u j = g →
      ∀ z ∈ D, (Step.direct (op i j)).Holds u h z) : Build b D h := by
  refine ⟨dh, fun {U} sub P => ?_⟩
  obtain ⟨Q, pq, i, _, e⟩ := hf.append sub P
  obtain ⟨R, qr, j, _, l⟩ := hg.append sub Q
  let a := i.castLE qr.1
  have x : R.u a = f := (qr.2 i i.isLt).trans e
  obtain ⟨S, rs, y, z⟩ := push R (.direct (op a j)) (ok a j) (dh.mono sub)
    (fun z hz => v a j R.u x l z (sub hz))
  exact ⟨S, (pq.trans qr).trans rs, done y z⟩

lemma Build.add (hf : Build b D f) (hg : Build b D g) : Build b D (f + g) :=
  binary hf hg (hf.hol.add hg.hol) Direct.add (fun _ _ _ => trivial)
    (fun _ _ _ x y _ _ => ⟨one_ne_zero, by rw [Direct.value, x, y]⟩)

lemma Build.sub (hf : Build b D f) (hg : Build b D g) : Build b D (f - g) :=
  binary hf hg (hf.hol.sub hg.hol) Direct.sub (fun _ _ _ => trivial)
    (fun _ _ _ x y _ _ => ⟨one_ne_zero, by rw [Direct.value, x, y]⟩)

lemma Build.mul (hf : Build b D f) (hg : Build b D g) : Build b D (f * g) :=
  binary hf hg (hf.hol.mul hg.hol) Direct.mul (fun _ _ _ => trivial)
    (fun _ _ _ x y _ _ => ⟨one_ne_zero, by rw [Direct.value, x, y]⟩)

lemma Build.div (hf : Build b D f) (hg : Build b D g) (nz : ∀ z ∈ D, g z ≠ 0) :
    Build b D (f / g) :=
  binary hf hg (hf.hol.div hg.hol nz) Direct.div (fun _ _ _ => trivial)
    (fun _ _ _ x y z hz => ⟨by rw [Direct.den, y]; exact nz z hz, by rw [Direct.value, x, y]⟩)

lemma Build.root (hf : Build b D f) (dg : DifferentiableOn ℂ g D) (m : ℕ) (hm : 0 < m)
    (e : ∀ z ∈ D, (g z)^m = f z) : Build b D g :=
  unary hf dg (.pick (.root m hm) ·) (fun _ _ => trivial)
    (fun _ _ x z hz => by rw [Step.Holds, x]; exact e z hz)

lemma Build.congr (hf : Build b D f) (e : EqOn g f D) : Build b D g :=
  hf.root (hf.hol.congr e) 1 one_pos (fun z hz => by rw [pow_one]; exact e hz)

lemma Build.log (hf : Build False D f) (dg : DifferentiableOn ℂ g D)
    (e : ∀ z ∈ D, Complex.exp (g z) = f z) : Build False D g :=
  unary hf dg (.pick .log ·) (fun _ h => h.elim)
    (fun _ _ x z hz => by rw [Step.Holds, x]; exact e z hz)

lemma Build.entire (hf : Build False D f) {φ : Fn} (d : Differentiable ℂ φ) :
    Build False D (φ ∘ f) :=
  unary hf (d.comp_differentiableOn hf.hol) (fun i => .direct (.entire φ d i))
    (fun _ h => h.elim) (fun _ _ x _ _ => ⟨one_ne_zero, by rw [Direct.value, x]⟩)

lemma Build.pow (hf : Build b D f) (n : ℕ) : Build b D (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact const b D 1
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma poly (b : Prop) (D : Set ℂ) (q : ℂ[X]) : Build b D q.eval := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr fun z _ => eval_add
  | monomial n a =>
    exact ((const b D a).mul ((param b D).pow n)).congr fun z _ => by
      simp only [eval_monomial, Pi.mul_apply, Pi.pow_apply, id_eq]

end Arche.Lessons.Astra.FldFormulas1.Expressions
