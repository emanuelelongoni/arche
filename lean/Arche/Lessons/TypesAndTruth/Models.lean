import Arche.Lessons.TypesAndTruth.Provability

/-!
# Calculations in an arbitrary model of `PA`

By completeness an equation can be proved in `PA` if it holds in all models. This file proves by
induction inside a model the few facts on `+`, on subtraction and on pairs that are needed for the
numbers of formulas and of proofs, and shows that a recursion over binary trees, where the value
at `⟨x,y⟩` depends on the values at `x` and `y`, has a symbol whose recursion equation holds in
all models.
-/

namespace Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.Undecidable.Ackermann (loop)

/-- A model of `PA`. -/
structure Mod extends Interp where
  pa : ∀ B, IsAxiom B → toInterp.Holds B

variable (I : Mod)

lemma Mod.ax {n : ℕ} {B : Fm Empty n} (h : Ax n B) (e : Fin n → I.M) : I.Sat (I.env e) B :=
  (I.holds_close n B).1 (I.pa _ ⟨n, B, h, rfl⟩) e

namespace Mod

def z : I.M := I.fn .zero Fin.elim0
def S (a : I.M) : I.M := I.fn .succ ![a]

variable {I}

@[simp] lemma fn_zero (v) : I.fn .zero v = I.z := by
  rw [z]; congr 1; funext i; exact i.elim0
lemma S_ne (a : I.M) : I.S a ≠ I.z := by
  have := I.ax .succ_ne ![a]
  simp only [Interp.Sat, Tm.succ, Tm.zero, Interp.tm, x_, Interp.env] at this
  convert this using 2
  · rw [S]; congr 1; funext i; fin_cases i; rfl
  · rw [fn_zero]
lemma S_inj {a b : I.M} (h : I.S a = I.S b) : a = b := by
  have := I.ax .succ_inj ![a, b]
  simp only [Interp.sat_imp, Interp.Sat, Tm.succ, Interp.tm, x_, Interp.env] at this
  refine this ?_
  convert h using 1
  · rw [S]; congr 1; funext i; fin_cases i; rfl
  · rw [S]; congr 1; funext i; fin_cases i; rfl
@[simp] lemma S_inj' {a b : I.M} : I.S a = I.S b ↔ a = b := ⟨S_inj, fun h => h ▸ rfl⟩
@[simp] lemma fn_proj {k} (i : Fin k) (v : Fin k → I.M) : I.fn (.proj i) v = v i :=
  I.ax (.proj i) v
@[simp] lemma fn_comp {k r} (f : Sym r) (u : Fin r → Sym k) (v : Fin k → I.M) :
    I.fn (.comp f u) v = I.fn f fun j => I.fn (u j) v := I.ax (.comp f u) v
lemma fn_prec0 {k} (g : Sym k) (h : Sym (k + 2)) (v : Fin k → I.M) :
    I.fn (.prec g h) (Fin.cons I.z v) = I.fn g v := by
  have := I.ax (.prec_zero g h) v
  simp only [Interp.Sat, Interp.tm] at this
  refine Eq.trans ?_ this
  congr 1; funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Tm.zero, Interp.tm, x_, Interp.env]
lemma fn_precS {k} (g : Sym k) (h : Sym (k + 2)) (a : I.M) (v : Fin k → I.M) :
    I.fn (.prec g h) (Fin.cons (I.S a) v) =
      I.fn h (Fin.cons (I.fn (.prec g h) (Fin.cons a v)) (Fin.cons a v)) := by
  have := I.ax (.prec_succ g h) (Fin.snoc v a)
  simp only [Interp.Sat, Interp.tm] at this
  have e : ∀ t : Tm (Empty ⊕ Fin (k + 1)),
      (fun i => I.tm (I.env (Fin.snoc v a)) ((Fin.cons t fun j => x_ j.castSucc :
        Fin (k + 1) → Tm (Empty ⊕ Fin (k + 1))) i)) =
      Fin.cons (I.tm (I.env (Fin.snoc v a)) t) v := by
    intro t; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Interp.tm, x_, Interp.env]
  convert this using 2
  · rw [e]; simp only [Tm.succ, Interp.tm, x_, Interp.env, Sum.elim_inr, Fin.snoc_last, S]
    congr 2; funext i; fin_cases i; rfl
  · funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) i
    · simp only [Fin.cons_zero, Interp.tm]
      rw [e]; simp [Interp.tm, x_, Interp.env]
    · simp [Interp.tm, x_, Interp.env]
    · simp [Interp.tm, x_, Interp.env]

/-! ### Induction -/

/-- Terms with elements of the model as constants. -/
def cenv {n : ℕ} (v : Fin n → I.M) : I.M ⊕ Fin n → I.M := Sum.elim id v

/-- Induction for a formula that may contain elements of the model. -/
lemma ind (A : Fm I.M 1) (h0 : I.Sat (cenv ![I.z]) A)
    (hS : ∀ x, I.Sat (cenv ![x]) A → I.Sat (cenv ![I.S x]) A) (x : I.M) :
    I.Sat (cenv ![x]) A := by
  classical
  -- the finitely many constants of `A` become free variables
  have fin : ∀ {n} (A : Fm I.M n), ∃ s : Finset I.M, ∀ p, A.has p → p ∈ s := by
    have T : ∀ {n} (t : Tm (I.M ⊕ Fin n)), ∃ s : Finset I.M, ∀ p, t.has (.inl p) → p ∈ s := by
      intro n t
      induction t with
      | var x =>
        rcases x with p | i
        · exact ⟨{p}, fun q h => by simpa using (Sum.inl.inj h).symm⟩
        · exact ⟨∅, fun q h => by cases h⟩
      | app f a ih =>
        choose s hs using ih
        exact ⟨Finset.univ.biUnion s, fun p ⟨i, h⟩ => by simpa using ⟨i, hs i p h⟩⟩
    have J : ∀ {p q : I.M → Prop}, (∃ s : Finset I.M, ∀ x, p x → x ∈ s) →
        (∃ s : Finset I.M, ∀ x, q x → x ∈ s) → ∃ s : Finset I.M, ∀ x, p x ∨ q x → x ∈ s := by
      rintro p q ⟨s, h⟩ ⟨t, k⟩
      exact ⟨s ∪ t, fun x hx => by simpa using hx.imp (h x) (k x)⟩
    intro n A
    induction A with
    | eq s t => exact J (T s) (T t)
    | ne s t => exact J (T s) (T t)
    | and A B ia ib => exact J ia ib
    | or A B ia ib => exact J ia ib
    | all A ih => exact ih
    | ex A ih => exact ih
  obtain ⟨s, hs⟩ := fin A
  let w : Fin s.card → I.M := fun i => (s.equivFin.symm i).1
  let σ : I.M ⊕ Fin 1 → Tm (Empty ⊕ Fin (s.card + 1)) := Sum.elim
    (fun p => if h : p ∈ s then x_ (s.equivFin ⟨p, h⟩).castSucc else .zero)
    fun _ => x_ (Fin.last _)
  have key : ∀ y, I.Sat (I.env (Fin.snoc w y)) (A.sub σ) ↔ I.Sat (cenv ![y]) A := by
    intro y
    rw [I.sat_sub]
    refine I.sat_congr A (fun p hp => ?_) fun i => ?_
    · simp [σ, hs p hp, Interp.tm, x_, Interp.env, w, cenv]
    · fin_cases i; simp [σ, Interp.tm, x_, Interp.env, cenv]
  have := I.ax (.ind (A.sub σ)) w
  rw [I.sat_imp] at this
  simp only [Interp.Sat, I.sat_imp, I.sat_sub _ (plug _ _), I.snoc_env] at this
  have p0 : (fun x => I.tm (I.env w) (plug id .zero x)) = I.env (Fin.snoc w I.z) := by
    funext x; rcases x with x | x
    · exact x.elim
    · refine Fin.lastCases ?_ (fun j => ?_) x <;>
        simp [plug, Tm.zero, Interp.tm, x_, Interp.env]
  have pS : ∀ a, (fun x => I.tm (I.env (Fin.snoc w a))
      (plug Fin.castSucc (x_ (Fin.last s.card)).succ x)) = I.env (Fin.snoc w (I.S a)) := by
    intro a
    funext x; rcases x with x | x
    · exact x.elim
    · refine Fin.lastCases ?_ (fun j => ?_) x
      · simp only [plug, Fin.lastCases_last, Tm.succ, Interp.tm, x_, Interp.env, Sum.elim_inr,
          Fin.snoc_last, S]
        congr 1; funext i; fin_cases i; rfl
      · simp [plug, Interp.tm, x_, Interp.env]
  simp only [p0, pS, key] at this
  exact this ⟨h0, hS⟩ x

/-- Functions given by terms with constants. -/
def T (f : I.M → I.M) : Prop := ∃ t : Tm (I.M ⊕ Fin 1), ∀ x, I.tm (cenv ![x]) t = f x

lemma T.const (c : I.M) : T fun _ => c := ⟨.var (.inl c), fun _ => rfl⟩
lemma T.id : T (I := I) fun x => x := ⟨x_ 0, fun _ => rfl⟩
lemma T.fn {k} (s : Sym k) {f : Fin k → I.M → I.M} (h : ∀ i, T (f i)) :
    T fun x => I.fn s fun i => f i x := by
  choose t ht using h
  exact ⟨.app s t, fun x => by simp only [Interp.tm, ht]⟩
lemma T.f1 (s : Sym 1) {f : I.M → I.M} (h : T f) : T fun x => I.fn s ![f x] := by
  convert T.fn s (f := ![f]) (by simp [h]) using 3; funext i; fin_cases i; rfl
lemma T.f2 (s : Sym 2) {f g : I.M → I.M} (h : T f) (h' : T g) :
    T fun x => I.fn s ![f x, g x] := by
  convert T.fn s (f := ![f, g]) (by simp [Fin.forall_fin_two, h, h']) using 3
  funext i; fin_cases i <;> rfl
lemma T.f3 (s : Sym 3) {f g u : I.M → I.M} (h : T f) (h' : T g) (h'' : T u) :
    T fun x => I.fn s ![f x, g x, u x] := by
  convert T.fn s (f := ![f, g, u]) (by simp [Fin.forall_fin_succ, h, h', h'']) using 3
  funext i; fin_cases i <;> rfl
lemma T.S {f : I.M → I.M} (h : T f) : T fun x => I.S (f x) := T.f1 .succ h

/-- Show that a function is given by a term. -/
macro "tm" : tactic => `(tactic| (repeat first
  | exact T.const _ | exact T.id | with_reducible apply T.S | with_reducible apply T.f1
  | with_reducible apply T.f2 | with_reducible apply T.f3))

lemma ind_eq {f g : I.M → I.M} (hf : T f) (hg : T g) (h0 : f I.z = g I.z)
    (hS : ∀ x, f x = g x → f (I.S x) = g (I.S x)) (x : I.M) : f x = g x := by
  obtain ⟨s, hs⟩ := hf; obtain ⟨t, ht⟩ := hg
  have := ind (.eq s t) (by simpa [Interp.Sat, hs, ht]) (by simpa [Interp.Sat, hs, ht]) x
  simpa [Interp.Sat, hs, ht] using this

/-- Induction for `f x = c → g x = h x`. -/
lemma ind_imp {f g h : I.M → I.M} {c : I.M} (hf : T f) (hg : T g) (hh : T h)
    (h0 : f I.z = c → g I.z = h I.z)
    (hS : ∀ x, (f x = c → g x = h x) → f (I.S x) = c → g (I.S x) = h (I.S x)) (x : I.M) :
    f x = c → g x = h x := by
  obtain ⟨r, hr⟩ := hf; obtain ⟨s, hs⟩ := hg; obtain ⟨t, ht⟩ := hh
  have key : ∀ y : I.M, I.Sat (cenv ![y]) (.imp (.eq r (.var (.inl c))) (.eq s t)) ↔
      (f y = c → g y = h y) := by
    intro y; rw [I.sat_imp, Interp.Sat, Interp.Sat, hr, hs, ht]; rfl
  exact (key x).1 (ind _ ((key _).2 h0) (fun x hx => (key _).2 (hS x ((key _).1 hx))) x)

/-- Induction for `∃ p, s(p) = f x`. -/
lemma ind_ex {s : Sym 1} {f : I.M → I.M} (hf : T f) (h0 : ∃ p, I.fn s ![p] = f I.z)
    (hS : ∀ x, (∃ p, I.fn s ![p] = f x) → ∃ p, I.fn s ![p] = f (I.S x)) (x : I.M) :
    ∃ p, I.fn s ![p] = f x := by
  obtain ⟨t, ht⟩ := hf
  have key : ∀ y, I.Sat (cenv ![y]) (.ex (.eq (.app s fun _ => x_ 1) (t.bind wk))) ↔
      ∃ p, I.fn s ![p] = f y := by
    intro y
    simp only [Interp.Sat]
    refine exists_congr fun p => ?_
    have a : (fun _ : Fin 1 => I.tm (snoc (cenv ![y]) p) (x_ 1)) = ![p] := by
      funext i; fin_cases i
      exact snoc_last (n := 1) (cenv ![y]) p
    have b : (fun x => I.tm (snoc (cenv ![y]) p) (wk x)) = cenv ![y] := by
      funext x; rcases x with x | x <;> simp [wk, Interp.tm]
    rw [Interp.tm, a, I.tm_bind, b, ht]
  exact (key x).1 (ind _ ((key _).2 h0) (fun x hx => (key _).2 (hS x ((key _).1 hx))) x)

lemma cases (x : I.M) : x = I.z ∨ ∃ y, x = I.S y := by
  have e : ∀ u y : I.M, (fun _ : Fin 1 => I.tm (snoc (cenv ![u]) y) (x_ 1)) = ![y] := by
    intro u y; funext i
    have : i = 0 := Subsingleton.elim _ _
    rw [this]; exact snoc_last (n := 1) (cenv ![u]) y
  have key : ∀ u : I.M, I.Sat (cenv ![u]) (.or (.eq (x_ 0) (.var (.inl I.z)))
      (.ex (.eq (x_ 0) (.app .succ fun _ => x_ 1)))) ↔ u = I.z ∨ ∃ y, u = I.S y := by
    intro u
    simp only [Interp.Sat]
    refine or_congr Iff.rfl (exists_congr fun y => ?_)
    rw [Interp.tm, e]; rfl
  exact (key x).1 (ind _ ((key _).2 (.inl rfl)) (fun x _ => (key _).2 (.inr ⟨x, rfl⟩)) x)

/-! ### Terms as symbols -/

end Mod

/-- The symbol of a term. -/
def lam {k : ℕ} : Tm (Empty ⊕ Fin k) → Sym k
  | .var (.inr i) => .proj i
  | .app f a => .comp f fun i => lam (a i)

lemma fn_lam {k : ℕ} (t : Tm (Empty ⊕ Fin k)) (v : Fin k → I.M) :
    I.fn (lam t) v = I.tm (I.env v) t := by
  induction t with
  | var x =>
    rcases x with x | i
    · exact x.elim
    · simp [lam, Interp.tm, Interp.env]
  | app f a ih => simp only [lam, Mod.fn_comp, Interp.tm, ih]

section terms
variable {X : Type}
def a1 (f : Sym 1) (s : Tm X) : Tm X := .app f ![s]
def a2 (f : Sym 2) (s t : Tm X) : Tm X := .app f ![s, t]
def a3 (f : Sym 3) (s t u : Tm X) : Tm X := .app f ![s, t, u]
variable (J : Interp) (e : X → J.M)
@[simp] lemma tm_a1 (f) (s : Tm X) : J.tm e (a1 f s) = J.fn f ![J.tm e s] := by
  simp only [a1, Interp.tm]; congr 1; funext i; fin_cases i; rfl
@[simp] lemma tm_a2 (f) (s t : Tm X) : J.tm e (a2 f s t) = J.fn f ![J.tm e s, J.tm e t] := by
  simp only [a2, Interp.tm]; congr 1; funext i; fin_cases i <;> rfl
@[simp] lemma tm_a3 (f) (s t u : Tm X) :
    J.tm e (a3 f s t u) = J.fn f ![J.tm e s, J.tm e t, J.tm e u] := by
  simp only [a3, Interp.tm]; congr 1; funext i; fin_cases i <;> rfl
end terms

@[simp] lemma tm_x {k : ℕ} (J : Interp) (v : Fin k → J.M) (i : Fin k) :
    J.tm (J.env v) (x_ i) = v i := rfl
@[simp] lemma tm_z {X : Type} (e : X → I.M) : I.tm e .zero = I.z := by simp [Tm.zero, Interp.tm]
@[simp] lemma tm_S {X : Type} (e : X → I.M) (t : Tm X) : I.tm e t.succ = I.S (I.tm e t) := by
  simp only [Tm.succ, Interp.tm, Mod.S]; congr 1; funext i; fin_cases i; rfl

/-- The numeral in the model. -/
def Mod.num (I : Mod) : ℕ → I.M
  | 0 => I.z
  | n + 1 => I.S (Mod.num I n)

@[simp] lemma tm_num {X : Type} (e : X → I.M) : ∀ n, I.tm e (.num n) = I.num n
  | 0 => by simp [Tm.num, Mod.num]
  | n + 1 => by simp [Tm.num, Mod.num, tm_num e n]

/-- Step 1 of `logic.diagonal.fixed-point.proof` in a model: a function symbol, applied to
numerals, gives the numeral of the value. Induction on the way in which the symbol is built. -/
lemma fn_num {k : ℕ} (f : Sym k) : ∀ v : Fin k → ℕ,
    I.fn f (fun i => I.num (v i)) = I.num (f.ev v) := by
  induction f with
  | zero => intro v; simp [Sym.ev, Mod.num]
  | succ =>
    intro v
    simp only [Sym.ev, Mod.num, Mod.S]; congr 1; funext i; fin_cases i; rfl
  | proj i => intro v; simp [Sym.ev]
  | comp f u hf hu => intro v; simp only [Mod.fn_comp, hu, hf, Sym.ev]
  | @prec k g h hg hh =>
    intro v
    have c : ∀ (n : ℕ) (w : Fin k → ℕ), (Fin.cons (I.num n) fun i => I.num (w i)) =
        fun i => I.num ((Fin.cons n w : Fin (k + 1) → ℕ) i) := by
      intro n w; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have key : ∀ (w : Fin k → ℕ) (j : ℕ), I.fn (.prec g h) (Fin.cons (I.num j) fun i => I.num (w i)) =
        I.num (loop g.ev h.ev w j) := by
      intro w j
      induction j with
      | zero => rw [Mod.num, Mod.fn_prec0, hg, loop]
      | succ j ih =>
        rw [Mod.num, Mod.fn_precS, ih, loop, ← hh]
        congr 1; funext i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp
    have := key (Fin.tail v) (v 0)
    rw [c, Fin.cons_self_tail] at this
    exact this

/-- An interpretation in which the usual axioms of Peano hold, with induction for all sets, is a
model of `PA`. -/
lemma holds_axioms (J : Interp) (h1 : ∀ a, J.fn .succ ![a] ≠ J.fn .zero ![])
    (h2 : ∀ a b, J.fn .succ ![a] = J.fn .succ ![b] → a = b)
    (h3 : ∀ {k} (i : Fin k) v, J.fn (.proj i) v = v i)
    (h4 : ∀ {k r} (f : Sym r) (u : Fin r → Sym k) v,
      J.fn (.comp f u) v = J.fn f fun j => J.fn (u j) v)
    (h5 : ∀ {k} (g : Sym k) h v, J.fn (.prec g h) (Fin.cons (J.fn .zero ![]) v) = J.fn g v)
    (h6 : ∀ {k} (g : Sym k) h a v, J.fn (.prec g h) (Fin.cons (J.fn .succ ![a]) v) =
      J.fn h (Fin.cons (J.fn (.prec g h) (Fin.cons a v)) (Fin.cons a v)))
    (h7 : ∀ P : J.M → Prop, P (J.fn .zero ![]) → (∀ x, P x → P (J.fn .succ ![x])) → ∀ x, P x)
    (B : Fm Empty 0) (hB : IsAxiom B) : J.Holds B := by
  obtain ⟨n, B, h, rfl⟩ := hB
  rw [Interp.holds_close]
  intro e
  have tz : ∀ {X : Type} (e : X → J.M), J.tm e .zero = J.fn .zero ![] := fun e => by
    simp only [Tm.zero, Interp.tm]; congr 1; funext i; exact i.elim0
  have tS : ∀ {X : Type} (e : X → J.M) t, J.tm e (.succ t) = J.fn .succ ![J.tm e t] := fun e t => by
    simp only [Tm.succ, Interp.tm]; congr 1; funext i; fin_cases i; rfl
  have tc : ∀ {k l} (e : Fin l → J.M) (t : Tm (Empty ⊕ Fin l)) (u : Fin k → Fin l),
      (fun i => J.tm (J.env e) ((Fin.cons t fun j => x_ (u j) : Fin (k + 1) → _) i)) =
        Fin.cons (J.tm (J.env e) t) fun j => e (u j) := fun e t u => by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Interp.tm, x_, Interp.env]
  cases h with
  | refl => rfl
  | @subst j A _ =>
    rw [Interp.sat_imp]
    rintro ⟨h, h'⟩
    rw [Interp.sat_sub] at h' ⊢
    convert h' using 1
    funext x; rcases x with x | x
    · exact x.elim
    · refine Fin.lastCases ?_ (fun j => ?_) x
      · simp only [plug, Fin.lastCases_last]; exact h.symm
      · simp [plug]
  | succ_ne => simp only [Interp.Sat, tz, tS]; exact h1 _
  | succ_inj => rw [Interp.sat_imp]; simp only [Interp.Sat, tS]; exact h2 _ _
  | proj i => simp only [Interp.Sat, Interp.tm, h3]
  | comp f u => simp only [Interp.Sat, Interp.tm, h4]
  | prec_zero g h =>
    simp only [Interp.Sat, Interp.tm]
    exact (congrArg _ ((tc e .zero id).trans (by rw [tz]; rfl))).trans (h5 g h e)
  | prec_succ g h =>
    simp only [Interp.Sat, Interp.tm]
    refine (congrArg _ ((tc e _ Fin.castSucc).trans (by rw [tS]))).trans ((h6 g h _ _).trans ?_)
    congr 1; funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero, Interp.tm]; rw [tc e _ Fin.castSucc]
    · simp only [Fin.cons_succ]; exact (congrFun (tc e _ Fin.castSucc) i).symm
  | @ind n A =>
    rw [Interp.sat_imp]
    rintro ⟨h0, hS⟩
    rw [Interp.sat_sub] at h0
    simp only [Interp.Sat, Interp.sat_imp, Interp.sat_sub _ _ (plug _ _)] at hS
    have e0 : (fun x => J.tm (J.env e) (plug id .zero x)) =
        snoc (J.env e) (J.fn .zero ![]) := by
      funext x; rcases x with x | x
      · exact x.elim
      · refine Fin.lastCases ?_ (fun j => ?_) x <;> simp [plug, tz, Interp.env, x_, Interp.tm]
    have eS : ∀ a, (fun x => J.tm (snoc (J.env e) a)
        (plug Fin.castSucc (x_ (Fin.last _)).succ x)) =
        snoc (J.env e) (J.fn .succ ![a]) := by
      intro a; funext x; rcases x with x | x
      · exact x.elim
      · refine Fin.lastCases ?_ (fun j => ?_) x <;> simp [plug, tS, Interp.env, x_, Interp.tm]
    rw [e0] at h0
    exact h7 _ h0 fun x hx => by have := hS x hx; rwa [eS] at this

/-- `ℕ` is a model of `PA`. -/
def N : Mod where
  M := ℕ
  fn f v := f.ev v
  pa := holds_axioms _ (fun _ => Nat.succ_ne_zero _) (fun _ _ h => Nat.succ.inj h)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    fun _ h0 hS x => Nat.rec h0 hS x

lemma N_fn {k : ℕ} (f : Sym k) (v : Fin k → ℕ) : N.fn f v = f.ev v := rfl
lemma N_num : ∀ n, N.num n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (N_num n)

end Arche.Lessons.TypesAndTruth.Models
