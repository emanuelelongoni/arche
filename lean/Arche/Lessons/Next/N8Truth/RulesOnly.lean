import Arche.Lessons.Next.N8Truth.Renaming
import Mathlib.Tactic

/-!
# The structure of names, and rules without "or" and "there is"

Certificate for `x.logic.truth.rules-only.solution`. The structure of names of a set `T` of sentences is
defined for every `T`; it is used again for `logic.truth.false-names-suffice.witness`. The language of
groups with constants for generators is used again for `logic.truth.false-finite-truth.witness`.
-/

namespace Arche.Lessons.Next.N8Truth.RulesOnly

open Arche.Lessons.First.W1Sentences Syntax Semantics Rules Lists Function Renaming
open scoped Classical

universe u v w

variable {L : Language.{u, v}} {T : Set (Formula L)}

/-! ### Derivations from a set of sentences -/

/-- Two derivations from `T` can use the same finite part of `T`. -/
theorem derives_two (hT : Sentences T) {φ ψ χ : Formula L} (h : Derives T φ) (k : Derives T ψ)
    (H : ∀ Γ : Finset (Formula L), Derivable Γ φ → Derivable Γ ψ → Derivable Γ χ) :
    Derives T χ :=
  let ⟨Γ, h1, h2, h3⟩ := common hT h k
  ⟨Γ, h1, H Γ h2 h3⟩

/-- `logic.sentences.soundness` for sets of sentences. -/
theorem derives_sound {φ : Formula L} (h : Derives T φ) {M : Type w} [Nonempty M] {S : Str L M}
    (hS : IsModel S T) : True' S φ := by
  obtain ⟨Γ, hΓ, h⟩ := h
  exact fun a => (soundness.{u, v, w} L).1 Γ φ h M S a fun γ hγ => hS γ (hΓ hγ) a

/-! ### Closed terms -/

theorem subst_closed {s : Term L} (hs : s.vars = ∅) (x : ℕ) (t : Term L) : Term.subst x t s = s :=
  term_subst_of_not_mem (by simp [hs])

theorem closed_arg {k : ℕ} {f : L.Fn k} {t : Fin k → Term L} (h : (Term.app f t).vars = ∅) (i : Fin k) :
    (t i).vars = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx =>
    Set.eq_empty_iff_forall_notMem.1 h x ⟨i, hx⟩

theorem closed_app {k : ℕ} (f : L.Fn k) {t : Fin k → Term L} (h : ∀ i, (t i).vars = ∅) :
    (Term.app f t).vars = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨i, hi⟩ := hx
    simp [h i] at hi

/-- The terms without variables. -/
def Closed (L : Language.{u, v}) : Type u := {t : Term L // t.vars = ∅}

/-- A function symbol applied to closed terms. -/
def Closed.app {k : ℕ} (f : L.Fn k) (t : Fin k → Closed L) : Closed L :=
  ⟨.app f fun i => (t i).1, closed_app f fun i => (t i).2⟩

/-! ### Step 1: the structure of names -/

theorem eq_symm (hT : Sentences T) {s t : Term L} (hs : s.vars = ∅)
    (h : Derives T (.eq s t)) : Derives T (.eq t s) := by
  refine derives_two hT h h fun Γ h _ => ?_
  have k := Derivable.eq_elim (φ := .eq (.var 0) s) (x := 0) trivial trivial h
    (by simpa [Formula.subst, Term.subst, subst_closed hs] using Derivable.eq_refl)
  simpa [Formula.subst, Term.subst, subst_closed hs] using k

theorem eq_trans (hT : Sentences T) {r s t : Term L} (hr : r.vars = ∅)
    (h : Derives T (.eq r s)) (k : Derives T (.eq s t)) : Derives T (.eq r t) := by
  refine derives_two hT h k fun Γ h k => ?_
  have l := Derivable.eq_elim (φ := .eq r (.var 0)) (x := 0) trivial trivial k
    (by simpa [Formula.subst, Term.subst, subst_closed hr] using h)
  simpa [Formula.subst, Term.subst, subst_closed hr] using l

/-- `s` and `t` are the same name if `T ⊢ s = t`. This is an equivalence relation. -/
def same (hT : Sentences T) : Setoid (Closed L) where
  r s t := Derives T (.eq s.1 t.1)
  iseqv := ⟨fun _ => ⟨∅, by simp, .eq_refl⟩, fun {s t} h => eq_symm hT s.2 h,
    fun {r _ _} h k => eq_trans hT r.2 h k⟩

/-- Replacing one entry after another, in an atomic formula `F` with `k` entries. -/
theorem replace (hT : Sentences T) {k : ℕ} (F : (Fin k → Term L) → Formula L)
    (hF : ∀ (u : Fin k → Term L) (t : Term L), t.vars = ∅ →
      (F u).subst 0 t = F fun i => Term.subst 0 t (u i))
    {s t : Fin k → Closed L} (h : ∀ i, Derives T (.eq (s i).1 (t i).1))
    (hs : Derives T (F fun i => (s i).1)) : Derives T (F fun i => (t i).1) := by
  have key : ∀ A : Finset (Fin k), Derives T (F fun i => if i ∈ A then (t i).1 else (s i).1) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa using hs
    | insert j A hj ih =>
      refine derives_two hT (h j) ih fun Γ e d => ?_
      let u : Fin k → Term L := fun i =>
        if i = j then .var 0 else if i ∈ A then (t i).1 else (s i).1
      have hu : ∀ r : Term L, (fun i => Term.subst 0 r (u i)) = fun i =>
          if i = j then r else if i ∈ A then (t i).1 else (s i).1 := by
        intro r
        funext i
        by_cases e1 : i = j
        · simp [u, e1, Term.subst]
        · by_cases e2 : i ∈ A
          · simp [u, e1, e2, subst_closed (t i).2]
          · simp [u, e1, e2, subst_closed (s i).2]
      have d' : Derivable Γ ((F u).subst 0 (s j).1) := by
        rw [hF u _ (s j).2, hu]
        convert d using 2
        funext i
        by_cases e1 : i = j
        · subst e1; simp [hj]
        · simp [e1]
      have l := Derivable.eq_elim (freeFor_closed (s j).2 0 _) (freeFor_closed (t j).2 0 _) e d'
      rw [hF u _ (t j).2, hu] at l
      convert l using 2
      funext i
      by_cases e1 : i = j
      · subst e1; simp
      · simp [e1]
  simpa using key Finset.univ

theorem replace_fn (hT : Sentences T) {k : ℕ} (f : L.Fn k) {s t : Fin k → Closed L}
    (h : ∀ i, Derives T (.eq (s i).1 (t i).1)) :
    Derives T (.eq (Closed.app f s).1 (Closed.app f t).1) := by
  refine replace hT (fun u => .eq (Closed.app f s).1 (.app f u)) (fun u r _ => ?_) h
    ⟨∅, by simp, .eq_refl⟩
  simp only [Formula.subst, subst_closed (Closed.app f s).2]
  rfl

theorem replace_rel (hT : Sentences T) {k : ℕ} (R : L.Rel k) {s t : Fin k → Closed L}
    (h : ∀ i, Derives T (.eq (s i).1 (t i).1)) :
    Derives T (.rel R fun i => (s i).1) ↔ Derives T (.rel R fun i => (t i).1) :=
  ⟨replace hT (.rel R) (fun _ _ _ => rfl) h,
    replace hT (.rel R) (fun _ _ _ => rfl) fun i => eq_symm hT (s i).2 (h i)⟩

/-- The elements of the structure of names: closed terms, up to `T ⊢ s = t`. -/
def Names (hT : Sentences T) : Type u := Quotient (same hT)

/-- The class of a closed term. -/
def cls (hT : Sentences T) (t : Closed L) : Names hT := Quotient.mk (same hT) t

theorem cls_eq (hT : Sentences T) {s t : Closed L} :
    cls hT s = cls hT t ↔ Derives T (.eq s.1 t.1) := Quotient.eq (r := same hT)

theorem cls_surj (hT : Sentences T) (q : Names hT) : ∃ t, cls hT t = q := Quotient.exists_rep q

/-- The structure of names: function symbols act on terms, and a relation holds if it is derivable. That
this does not depend on the chosen terms is `names_fn` and `names_rel`. -/
noncomputable def names (hT : Sentences T) : Str L (Names hT) where
  fn f q := cls hT (Closed.app f fun i => (cls_surj hT (q i)).choose)
  rel R := {q | Derives T (.rel R fun i => ((cls_surj hT (q i)).choose).1)}

theorem names_fn (hT : Sentences T) {k : ℕ} (f : L.Fn k) (t : Fin k → Closed L) :
    ((names hT).fn f fun i => cls hT (t i)) = cls hT (Closed.app f t) :=
  (cls_eq hT).2 <| replace_fn hT f fun i =>
    (cls_eq hT).1 (cls_surj hT (cls hT (t i))).choose_spec

theorem names_rel (hT : Sentences T) {k : ℕ} (R : L.Rel k) (t : Fin k → Closed L) :
    (fun i => cls hT (t i)) ∈ (names hT).rel R ↔ Derives T (.rel R fun i => (t i).1) :=
  replace_rel hT R fun i => (cls_eq hT).1 (cls_surj hT (cls hT (t i))).choose_spec

/-- A closed term has its class as its value. -/
theorem names_value (hT : Sentences T) (a : ℕ → Names hT) :
    ∀ (t : Term L) (ht : t.vars = ∅), t.value (names hT) a = cls hT ⟨t, ht⟩ := by
  intro t
  induction t with
  | var x => exact fun ht => absurd ht (Set.singleton_nonempty x).ne_empty
  | app f t ih =>
    intro ht
    have h1 : (fun i => (t i).value (names hT) a) = fun i => cls hT ⟨t i, closed_arg ht i⟩ :=
      funext fun i => ih i _
    simp only [Term.value]
    rw [h1]
    exact names_fn hT f fun i => ⟨t i, closed_arg ht i⟩

/-- Equations, and relation symbols applied to terms. -/
def Atom : Formula L → Prop
  | .eq _ _ | .rel _ _ => True
  | _ => False

/-- An equation or relation between closed terms is true in the structure of names if and only if it is
derivable from `T`. -/
theorem names_atom (hT : Sentences T) {A : Formula L} (hA : Atom A) (h0 : IsSentence A)
    (a : ℕ → Names hT) : A.Holds (names hT) a ↔ Derives T A := by
  cases A with
  | eq s t =>
    have h := Set.union_empty_iff.1 h0
    simp only [Formula.Holds, names_value hT a s h.1, names_value hT a t h.2]
    exact cls_eq hT
  | rel R t =>
    have h : ∀ i, (t i).vars = ∅ := fun i => Set.eq_empty_of_forall_notMem fun x hx =>
      Set.eq_empty_iff_forall_notMem.1 h0 x ⟨i, hx⟩
    have h1 : (fun i => (t i).value (names hT) a) = fun i => cls hT ⟨t i, h i⟩ :=
      funext fun i => names_value hT a _ _
    simp only [Formula.Holds, h1]
    exact names_rel hT R fun i => ⟨t i, h i⟩
  | _ => exact hA.elim

/-! ### Simple rules -/

/-- `A₁ ∧ … ∧ A_k` for `k ≥ 1`. -/
def conj (A : Formula L) : List (Formula L) → Formula L
  | [] => A
  | B :: l => A.and (conj B l)

/-- `A₁ ∧ … ∧ A_k → B`, and `B` for `k = 0`. -/
def ifThen : List (Formula L) → Formula L → Formula L
  | [], B => B
  | A :: l, B => (conj A l).imp B

/-- `∀ x₁ … ∀ x_m, φ`. -/
def alls : List ℕ → Formula L → Formula L
  | [], φ => φ
  | x :: l, φ => .all x (alls l φ)

/-- The part of a simple rule after the quantifiers. -/
def Core (φ : Formula L) : Prop :=
  ∃ (l : List (Formula L)) (B : Formula L), (∀ A ∈ l, Atom A) ∧ Atom B ∧ φ = ifThen l B

/-- A simple rule is a sentence `∀ x₁ … ∀ x_m (A₁ ∧ … ∧ A_k → B)`, `m, k ≥ 0`. -/
def SimpleRule (φ : Formula L) : Prop :=
  IsSentence φ ∧ ∃ (x : List ℕ) (θ : Formula L), Core θ ∧ φ = alls x θ

theorem atom_subst {A : Formula L} (h : Atom A) (x : ℕ) (t : Term L) : Atom (A.subst x t) := by
  cases A with
  | eq _ _ => trivial
  | rel _ _ => trivial
  | _ => exact h.elim

theorem conj_subst (x : ℕ) (t : Term L) : ∀ (l : List (Formula L)) (A : Formula L),
    (conj A l).subst x t = conj (A.subst x t) (l.map fun B => B.subst x t)
  | [], _ => rfl
  | B :: l, A => by simp only [conj, Formula.subst, List.map, conj_subst x t l B]

theorem core_subst {θ : Formula L} (h : Core θ) (x : ℕ) (t : Term L) : Core (θ.subst x t) := by
  obtain ⟨l, B, hl, hB, rfl⟩ := h
  refine ⟨l.map fun A => A.subst x t, B.subst x t, ?_, atom_subst hB x t, ?_⟩
  · intro A hA
    obtain ⟨A', h', rfl⟩ := List.mem_map.1 hA
    exact atom_subst (hl A' h') x t
  · cases l with
    | nil => rfl
    | cons A l => simp only [ifThen, Formula.subst, List.map, conj_subst]

theorem alls_subst {θ : Formula L} (h : Core θ) (x : ℕ) (t : Term L) :
    ∀ l : List ℕ, ∃ θ', Core θ' ∧ (alls l θ).subst x t = alls l θ'
  | [] => ⟨_, core_subst h x t, rfl⟩
  | y :: l => by
    by_cases e : y = x
    · exact ⟨θ, h, by simp only [alls, Formula.subst, e, ite_true]⟩
    · obtain ⟨θ', h', e'⟩ := alls_subst h x t l
      exact ⟨θ', h', by simp only [alls, Formula.subst, e, ite_false, e']⟩

/-! ### Step 2: the structure of names is a model -/

/-- If all of `A₁, …, A_k` are true in the structure of names, `A₁ ∧ … ∧ A_k` is derivable. -/
theorem derives_conj (hT : Sentences T) (a : ℕ → Names hT) : ∀ (l : List (Formula L)) (A : Formula L),
    (∀ B ∈ A :: l, Atom B) → IsSentence (conj A l) → (conj A l).Holds (names hT) a →
      Derives T (conj A l)
  | [], A, hA, h0, h => (names_atom hT (hA A (by simp)) h0 a).1 h
  | B :: l, A, hA, h0, h => by
    have h0' := Set.union_empty_iff.1 h0
    exact derives_two hT ((names_atom hT (hA A (by simp)) h0'.1 a).1 h.1)
      (derives_conj hT a l B (fun C hC => hA C (List.mem_cons_of_mem _ hC)) h0'.2 h.2)
      fun Γ h k => .and_intro h k

/-- The case without quantifiers, after the closed terms are inserted. -/
theorem core_holds (hT : Sentences T) {θ : Formula L} (hθ : Core θ) (h0 : IsSentence θ)
    (h : Derives T θ) (a : ℕ → Names hT) : θ.Holds (names hT) a := by
  obtain ⟨l, B, hl, hB, rfl⟩ := hθ
  cases l with
  | nil => exact (names_atom hT hB h0 a).2 h
  | cons A l =>
    have h0' := Set.union_empty_iff.1 h0
    intro hA
    exact (names_atom hT hB h0'.2 a).2
      (derives_two hT h (derives_conj hT a l A hl h0'.1 hA) fun Γ h k => .imp_elim h k)

/-- Insert closed terms for `x₁, …, x_m`, one after another. -/
theorem rule_holds (hT : Sentences T) : ∀ (l : List ℕ) (θ : Formula L), Core θ →
    IsSentence (alls l θ) → Derives T (alls l θ) → ∀ a, (alls l θ).Holds (names hT) a
  | [], _, hθ, h0, h, a => core_holds hT hθ h0 h a
  | x :: l, θ, hθ, h0, h, a => by
    intro m
    obtain ⟨t, rfl⟩ := cls_surj hT m
    obtain ⟨θ', hθ', e⟩ := alls_subst hθ x t.1 l
    have free := freeFor_closed t.2 x (alls l θ)
    have h1 : IsSentence ((alls l θ).subst x t.1) :=
      isSentence_subst (fun z hz => by_contra fun e => (h0.subset ⟨hz, e⟩).elim) t.2
    have h2 : Derives T ((alls l θ).subst x t.1) :=
      derives_two hT h h fun Γ h _ => .all_elim free h
    have h3 : ((alls l θ).subst x t.1).Holds (names hT) a := by
      rw [e] at h1 h2 ⊢
      exact rule_holds hT l θ' hθ' h1 h2 a
    have h4 := (substitution (names hT) _ x t.1 free a).1 h3
    rwa [names_value hT a t.1 t.2] at h4

theorem names_model (hT : Sentences T) (hR : ∀ φ ∈ T, SimpleRule φ) : IsModel (names hT) T := by
  intro φ hφ a
  obtain ⟨h0, l, θ, hθ, rfl⟩ := hR φ hφ
  exact rule_holds hT l θ hθ h0 (derives_mem hφ) a

/-! ### Step 3: the map to a model -/

/-- `h` respects the constants and the function symbols. -/
def Respects {M : Type u} {N : Type w} (S : Str L M) (S' : Str L N) (h : M → N) : Prop :=
  ∀ {k : ℕ} (f : L.Fn k) (m : Fin k → M), h (S.fn f m) = S'.fn f fun i => h (m i)

theorem names_map (hT : Sentences T) {N : Type w} [Nonempty N] {S : Str L N} (hS : IsModel S T) :
    ∃ h : Names hT → N, Respects (names hT) S h ∧
      (∀ {k : ℕ} (R : L.Rel k) (q : Fin k → Names hT),
        q ∈ (names hT).rel R → (fun i => h (q i)) ∈ S.rel R) ∧
      ∀ h' : Names hT → N, Respects (names hT) S h' → h' = h := by
  let a : ℕ → N := fun _ => Classical.arbitrary N
  let h : Names hT → N := Quotient.lift (fun t : Closed L => t.1.value S a)
    fun s t e => derives_sound (show Derives T (.eq s.1 t.1) from e) hS a
  have hc : ∀ t : Closed L, h (cls hT t) = t.1.value S a := fun _ => rfl
  have rep : ∀ {k : ℕ} (q : Fin k → Names hT), ∃ t : Fin k → Closed L, q = fun i => cls hT (t i) :=
    fun q => ⟨fun i => (cls_surj hT (q i)).choose,
      funext fun i => (cls_surj hT (q i)).choose_spec.symm⟩
  refine ⟨h, fun f q => ?_, fun R q hq => ?_, fun h' hh => ?_⟩
  · obtain ⟨t, rfl⟩ := rep q
    rw [names_fn, hc]
    rfl
  · obtain ⟨t, rfl⟩ := rep q
    exact derives_sound ((names_rel hT R t).1 hq) hS a
  · have key : ∀ (t : Term L) (ht : t.vars = ∅), h' (cls hT ⟨t, ht⟩) = t.value S a := by
      intro t
      induction t with
      | var x => exact fun ht => absurd ht (Set.singleton_nonempty x).ne_empty
      | app f t ih =>
        intro ht
        have e := names_fn hT f fun i => ⟨t i, closed_arg ht i⟩
        have e' := hh f fun i => cls hT ⟨t i, closed_arg ht i⟩
        rw [e] at e'
        refine e'.trans (congrArg (S.fn f) (funext fun i => ih i _))
    funext q
    obtain ⟨t, rfl⟩ := cls_surj hT q
    exact key t.1 t.2

/-! ### Step 4: a constant, a function symbol and an order -/

/-- The constant `c` and the function symbol `f` with one place. -/
inductive StepFn : ℕ → Type
  | c : StepFn 0
  | f : StepFn 1

/-- The symbol `<`. -/
inductive StepRel : ℕ → Type
  | lt : StepRel 2

def Steps : Language.{0, 0} := ⟨StepFn, StepRel⟩

def next (t : Term Steps) : Term Steps := .app StepFn.f fun _ => t
def below (s t : Term Steps) : Formula Steps := .rel StepRel.lt ![s, t]

/-- `x < f(x)` for all `x`; and `x < y` and `y < z` imply `x < z`. -/
def stepRules : Set (Formula Steps) :=
  {alls [0] (below (.var 0) (next (.var 0))),
   alls [0, 1, 2] (((below (.var 0) (.var 1)).and (below (.var 1) (.var 2))).imp
    (below (.var 0) (.var 2)))}

theorem free_below (s t : Term Steps) : (below s t).free = s.vars ∪ t.vars := by
  ext n; simp only [below, Formula.free, Set.mem_ofPred_eq, Fin.exists_fin_two]; rfl

theorem vars_next (t : Term Steps) : (next t).vars = t.vars := by
  ext n; simp only [next, Term.vars, Set.mem_ofPred_eq, Fin.exists_fin_one]

theorem stepRules_simple : ∀ φ ∈ stepRules, SimpleRule φ := by
  rintro φ (rfl | rfl)
  · refine ⟨?_, _, _, ⟨[], below _ _, by simp, trivial, rfl⟩, rfl⟩
    ext n
    simp [alls, Formula.free, free_below, vars_next, Term.vars]
  · refine ⟨?_, _, _, ⟨[below _ _, below _ _], below _ _, ?_, trivial, rfl⟩, rfl⟩
    · ext n
      simp only [alls, Formula.free, free_below, Term.vars, Set.mem_sdiff, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_empty_iff_false]
      tauto
    · intro A hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl <;> trivial

theorem stepRules_sentences : Sentences stepRules := fun φ h => (stepRules_simple φ h).1

/-- A set with an element, a map and a relation as a structure. -/
def stepStr {M : Type} (c : M) (f : M → M) (R : M → M → Prop) : Str Steps M where
  fn
    | .c => fun _ => c
    | .f => fun m => f (m 0)
  rel
    | .lt => {m | R (m 0) (m 1)}

theorem stepStr_model {M : Type} {c : M} {f : M → M} {R : M → M → Prop} (h1 : ∀ p, R p (f p))
    (h2 : ∀ p q r, R p q → R q r → R p r) : IsModel (stepStr c f R) stepRules := by
  rintro φ (rfl | rfl) a
  · exact fun p => h1 p
  · exact fun p q r h => h2 p q r h.1 h.2

/-- `ℕ` with the usual order, with `0` for `c` and `n ↦ n + 1` for `f`. -/
def natStr : Str Steps ℕ := stepStr 0 (· + 1) (· < ·)

/-- The term `fⁿ(c)`. -/
def numeral : ℕ → Closed Steps
  | 0 => Closed.app StepFn.c Fin.elim0
  | n + 1 => Closed.app StepFn.f fun _ => numeral n

/-- The closed terms are `c, f(c), f(f(c)), …`. -/
theorem closed_numeral : ∀ (t : Term Steps) (ht : t.vars = ∅), ∃ n, numeral n = ⟨t, ht⟩ := by
  intro t
  induction t with
  | var x => exact fun ht => absurd ht (Set.singleton_nonempty x).ne_empty
  | app g t ih =>
    intro ht
    cases g with
    | c => exact ⟨0, Subtype.ext (congrArg (Term.app _) (funext fun i => i.elim0))⟩
    | f =>
      obtain ⟨n, hn⟩ := ih 0 (closed_arg ht 0)
      refine ⟨n + 1, Subtype.ext (congrArg (Term.app _) (funext fun i => ?_))⟩
      rw [Subsingleton.elim i 0]
      exact congrArg Subtype.val hn

/-- If `m < n`, then `fᵐ(c) < fⁿ(c)` is derivable: the two rules are true for the names, by Step 2, and
what is true there of closed terms is derivable, by Step 1. -/
theorem numeral_lt {m n : ℕ} (h : m < n) :
    Derives stepRules (below (numeral m).1 (numeral n).1) := by
  let hT := stepRules_sentences
  let a : ℕ → Names hT := fun _ => cls hT (numeral 0)
  have hM := names_model hT stepRules_simple
  let R : Names hT → Names hT → Prop := fun p q => ![p, q] ∈ (names hT).rel StepRel.lt
  have vec : ∀ (s t : Term Steps) (b : ℕ → Names hT),
      (below s t).Holds (names hT) b ↔ R (s.value (names hT) b) (t.value (names hT) b) := by
    intro s t b
    have e : (fun i => ((![s, t] : Fin 2 → Term Steps) i).value (names hT) b) =
        ![s.value (names hT) b, t.value (names hT) b] := by
      funext i; fin_cases i <;> rfl
    exact Iff.of_eq (congrArg (· ∈ (names hT).rel StepRel.lt) e)
  have step : ∀ k, R (cls hT (numeral k)) (cls hT (numeral (k + 1))) := by
    intro k
    have h1 := (vec _ _ _).1 (hM _ (Or.inl rfl) a (cls hT (numeral k)))
    have h2 := names_fn hT StepFn.f fun _ => numeral k
    simp only [next, Term.value, update_self] at h1
    exact h2 ▸ h1
  have trans : ∀ p q r, R p q → R q r → R p r := by
    intro p q r h1 h2
    have h3 := hM _ (Or.inr rfl) a p q r
    simp only [alls, Formula.Holds] at h3
    have h4 := h3 ⟨(vec _ _ _).2 (by simpa [Term.value] using h1),
      (vec _ _ _).2 (by simpa [Term.value] using h2)⟩
    simpa [Term.value] using (vec _ _ _).1 h4
  have key : R (cls hT (numeral m)) (cls hT (numeral n)) := by
    induction n, h using Nat.le_induction with
    | base => exact step m
    | succ n _ ih => exact trans _ _ _ ih (step n)
  have closed : IsSentence (below (numeral m).1 (numeral n).1) := by
    rw [IsSentence, free_below, (numeral m).2, (numeral n).2, Set.union_empty]
  refine (names_atom hT (A := below _ _) trivial closed a).1 ((vec _ _ _).2 ?_)
  rwa [names_value hT a _ (numeral m).2, names_value hT a _ (numeral n).2]

/-- Part (c). The structure of names is a copy of `ℕ`: a bijection `h` with `h(fⁿ(c)) = n` respects `c`
and `f`, and `<` holds in one structure exactly if it holds in the other. -/
theorem names_nat : ∃ h : Names stepRules_sentences → ℕ, Bijective h ∧
    Respects (names stepRules_sentences) natStr h ∧
    (∀ {k : ℕ} (R : Steps.Rel k) (q : Fin k → Names stepRules_sentences),
      q ∈ (names stepRules_sentences).rel R ↔ (fun i => h (q i)) ∈ natStr.rel R) ∧
    ∀ n, h (cls stepRules_sentences (numeral n)) = n := by
  let hT := stepRules_sentences
  have hN : IsModel natStr stepRules :=
    stepStr_model (fun p => Nat.lt_succ_self p) fun _ _ _ => Nat.lt_trans
  obtain ⟨h, h1, h2, -⟩ := names_map hT hN
  have hn : ∀ n, h (cls hT (numeral n)) = n := by
    intro n
    induction n with
    | zero => exact (congrArg h (names_fn hT StepFn.c Fin.elim0)).symm.trans (h1 StepFn.c _)
    | succ n ih =>
      refine (congrArg h (names_fn hT StepFn.f fun _ => numeral n)).symm.trans
        ((h1 StepFn.f _).trans ?_)
      exact congrArg (· + 1) ih
  have rep : ∀ q : Names hT, ∃ n, cls hT (numeral n) = q := by
    intro q
    obtain ⟨t, rfl⟩ := cls_surj hT q
    obtain ⟨n, e⟩ := closed_numeral t.1 t.2
    exact ⟨n, congrArg (cls hT) e⟩
  refine ⟨h, ⟨fun p q e => ?_, fun n => ⟨_, hn n⟩⟩, h1, fun R q => ⟨h2 R q, fun hq => ?_⟩, hn⟩
  · obtain ⟨m, rfl⟩ := rep p
    obtain ⟨n, rfl⟩ := rep q
    rw [hn, hn] at e
    rw [e]
  · cases R with
    | lt =>
      obtain ⟨m, hm⟩ := rep (q 0)
      obtain ⟨n, hn'⟩ := rep (q 1)
      have hlt : m < n := by
        have h3 : h (q 0) < h (q 1) := hq
        rwa [← hm, ← hn', hn, hn] at h3
      have d := numeral_lt hlt
      have e1 : (![(numeral m).1, (numeral n).1] : Fin 2 → Term Steps) =
          fun i => ((![numeral m, numeral n] : Fin 2 → Closed Steps) i).1 := by
        funext i; fin_cases i <;> rfl
      have e2 : q = fun i => cls hT ((![numeral m, numeral n] : Fin 2 → Closed Steps) i) := by
        funext i
        fin_cases i
        · exact hm.symm
        · exact hn'.symm
      rw [below, e1] at d
      rw [e2]
      exact (names_rel hT StepRel.lt _).2 d

/-- The first remark: `T` does not say that nobody is above themselves. In a structure with one element
that is above itself both rules are true. -/
theorem irrefl_not_derivable : ¬ Derives stepRules (.all 0 (below (.var 0) (.var 0)).not) := fun d =>
  derives_sound d (stepStr_model (M := Unit) (c := ()) (f := id) (R := fun _ _ => True)
    (fun _ => trivial) fun _ _ _ _ _ => trivial) (fun _ => ()) () trivial

/-! ### The remark on groups with generators and relations -/

/-- Symbols for `1`, products, inverses, and a constant for each generator. -/
inductive GrpFn (X : Type u) : ℕ → Type u
  | one : GrpFn X 0
  | gen : X → GrpFn X 0
  | inv : GrpFn X 1
  | mul : GrpFn X 2

/-- The language of groups with constants for the elements of `X`. For empty `X` it is the language of
groups. -/
def Grp (X : Type u) : Language.{u, 0} where
  Fn := GrpFn X
  Rel _ := Empty

section Groups
variable {X : Type u}

def one : Term (Grp X) := .app GrpFn.one ![]
def gen (x : X) : Term (Grp X) := .app (GrpFn.gen x) ![]
def inv (s : Term (Grp X)) : Term (Grp X) := .app GrpFn.inv ![s]
def mul (s t : Term (Grp X)) : Term (Grp X) := .app GrpFn.mul ![s, t]

/-- A group with chosen elements `y x` as a structure for this language. -/
def grpStr {G : Type w} [Group G] (y : X → G) : Str (Grp X) G where
  fn
    | .one => fun _ => 1
    | .gen x => fun _ => y x
    | .inv => fun m => (m 0)⁻¹
    | .mul => fun m => m 0 * m 1
  rel R := R.elim

/-- The axioms of groups. -/
def groupLaws (X : Type u) : Set (Formula (Grp X)) :=
  {alls [0, 1, 2] (.eq (mul (mul (.var 0) (.var 1)) (.var 2)) (mul (.var 0) (mul (.var 1) (.var 2)))),
   alls [0] (.eq (mul one (.var 0)) (.var 0)),
   alls [0] (.eq (mul (.var 0) one) (.var 0)),
   alls [0] (.eq (mul (inv (.var 0)) (.var 0)) one),
   alls [0] (.eq (mul (.var 0) (inv (.var 0))) one)}

theorem vars_one : (one : Term (Grp X)).vars = ∅ := closed_app _ fun i => i.elim0
theorem vars_inv (s : Term (Grp X)) : (inv s).vars = s.vars := by
  ext z; simp only [inv, Term.vars, Set.mem_ofPred_eq, Fin.exists_fin_one]; rfl
theorem vars_mul (s t : Term (Grp X)) : (mul s t).vars = s.vars ∪ t.vars := by
  ext z; simp only [mul, Term.vars, Set.mem_ofPred_eq, Fin.exists_fin_two]; rfl

theorem groupLaws_rules : ∀ φ ∈ groupLaws X, SimpleRule φ := by
  have core : ∀ s t : Term (Grp X), Core (.eq s t) := fun s t =>
    ⟨[], .eq s t, by simp, trivial, rfl⟩
  rintro φ (rfl | rfl | rfl | rfl | rfl)
  all_goals
    refine ⟨?_, _, _, core _ _, rfl⟩
    ext z
    simp only [alls, Formula.free, vars_mul, vars_inv, vars_one, Term.vars, Set.mem_sdiff,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto

/-- Every group is a model of the axioms. -/
theorem group_model {G : Type w} [Group G] (y : X → G) : IsModel (grpStr y) (groupLaws X) := by
  rintro φ (rfl | rfl | rfl | rfl | rfl) a
  · exact fun p q r => mul_assoc p q r
  · exact fun p => one_mul p
  · exact fun p => mul_one p
  · exact fun p => inv_mul_cancel p
  · exact fun p => mul_inv_cancel p

/-- Every model of the axioms is a group with chosen elements. -/
theorem model_group {G : Type w} [Nonempty G] (S : Str (Grp X) G) (hS : IsModel S (groupLaws X)) :
    ∃ (_ : Group G) (y : X → G), S = grpStr y := by
  let a : ℕ → G := fun _ => Classical.arbitrary G
  let m : G → G → G := fun p q => S.fn GrpFn.mul ![p, q]
  let i : G → G := fun p => S.fn GrpFn.inv ![p]
  let e : G := S.fn GrpFn.one ![]
  have vm : ∀ (s t : Term (Grp X)) (b : ℕ → G), (mul s t).value S b = m (s.value S b) (t.value S b) :=
    fun s t b => congrArg (S.fn GrpFn.mul) (by funext j; fin_cases j <;> rfl)
  have vi : ∀ (s : Term (Grp X)) (b : ℕ → G), (inv s).value S b = i (s.value S b) :=
    fun s b => congrArg (S.fn GrpFn.inv) (by funext j; fin_cases j; rfl)
  have ve : ∀ b : ℕ → G, (one : Term (Grp X)).value S b = e :=
    fun b => congrArg (S.fn GrpFn.one) (by funext j; exact j.elim0)
  have h1 : ∀ p q r, m (m p q) r = m p (m q r) := by
    intro p q r
    have h := hS _ (Or.inl rfl) a p q r
    simpa [alls, Formula.Holds, vm, Term.value] using h
  have h2 : ∀ p, m e p = p := by
    intro p
    have h := hS _ (Or.inr (Or.inl rfl)) a p
    simpa [alls, Formula.Holds, vm, ve, Term.value] using h
  have h3 : ∀ p, m p e = p := by
    intro p
    have h := hS _ (Or.inr (Or.inr (Or.inl rfl))) a p
    simpa [alls, Formula.Holds, vm, ve, Term.value] using h
  have h4 : ∀ p, m (i p) p = e := by
    intro p
    have h := hS _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) a p
    simpa [alls, Formula.Holds, vm, ve, vi, Term.value] using h
  let g : Group G :=
    { mul := m, one := e, inv := i, mul_assoc := h1, one_mul := h2, mul_one := h3,
      inv_mul_cancel := h4 }
  refine ⟨g, fun x => S.fn (GrpFn.gen x) ![], ?_⟩
  obtain ⟨fn, rel⟩ := S
  simp only [grpStr, Str.mk.injEq]
  constructor
  · funext k f v
    cases f with
    | one => exact congrArg (fn GrpFn.one) (show v = ![] by funext j; exact j.elim0)
    | gen x => exact congrArg (fn (GrpFn.gen x)) (show v = ![] by funext j; exact j.elim0)
    | inv => exact congrArg (fn GrpFn.inv) (show v = ![v 0] by funext j; fin_cases j; rfl)
    | mul => exact congrArg (fn GrpFn.mul) (show v = ![v 0, v 1] by funext j; fin_cases j <;> rfl)
  · funext k R
    exact R.elim

/-- The axioms of groups and the relations `s = t`, for the pairs `(s, t)` in `E`. -/
def presented (E : Set (Closed (Grp X) × Closed (Grp X))) : Set (Formula (Grp X)) :=
  groupLaws X ∪ {φ | ∃ e ∈ E, φ = .eq e.1.1 e.2.1}

theorem presented_rules (E : Set (Closed (Grp X) × Closed (Grp X))) :
    ∀ φ ∈ presented E, SimpleRule φ := by
  rintro φ (h | ⟨e, -, rfl⟩)
  · exact groupLaws_rules φ h
  · exact ⟨Set.union_empty_iff.2 ⟨e.1.2, e.2.2⟩, [], _,
      ⟨[], .eq e.1.1 e.2.1, by simp, trivial, rfl⟩, rfl⟩

/-- The value in `G` of a product of generators and their inverses, when `x` stands for `y x`. -/
def word {G : Type w} [Group G] (y : X → G) (t : Closed (Grp X)) : G :=
  t.1.value (grpStr y) fun _ => 1

/-- The remark on groups. The equations that hold in `G` are those derivable from the axioms of groups and the
relations. -/
theorem generators_relations (E : Set (Closed (Grp X) × Closed (Grp X))) :
    ∃ (G : Type u) (_ : Group G) (g : X → G),
      (∀ s t, word g s = word g t ↔ Derives (presented E) (.eq s.1 t.1)) ∧
      ∀ (H : Type w) [Group H] (y : X → H), (∀ e ∈ E, word y e.1 = word y e.2) →
        ∃! f : G →* H, ∀ x, f (g x) = y x := by
  have hR := presented_rules E
  have hT : Sentences (presented E) := fun φ h => (hR φ h).1
  have hM := names_model hT hR
  have : Nonempty (Names hT) := ⟨cls hT ⟨one, vars_one⟩⟩
  obtain ⟨inst, g, hg⟩ := model_group (names hT) fun φ h => hM φ (Or.inl h)
  refine ⟨Names hT, inst, g, fun s t => ?_, fun H _ y hy => ?_⟩
  · rw [word, word, ← hg, names_value hT _ s.1 s.2, names_value hT _ t.1 t.2]
    exact cls_eq hT
  · have hN : IsModel (grpStr y) (presented E) := by
      rintro φ (h | ⟨e, he, rfl⟩) a
      · exact group_model y φ h a
      · have c : ∀ t : Closed (Grp X), t.1.value (grpStr y) a = word y t := fun t =>
          value_congr _ _ fun x hx => by simp [t.2] at hx
        exact (c e.1).trans ((hy e he).trans (c e.2).symm)
    obtain ⟨h, h1, -, h3⟩ := names_map hT hN
    rw [hg] at h1 h3
    refine ⟨MonoidHom.mk' h fun p q => h1 GrpFn.mul ![p, q], fun x => h1 (GrpFn.gen x) ![], ?_⟩
    intro f hf
    refine MonoidHom.ext fun q => congrFun (h3 f fun k m => ?_) q
    cases k with
    | one => exact map_one f
    | gen x => exact hf x
    | inv => exact map_inv f _
    | mul => exact map_mul f _ _

end Groups

/-- **x.logic.truth.rules-only.solution.** For a set `T` of simple rules in a language with a constant,
the structure of names satisfies the description in the problem and in it a closed term has its class as
its value (Step 1); it is a model of `T` (a); for every model `N` there is exactly one map that respects
constants and function symbols, and it carries true relations to true relations (b). For the rules
`x < f(x)` and "`x < y` and `y < z` imply `x < z`" the structure of names is a copy of `ℕ`, where `c` is `0`
and `f` adds `1` (c); there `fⁿ(c)` is `n`, and every element is some `fⁿ(c)`. The last two parts are the
remarks: these rules do not imply that nobody is above themselves; and groups with generators and
relations. -/
theorem rules_only :
    (∀ (L : Language.{u, v}) (T : Set (Formula L)) (hT : Sentences T), Nonempty (L.Fn 0) →
      (∀ φ ∈ T, SimpleRule φ) →
      Nonempty (Names hT) ∧
      (∀ s t, cls hT s = cls hT t ↔ Derives T (.eq s.1 t.1)) ∧
      (∀ (k : ℕ) (f : L.Fn k) (t : Fin k → Closed L),
        ((names hT).fn f fun i => cls hT (t i)) = cls hT (Closed.app f t)) ∧
      (∀ (k : ℕ) (R : L.Rel k) (t : Fin k → Closed L),
        (fun i => cls hT (t i)) ∈ (names hT).rel R ↔ Derives T (.rel R fun i => (t i).1)) ∧
      (∀ (t : Closed L) (a : ℕ → Names hT), t.1.value (names hT) a = cls hT t) ∧
      IsModel (names hT) T ∧
      ∀ (N : Type w) [Nonempty N] (S : Str L N), IsModel S T →
        ∃ h : Names hT → N, Respects (names hT) S h ∧
          (∀ (k : ℕ) (R : L.Rel k) (q : Fin k → Names hT),
            q ∈ (names hT).rel R → (fun i => h (q i)) ∈ S.rel R) ∧
          ∀ h' : Names hT → N, Respects (names hT) S h' → h' = h) ∧
    ((∀ φ ∈ stepRules, SimpleRule φ) ∧
      ∃ h : Names stepRules_sentences → ℕ, Bijective h ∧
        Respects (names stepRules_sentences) natStr h ∧
        (∀ (k : ℕ) (R : Steps.Rel k) (q : Fin k → Names stepRules_sentences),
          q ∈ (names stepRules_sentences).rel R ↔ (fun i => h (q i)) ∈ natStr.rel R) ∧
        ∀ n, h (cls stepRules_sentences (numeral n)) = n) ∧
    ¬ Derives stepRules (.all 0 (below (.var 0) (.var 0)).not) ∧
    ∀ (X : Type u) (E : Set (Closed (Grp X) × Closed (Grp X))),
      ∃ (G : Type u) (_ : Group G) (g : X → G),
        (∀ s t, word g s = word g t ↔ Derives (presented E) (.eq s.1 t.1)) ∧
        ∀ (H : Type w) [Group H] (y : X → H), (∀ e ∈ E, word y e.1 = word y e.2) →
          ∃! f : G →* H, ∀ x, f (g x) = y x := by
  refine ⟨fun L T hT ⟨c⟩ hR => ⟨⟨cls hT (Closed.app c Fin.elim0)⟩, fun _ _ => cls_eq hT,
    fun _ => names_fn hT, fun _ => names_rel hT, fun t a => names_value hT a t.1 t.2,
    names_model hT hR, fun N _ S hS => ?_⟩,
    ⟨stepRules_simple, ?_⟩, irrefl_not_derivable, fun X E => generators_relations E⟩
  · obtain ⟨h, h1, h2, h3⟩ := names_map hT hS
    exact ⟨h, h1, fun _ => h2, h3⟩
  · obtain ⟨h, h1, h2, h3, h4⟩ := names_nat
    exact ⟨h, h1, h2, fun _ => h3, h4⟩

end Arche.Lessons.Next.N8Truth.RulesOnly
