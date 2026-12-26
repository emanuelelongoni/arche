import Arche.Lessons.Next.N8Truth.Witnesses

/-!
# A world whose inhabitants are names

Certificate for `logic.truth.world-of-names.proof`: the structure on the classes of closed terms, and
the theorem that a sentence is true in it exactly if it is derivable. The language is arbitrary here.
-/

namespace Arche.Lessons.Next.N8Truth.WorldOfNames

open Arche.Lessons.First.W1Sentences Syntax Semantics Rules Lists Renaming Witnesses
open scoped Classical

universe u v

variable {L : Language.{u, v}} {T : Set (Formula L)}

/-- A term without variables. -/
abbrev Closed (L : Language.{u, v}) := {t : Term L // t.vars = ∅}

theorem app_closed {k : ℕ} (f : L.Fn k) {t : Fin k → Term L} (h : ∀ i, (t i).vars = ∅) :
    (Term.app f t).vars = ∅ := by
  ext x; simp [Term.vars, h]

/-- The closed term `f(t₁, …, t_k)`. -/
def Closed.app {k : ℕ} (f : L.Fn k) (t : Fin k → Closed L) : Closed L :=
  ⟨.app f fun i => (t i).1, app_closed f fun i => (t i).2⟩

/-- Nothing can be inserted in a closed term. -/
theorem subst_closed {s : Term L} (hs : s.vars = ∅) (x : ℕ) (t : Term L) : Term.subst x t s = s :=
  term_subst_of_not_mem (by simp [hs])

/-! ### Step 1: the structure is well defined -/

/-- The second rule for equality, for `T`. -/
theorem derives_replace (hT : Sentences T) {φ : Formula L} {x : ℕ} {s t : Term L}
    (hs : s.vars = ∅) (ht : t.vars = ∅) (h : Derives T (.eq s t)) (k : Derives T (φ.subst x s)) :
    Derives T (φ.subst x t) :=
  let ⟨Γ, h1, h2, h3⟩ := common hT h k
  ⟨Γ, h1, .eq_elim (freeFor_closed hs x φ) (freeFor_closed ht x φ) h2 h3⟩

theorem same_refl (T : Set (Formula L)) (t : Term L) : Derives T (.eq t t) :=
  ⟨∅, by simp, .eq_refl⟩

theorem same_symm (hT : Sentences T) {s t : Term L} (hs : s.vars = ∅) (ht : t.vars = ∅)
    (h : Derives T (.eq s t)) : Derives T (.eq t s) := by
  have k := derives_replace hT (φ := .eq (.var 0) s) (x := 0) hs ht h
  simp only [Formula.subst, Term.subst, ite_true, subst_closed hs] at k
  exact k (same_refl T s)

theorem same_trans (hT : Sentences T) {r s t : Term L} (hr : r.vars = ∅) (hs : s.vars = ∅)
    (ht : t.vars = ∅) (h : Derives T (.eq r s)) (h' : Derives T (.eq s t)) : Derives T (.eq r t) := by
  have k := derives_replace hT (φ := .eq r (.var 0)) (x := 0) hs ht h'
  simp only [Formula.subst, Term.subst, ite_true, subst_closed hr] at k
  exact k h

/-- `s ∼ t` if `T ⊢ s = t`. -/
def Same (T : Set (Formula L)) (s t : Closed L) : Prop := Derives T (.eq s.1 t.1)

/-- The rules for equality show that `∼` is an equivalence relation. -/
theorem same_equivalence (hT : Sentences T) : Equivalence (Same T) where
  refl t := same_refl T t.1
  symm {s t} h := same_symm hT s.2 t.2 h
  trans {r s t} h k := same_trans hT r.2 s.2 t.2 h k

/-- One entry after another may be replaced by an equal one: `P(u)` is an equation or a relation in
which the terms `u₁, …, u_k` stand, and the entries at the places of `A` have been replaced. -/
theorem replace_entries (hT : Sentences T) {k : ℕ} (P : (Fin k → Term L) → Formula L)
    (hP : ∀ (u : Fin k → Term L) (j : Fin k) (r : Term L), (∀ i, (u i).vars = ∅) →
      (P (Function.update u j (.var 0))).subst 0 r = P (Function.update u j r))
    {s t : Fin k → Closed L} (h : ∀ i, Same T (s i) (t i)) (hs : Derives T (P fun i => (s i).1)) :
    Derives T (P fun i => (t i).1) := by
  have key : ∀ A : Finset (Fin k),
      Derives T (P (A.piecewise (fun i => (t i).1) fun i => (s i).1)) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa using hs
    | insert j A hj ih =>
      have hu : ∀ i, ((A.piecewise (fun i => (t i).1) fun i => (s i).1) i).vars = ∅ := by
        intro i
        by_cases hi : i ∈ A
        · simpa [hi] using (t i).2
        · simpa [hi] using (s i).2
      rw [Finset.piecewise_insert, ← hP _ j _ hu]
      refine derives_replace hT (s j).2 (t j).2 (h j) ?_
      rw [hP _ j _ hu]
      have e : Function.update (A.piecewise (fun i => (t i).1) fun i => (s i).1) j (s j).1 =
          A.piecewise (fun i => (t i).1) fun i => (s i).1 := by
        rw [Function.update_eq_self_iff]; simp [hj]
      rwa [e]
  simpa using key Finset.univ

theorem subst_update {k : ℕ} (u : Fin k → Term L) (j : Fin k) (r : Term L)
    (hu : ∀ i, (u i).vars = ∅) :
    (fun i => Term.subst 0 r (Function.update u j (.var 0) i)) = Function.update u j r := by
  funext i
  by_cases e : i = j
  · subst e; simp [Term.subst]
  · simp [e, subst_closed (hu i)]

/-- `f^M` does not depend on the names chosen. -/
theorem same_app (hT : Sentences T) {k : ℕ} (f : L.Fn k) {s t : Fin k → Closed L}
    (h : ∀ i, Same T (s i) (t i)) : Same T (Closed.app f s) (Closed.app f t) :=
  replace_entries hT (fun u => .eq (Closed.app f s).1 (.app f u))
    (fun u j r hu => by
      simp only [Formula.subst, Term.subst, subst_update u j r hu, subst_closed (Closed.app f s).2])
    h (same_refl T _)

/-- `R^M` does not depend on the names chosen. -/
theorem same_rel (hT : Sentences T) {k : ℕ} (R : L.Rel k) {s t : Fin k → Closed L}
    (h : ∀ i, Same T (s i) (t i)) (hs : Derives T (.rel R fun i => (s i).1)) :
    Derives T (.rel R fun i => (t i).1) :=
  replace_entries hT (fun u => .rel R u)
    (fun u j r hu => by simp only [Formula.subst, subst_update u j r hu]) h hs

/-- The set `M` of the classes `[t]`. -/
def World (hT : Sentences T) : Type u := Quotient ⟨Same T, same_equivalence hT⟩

/-- The class `[t]`. -/
def cls (hT : Sentences T) (t : Closed L) : World hT := Quotient.mk _ t

theorem cls_eq (hT : Sentences T) {s t : Closed L} : cls hT s = cls hT t ↔ Derives T (.eq s.1 t.1) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem cls_surjective (hT : Sentences T) (m : World hT) : ∃ t, cls hT t = m := Quotient.exists_rep m

/-- `f^M([t₁], …, [t_k]) = [f(t₁, …, t_k)]`, and `([t₁], …, [t_k]) ∈ R^M` if `T ⊢ R(t₁, …, t_k)`. -/
structure Describes (hT : Sentences T) (S : Str L (World hT)) : Prop where
  fn : ∀ {k : ℕ} (f : L.Fn k) (t : Fin k → Closed L),
    S.fn f (fun i => cls hT (t i)) = cls hT (Closed.app f t)
  rel : ∀ {k : ℕ} (R : L.Rel k) (t : Fin k → Closed L),
    (fun i => cls hT (t i)) ∈ S.rel R ↔ Derives T (.rel R fun i => (t i).1)

/-- The two lines describe one and only one structure on `M`. -/
theorem describes_unique (hT : Sentences T) : ∃! S : Str L (World hT), Describes hT S := by
  have rep : ∀ {k : ℕ} (m : Fin k → World hT), ∃ t : Fin k → Closed L, (fun i => cls hT (t i)) = m :=
    fun m => ⟨fun i => (cls_surjective hT (m i)).choose,
      funext fun i => (cls_surjective hT (m i)).choose_spec⟩
  let S : Str L (World hT) :=
    { fn := fun f m => cls hT (Closed.app f (rep m).choose)
      rel := fun R => {m | Derives T (.rel R fun i => ((rep m).choose i).1)} }
  have same : ∀ {k : ℕ} (t : Fin k → Closed L) (i : Fin k),
      Same T ((rep fun i => cls hT (t i)).choose i) (t i) := fun t i =>
    (cls_eq hT).1 (congrFun (rep fun i => cls hT (t i)).choose_spec i)
  refine ⟨S, ⟨fun f t => (cls_eq hT).2 (same_app hT f (same t)), fun R t =>
    ⟨same_rel hT R (same t), same_rel hT R fun i => (same_equivalence hT).symm (same t i)⟩⟩, ?_⟩
  rintro ⟨fn, rel⟩ h
  have h1 : @fn = @Str.fn L _ S := by
    funext k f m
    obtain ⟨t, rfl⟩ := rep m
    exact (h.fn f t).trans ((cls_eq hT).2 (same_app hT f (same t))).symm
  have h2 : @rel = @Str.rel L _ S := by
    funext k R
    ext m
    obtain ⟨t, rfl⟩ := rep m
    exact (h.rel R t).trans
      ⟨same_rel hT R fun i => (same_equivalence hT).symm (same t i), same_rel hT R (same t)⟩
  subst h1 h2
  rfl

/-- There is at least one closed term, because (a) gives a constant. -/
theorem exists_const (ha : HasNames T) : Nonempty (L.Fn 0) :=
  let ⟨c, _⟩ := ha .bot 0 (Set.empty_subset _)
  ⟨c⟩

section Truth
variable {hT : Sentences T} {S : Str L (World hT)}

/-- A closed term `t` has the value `[t]`. -/
theorem value_closed (hS : Describes hT S) (a : ℕ → World hT) (t : Term L) (ht : t.vars = ∅) :
    t.value S a = cls hT ⟨t, ht⟩ := by
  induction t with
  | var x => exact absurd ht (Set.singleton_nonempty x).ne_empty
  | app f t ih =>
    have hi : ∀ i, (t i).vars = ∅ := fun i =>
      Set.eq_empty_of_forall_notMem fun x hx => by
        have : x ∈ (Term.app f t).vars := ⟨i, hx⟩
        rw [ht] at this
        exact this
    have h1 : (fun i => (t i).value S a) = fun i => cls hT ⟨t i, hi i⟩ := funext fun i => ih i (hi i)
    change S.fn f (fun i => (t i).value S a) = _
    rw [h1, hS.fn]
    rfl

/-! ### Step 2: and, or, if -/

/-- By (b) and consistency exactly one of `φ` and `¬ φ` is derivable. -/
theorem derives_not_iff (hT : Sentences T) (hc : Consistent T) (hb : Decides T) {φ : Formula L}
    (hφ : IsSentence φ) : Derives T φ.not ↔ ¬ Derives T φ :=
  ⟨fun h k => hc (derives_mp hT h k), fun h =>
    derives_mem ((hb φ hφ).resolve_left fun k => h (derives_mem k))⟩

theorem derives_and_iff (hT : Sentences T) {φ ψ : Formula L} :
    Derives T (φ.and ψ) ↔ Derives T φ ∧ Derives T ψ :=
  ⟨fun ⟨Γ, h1, h2⟩ => ⟨⟨Γ, h1, .and_left h2⟩, ⟨Γ, h1, .and_right h2⟩⟩, fun ⟨h, k⟩ =>
    let ⟨Γ, h1, h2, h3⟩ := common hT h k
    ⟨Γ, h1, .and_intro h2 h3⟩⟩

theorem derives_or_iff (hT : Sentences T) (hc : Consistent T) (hb : Decides T) {φ ψ : Formula L}
    (hφ : IsSentence φ) (hψ : IsSentence ψ) :
    Derives T (φ.or ψ) ↔ Derives T φ ∨ Derives T ψ := by
  constructor
  · intro h
    by_contra hn
    rw [not_or] at hn
    have h1 := (derives_not_iff hT hc hb hφ).2 hn.1
    have h2 := (derives_not_iff hT hc hb hψ).2 hn.2
    have h3 : Derivable {φ.or ψ, φ.not, ψ.not} .bot :=
      .cases (φ := φ) (ψ := ψ) (.assumption (by simp))
        (.imp_elim (φ := φ) (.assumption (by simp [Formula.not])) (.assumption (by simp)))
        (.imp_elim (φ := ψ) (.assumption (by simp [Formula.not])) (.assumption (by simp)))
    refine hc (derives_cut hT h3 fun γ hγ => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl | rfl
    · exact h
    · exact h1
    · exact h2
  · rintro (⟨Γ, h1, h2⟩ | ⟨Γ, h1, h2⟩)
    · exact ⟨Γ, h1, .or_left h2⟩
    · exact ⟨Γ, h1, .or_right h2⟩

theorem derives_imp_iff (hT : Sentences T) (hc : Consistent T) (hb : Decides T) {φ ψ : Formula L}
    (hφ : IsSentence φ) : Derives T (φ.imp ψ) ↔ (Derives T φ → Derives T ψ) := by
  constructor
  · exact fun h k => derives_mp hT h k
  · intro h
    by_cases k : Derives T φ
    · have h1 : Derivable {ψ} (φ.imp ψ) := .imp_intro (.assumption (by simp))
      exact derives_cut hT h1 fun γ hγ => Finset.mem_singleton.1 hγ ▸ h k
    · have h1 : Derivable {φ.not} (φ.imp ψ) := .imp_intro (.contradiction
        (.imp_elim (φ := φ) (.assumption (by simp [Formula.not])) (.assumption (by simp))))
      exact derives_cut hT h1 fun γ hγ =>
        Finset.mem_singleton.1 hγ ▸ (derives_not_iff hT hc hb hφ).2 k

/-! ### Step 3: every and some -/

/-- The number of the signs `∧, ∨, →, ∀, ∃`. -/
def signs : Formula L → ℕ
  | .bot | .eq _ _ | .rel _ _ => 0
  | .and φ ψ | .or φ ψ | .imp φ ψ => signs φ + signs ψ + 1
  | .all _ φ | .ex _ φ => signs φ + 1

/-- Inserting a term changes no sign. -/
theorem signs_subst (x : ℕ) (t : Term L) (φ : Formula L) : signs (φ.subst x t) = signs φ := by
  induction φ with
  | bot | eq _ _ | rel _ _ => rfl
  | and _ _ h k | or _ _ h k | imp _ _ h k => simp only [Formula.subst, signs, h, k]
  | all y _ h | ex y _ h =>
    by_cases e : y = x
    · simp only [Formula.subst, e, ite_true]
    · simp only [Formula.subst, e, ite_false, signs, h]

/-- `T ⊢ ∃ x φ` exactly if `T ⊢ φ[t/x]` for some closed term `t`. -/
theorem derives_ex_iff (hT : Sentences T) (ha : HasNames T) {φ : Formula L} {x : ℕ}
    (hφ : φ.free ⊆ {x}) : Derives T (.ex x φ) ↔ ∃ t : Closed L, Derives T (φ.subst x t.1) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := ha φ x hφ
    exact ⟨⟨const c, const_vars c⟩, derives_mp hT hc h⟩
  · rintro ⟨t, Γ, h1, h2⟩
    exact ⟨Γ, h1, .ex_intro (freeFor_closed t.2 x φ) h2⟩

/-- From `¬ ∃ x ¬ φ` one gets `φ` by contradiction, and then `∀ x φ`. -/
theorem all_of_not_ex_not (φ : Formula L) (x : ℕ) :
    Derivable {(Formula.ex x φ.not).not} (.all x φ) := by
  have h1 : Derivable {φ.not, (Formula.ex x φ.not).not} (.ex x φ.not) :=
    .ex_intro (freeFor_self x _) (by rw [subst_self]; exact .assumption (by simp))
  have h2 : Derivable {(Formula.ex x φ.not).not} φ :=
    .contradiction (.imp_elim (φ := .ex x φ.not) (.assumption (by simp [Formula.not])) h1)
  refine .all_intro (fun γ hγ hx => ?_) h2
  rw [Finset.mem_singleton.1 hγ] at hx
  rcases hx with h | h
  · exact h.2 rfl
  · exact h

/-- `T ⊢ ∀ x φ` exactly if `T ⊢ φ[t/x]` for all closed terms `t`. -/
theorem derives_all_iff (hT : Sentences T) (hc : Consistent T) (ha : HasNames T) (hb : Decides T)
    {φ : Formula L} {x : ℕ} (hφ : φ.free ⊆ {x}) :
    Derives T (.all x φ) ↔ ∀ t : Closed L, Derives T (φ.subst x t.1) := by
  constructor
  · rintro ⟨Γ, h1, h2⟩ t
    exact ⟨Γ, h1, .all_elim (freeFor_closed t.2 x φ) h2⟩
  · intro h
    by_contra hn
    have hφ' : φ.not.free ⊆ {x} := Set.union_subset hφ (Set.empty_subset _)
    have h1 : ¬ Derives T (Formula.ex x φ.not).not := fun k =>
      hn (derives_cut hT (all_of_not_ex_not φ x) fun γ hγ => Finset.mem_singleton.1 hγ ▸ k)
    have h2 : Derives T (.ex x φ.not) :=
      not_not.1 fun k => h1 ((derives_not_iff hT hc hb (isSentence_ex hφ')).2 k)
    obtain ⟨c, h3⟩ := ha φ.not x hφ'
    have h4 : Derives T (φ.subst x (const c)).not := derives_mp hT h3 h2
    exact hc (derives_mp hT h4 (h ⟨const c, const_vars c⟩))

/-- `φ[t/x]` is true in `M` exactly if `φ` is true for the element `[t]`. -/
theorem holds_cls (hS : Describes hT S) (φ : Formula L) (x : ℕ) (t : Closed L) (a : ℕ → World hT) :
    (φ.subst x t.1).Holds S a ↔ φ.Holds S (Function.update a x (cls hT t)) := by
  rw [substitution S φ x t.1 (freeFor_closed t.2 x φ) a, value_closed hS a t.1 t.2]

/-- The claim for all sentences, by induction on the number of signs. -/
theorem holds_iff (hS : Describes hT S) (hc : Consistent T) (ha : HasNames T) (hb : Decides T) :
    ∀ (n : ℕ) (φ : Formula L), signs φ = n → IsSentence φ → ∀ a, φ.Holds S a ↔ Derives T φ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro φ hn hφ a
    cases φ with
    | bot => exact ⟨fun h => h.elim, hc⟩
    | eq s t =>
      obtain ⟨h1, h2⟩ := Set.union_empty_iff.1 hφ
      change s.value S a = t.value S a ↔ _
      rw [value_closed hS a s h1, value_closed hS a t h2, cls_eq]
    | rel R t =>
      have hi : ∀ i, (t i).vars = ∅ := fun i => Set.eq_empty_of_forall_notMem fun x hx => by
        have h : x ∈ (Formula.rel R t).free := ⟨i, hx⟩
        rw [show (Formula.rel R t).free = ∅ from hφ] at h
        exact h
      have h1 : (fun i => (t i).value S a) = fun i => cls hT ⟨t i, hi i⟩ :=
        funext fun i => value_closed hS a (t i) (hi i)
      change (fun i => (t i).value S a) ∈ S.rel R ↔ _
      rw [h1]
      exact hS.rel R fun i => ⟨t i, hi i⟩
    | and φ ψ =>
      obtain ⟨h1, h2⟩ := Set.union_empty_iff.1 hφ
      simp only [signs] at hn
      rw [derives_and_iff hT, ← ih _ (by omega) φ rfl h1 a, ← ih _ (by omega) ψ rfl h2 a]
      exact Iff.rfl
    | or φ ψ =>
      obtain ⟨h1, h2⟩ := Set.union_empty_iff.1 hφ
      simp only [signs] at hn
      rw [derives_or_iff hT hc hb h1 h2, ← ih _ (by omega) φ rfl h1 a, ← ih _ (by omega) ψ rfl h2 a]
      exact Iff.rfl
    | imp φ ψ =>
      obtain ⟨h1, h2⟩ := Set.union_empty_iff.1 hφ
      simp only [signs] at hn
      rw [derives_imp_iff hT hc hb h1, ← ih _ (by omega) φ rfl h1 a, ← ih _ (by omega) ψ rfl h2 a]
      exact Iff.rfl
    | ex x φ =>
      have hx : φ.free ⊆ {x} := Set.sdiff_eq_empty.1 hφ
      simp only [signs] at hn
      have step : ∀ t : Closed L, φ.Holds S (Function.update a x (cls hT t)) ↔
          Derives T (φ.subst x t.1) := fun t => by
        rw [← holds_cls hS, ih _ (by omega) _ (signs_subst x t.1 φ) (isSentence_subst hx t.2) a]
      rw [derives_ex_iff hT ha hx]
      constructor
      · rintro ⟨m, hm⟩
        obtain ⟨t, rfl⟩ := cls_surjective hT m
        exact ⟨t, (step t).1 hm⟩
      · rintro ⟨t, ht⟩
        exact ⟨cls hT t, (step t).2 ht⟩
    | all x φ =>
      have hx : φ.free ⊆ {x} := Set.sdiff_eq_empty.1 hφ
      simp only [signs] at hn
      have step : ∀ t : Closed L, φ.Holds S (Function.update a x (cls hT t)) ↔
          Derives T (φ.subst x t.1) := fun t => by
        rw [← holds_cls hS, ih _ (by omega) _ (signs_subst x t.1 φ) (isSentence_subst hx t.2) a]
      rw [derives_all_iff hT hc ha hb hx]
      constructor
      · exact fun h t => (step t).1 (h _)
      · intro h m
        obtain ⟨t, rfl⟩ := cls_surjective hT m
        exact (step t).2 (h t)

end Truth

/-- Certifies `logic.truth.world-of-names.proof`. Let `T` be a consistent set of sentences with (a) and
(b). Then `s ∼ t`, that is `T ⊢ s = t`, is an equivalence relation on the closed terms; the set `M` of
the classes is not empty; the two lines of the statement describe exactly one structure on `M`; a closed
term `t` has the value `[t]` in it; and a sentence is true in it exactly if it is derivable from `T`. -/
theorem world_of_names (hT : Sentences T) (hc : Consistent T) (ha : HasNames T) (hb : Decides T) :
    Equivalence (Same T) ∧ Nonempty (World hT) ∧ (∃! S : Str L (World hT), Describes hT S) ∧
    ∀ S : Str L (World hT), Describes hT S →
      (∀ (a : ℕ → World hT) (t : Closed L), t.1.value S a = cls hT t) ∧
      ∀ φ : Formula L, IsSentence φ → (True' S φ ↔ Derives T φ) := by
  obtain ⟨c⟩ := exists_const ha
  have m : World hT := cls hT ⟨const c, const_vars c⟩
  refine ⟨same_equivalence hT, ⟨m⟩, describes_unique hT, fun S hS =>
    ⟨fun a t => value_closed hS a t.1 t.2, fun φ hφ => ?_⟩⟩
  have key := holds_iff hS hc ha hb _ φ rfl hφ
  exact ⟨fun h => (key fun _ => m).1 (h _), fun h a => (key a).2 h⟩

end Arche.Lessons.Next.N8Truth.WorldOfNames
