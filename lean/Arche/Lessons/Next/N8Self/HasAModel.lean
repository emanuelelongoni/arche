import Arche.Lessons.Next.N8Self.FiniteModels
import Arche.Lessons.Next.N8Truth.Completeness

/-!
# Can it be true somewhere?

Certificate for `x.logic.self.has-a-model.solution`, for the language of `logic.self.church` with the
numbering of its sentences from `Church.lean`.
-/

namespace Arche.Lessons.Next.N8Self.HasAModel

open Arche.Lessons.First.W1Sentences Syntax
open Arche.Lessons.Next.N8Truth.Lists
open Church FiniteModels Primrec

variable {m : ℕ}

noncomputable instance : DecidableEq (Fm m) := Classical.decEq _
noncomputable instance : DecidableEq (Tm m) := Classical.decEq _

theorem p_mem {α β : Type} [Primcodable α] [Primcodable β] [DecidableEq β] {f : α → β}
    {l : α → List β} (hf : Primrec f) (hl : Primrec l) : PrimrecPred fun a => f a ∈ l a :=
  ((PrimrecRel.exists_mem_list (R := fun a b : β => a = b) Primrec.eq).comp hl hf).of_eq
    fun a => by simp

/-! ### Derivations are words

For Step 1. By `logic.truth.completeness` a sentence is true in all structures if and only if it can be
derived. Here derivations are written as lists of instructions, and it is computed what such a list
derives. -/

/-- The words of a term or formula before and after the replacement of the variable `x` by the term
with the word `u`. -/
def substOp (x : ℕ) (u : List Tok) (t : Tok) (l : List (List Tok × List Tok)) :
    List Tok × List Tok :=
  (wordOp t (l.map Prod.fst), if t.1 = 0 ∧ t.2 = x then u else
    if 8 < t.1 ∧ t.2 = x then wordOp t (l.map Prod.fst) else wordOp t (l.map Prod.snd))

theorem foldT_subst (x : ℕ) (u : Tm m) (t : Tm m) :
    foldT (substOp x (wordT u)) t = (wordT t, wordT (Term.subst x u t)) := by
  induction t using term_ind with
  | var n => by_cases h : n = x <;> simp [foldT, substOp, Term.subst, wordT, h]
  | c => simp [foldT, substOp, Term.subst, wordT, cst]
  | f i t h =>
    change substOp x (wordT u) (2, i.val) [foldT _ t] = _
    rw [h]; simp [foldT, substOp, Term.subst, wordT, app]

theorem fold_subst (x : ℕ) (u : Tm m) (φ : Fm m) :
    fold (substOp x (wordT u)) φ = (word φ, word (φ.subst x u)) := by
  have hE : ∀ s t : Tm m, (E s t).subst x u = E (Term.subst x u s) (Term.subst x u t) := by
    intro s t
    simp only [E, Formula.subst]
    congr 1; funext i; fin_cases i <;> rfl
  have hT := foldT_subst x u
  simp only [wordT] at hT
  induction φ using formula_ind with
  | rel s t => rw [hE]; simp [fold, E, hT, substOp, word, wordT]
  | all y φ h => by_cases k : y = x <;> simp [fold, h, substOp, word, Formula.subst, k]
  | ex y φ h => by_cases k : y = x <;> simp [fold, h, substOp, word, Formula.subst, k]
  | _ => simp_all [fold, substOp, word, wordT, Formula.subst]

section
variable {α : Type} [Primcodable α] {x : α → ℕ} {u : α → Tm m} {f : α → Fm m}

theorem p_wordOp {t : α → Tok} {l : α → List (List Tok)} (ht : Primrec t) (hl : Primrec l) :
    Primrec fun a => wordOp (t a) (l a) :=
  list_append.comp (list_flatten.comp (list_reverse.comp hl))
    (list_cons.comp ht (Primrec.const []))

theorem p_subst (hx : Primrec x) (hu : Primrec u) (hf : Primrec f) :
    Primrec fun a => (f a).subst (x a) (u a) := by
  have hl : Primrec fun p : α × Tok × List (List Tok × List Tok) => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have ht : Primrec fun p : α × Tok × List (List Tok × List Tok) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hx' : Primrec fun p : α × Tok × List (List Tok × List Tok) => x p.1 := hx.comp Primrec.fst
  have h1 := p_wordOp ht (list_map hl (Primrec.fst.comp Primrec.snd).to₂)
  have h2 := p_wordOp ht (list_map hl (Primrec.snd.comp Primrec.snd).to₂)
  have e := Primrec.eq.comp (Primrec.snd.comp ht) hx'
  refine word_iff.mp ((Primrec.snd.comp (primrec_fold (op := fun a => substOp (x a) (wordT (u a)))
    (h1.pair (Primrec.ite ((Primrec.eq.comp (Primrec.fst.comp ht) (Primrec.const 0)).and e)
      ((wordT_iff.mpr hu).comp Primrec.fst)
      (Primrec.ite ((nat_lt.comp (Primrec.const 8) (Primrec.fst.comp ht)).and e) h1 h2))) hf)).of_eq
      fun a => by rw [fold_subst])

theorem p_free (hx : Primrec x) (hf : Primrec f) : PrimrecPred fun a => x a ∈ (f a).free :=
  (p_mem hx (primrec_fold (op := fun _ => freeOp) primrec_freeOp hf)).of_eq fun _ => mem_free _ _

/-- The free variables, and whether a term with the variables `v` is free for `x`. -/
def freeForOp (x : ℕ) (v : List ℕ) (t : Tok) (l : List (List ℕ × Bool)) : List ℕ × Bool :=
  (freeOp t (l.map Prod.fst), if 8 < t.1 ∧ x ∉ freeOp t (l.map Prod.fst) then true else
    if 8 < t.1 ∧ t.2 ∈ v then false else l.all Prod.snd)

theorem foldT_freeFor (x : ℕ) (v : List ℕ) (t : Tm m) :
    foldT (freeForOp x v) t = (foldT freeOp t, true) := by
  induction t using term_ind with
  | var n => simp [foldT, freeForOp]
  | c => simp [foldT, freeForOp, cst]
  | f i t h =>
    change freeForOp x v (2, i.val) [foldT _ t] = _
    rw [h]; simp [foldT, freeForOp, app]

theorem fold_freeFor (x : ℕ) (u : Tm m) (φ : Fm m) :
    (fold (freeForOp x (foldT freeOp u)) φ).1 = fold freeOp φ ∧
      ((fold (freeForOp x (foldT freeOp u)) φ).2 = true ↔ φ.FreeFor x u) := by
  have hq : ∀ (y k : ℕ) (φ : Fm m) (p : List ℕ × Bool), 8 < k → p.1 = fold freeOp φ →
      (p.2 = true ↔ φ.FreeFor x u) → ((freeForOp x (foldT freeOp u) (k, y) [p]).2 = true ↔
        (x ∈ φ.free \ {y} → y ∉ u.vars ∧ φ.FreeFor x u)) := by
    intro y k φ p hk h1 h2
    have h3 : x ∈ freeOp (k, y) [p.1] ↔ x ∈ φ.free \ {y} := by
      rw [h1]
      simp [freeOp, show k ≠ 0 by omega, hk, mem_free]
    by_cases hx : x ∈ φ.free \ {y}
    · by_cases hy : y ∈ u.vars <;> simp [freeForOp, hk, h3, hx, hy, mem_varsT, h2]
    · simp [freeForOp, hk, h3, hx]
  induction φ using formula_ind with
  | all y φ h => exact ⟨by simp [fold, freeForOp, h.1], hq y 9 φ _ (by omega) h.1 h.2⟩
  | ex y φ h => exact ⟨by simp [fold, freeForOp, h.1], hq y 10 φ _ (by omega) h.1 h.2⟩
  | bot => simp [fold, freeForOp, Formula.FreeFor]
  | eq s t => simp [fold, foldT_freeFor, freeForOp, Formula.FreeFor]
  | rel s t => simp [fold, E, foldT_freeFor, freeForOp, Formula.FreeFor]
  | and φ ψ h k | or φ ψ h k | imp φ ψ h k =>
    exact ⟨by simp [fold, freeForOp, h.1, k.1],
      by simp [fold, freeForOp, h.2, k.2, Formula.FreeFor, and_comm]⟩

theorem p_freeFor (hx : Primrec x) (hu : Primrec u) (hf : Primrec f) :
    PrimrecPred fun a => (f a).FreeFor (x a) (u a) := by
  have hl : Primrec fun p : α × Tok × List (List ℕ × Bool) => p.2.2 := Primrec.snd.comp Primrec.snd
  have ht : Primrec fun p : α × Tok × List (List ℕ × Bool) => p.2.1 := Primrec.fst.comp Primrec.snd
  have hv : Primrec fun a => foldT freeOp (u a) := primrec_foldT (op := fun _ => freeOp) primrec_freeOp hu
  have h1 : Primrec fun p : α × Tok × List (List ℕ × Bool) => freeOp p.2.1 (p.2.2.map Prod.fst) :=
    (primrec_freeOp (α := Unit)).comp ((Primrec.const ()).pair (ht.pair
      (list_map hl (Primrec.fst.comp Primrec.snd).to₂)))
  have h8 := nat_lt.comp (Primrec.const 8) (Primrec.fst.comp ht)
  have h := primrec_fold (op := fun a => freeForOp (x a) (foldT freeOp (u a)))
    (h1.pair (Primrec.ite (h8.and (p_mem (hx.comp Primrec.fst) h1).not) (Primrec.const true)
      (Primrec.ite (h8.and (p_mem (Primrec.snd.comp ht) (hv.comp Primrec.fst))) (Primrec.const false)
        (list_all hl (Primrec.snd.comp Primrec.snd).to₂)))) hf
  exact (Primrec.eq.comp (Primrec.snd.comp h) (Primrec.const true)).of_eq fun a => (fold_freeFor _ _ _).2
end

/-- A line `Γ ⊢ φ`, with a list `Γ`. -/
abbrev Line (m : ℕ) := List (Fm m) × Fm m

/-- An instruction: the number of a rule, two formulas, a variable and two terms for this rule. -/
abbrev Inst (m : ℕ) := ℕ × (Fm m × Fm m) × ℕ × (Tm m × Tm m)

/-- `φ` is true wherever the assumptions are. -/
def Correct (q : Line m) : Prop :=
  ∀ (M : Type) [Nonempty M] (S : Str (lang m) M) (a : ℕ → M),
    (∀ γ ∈ q.1, γ.Holds S a) → q.2.Holds S a

/-- The line number `i` from above on the pile; if there is none, the harmless line `⊥ ⊢ ⊥`. -/
def pick (s : List (Line m)) (i : ℕ) : Line m := s.getD i ([.bot], .bot)

noncomputable def without (φ : Fm m) (Γ : List (Fm m)) : List (Fm m) := Γ.filter (· ≠ φ)

open scoped Classical in
/-- The rules. Each takes its premises from the pile and puts its conclusion there. If a rule does not
fit, nothing happens. -/
noncomputable def rules : List (Inst m × List (Line m) → List (Line m)) := [
  -- assumption
  fun p => ([p.1.2.1.1], p.1.2.1.1) :: p.2,
  -- and
  fun p => ((pick p.2 1).1 ++ (pick p.2 0).1, (pick p.2 1).2.and (pick p.2 0).2) :: p.2.drop 2,
  fun p => if (pick p.2 0).2 = p.1.2.1.1.and p.1.2.1.2 then
    ((pick p.2 0).1, p.1.2.1.1) :: p.2.drop 1 else p.2,
  fun p => if (pick p.2 0).2 = p.1.2.1.1.and p.1.2.1.2 then
    ((pick p.2 0).1, p.1.2.1.2) :: p.2.drop 1 else p.2,
  -- or
  fun p => ((pick p.2 0).1, (pick p.2 0).2.or p.1.2.1.1) :: p.2.drop 1,
  fun p => ((pick p.2 0).1, p.1.2.1.1.or (pick p.2 0).2) :: p.2.drop 1,
  fun p => if (pick p.2 2).2 = p.1.2.1.1.or p.1.2.1.2 ∧ (pick p.2 1).2 = (pick p.2 0).2 then
    ((pick p.2 2).1 ++ (without p.1.2.1.1 (pick p.2 1).1 ++ without p.1.2.1.2 (pick p.2 0).1),
      (pick p.2 0).2) :: p.2.drop 3 else p.2,
  -- if
  fun p => (without p.1.2.1.1 (pick p.2 0).1, p.1.2.1.1.imp (pick p.2 0).2) :: p.2.drop 1,
  fun p => if (pick p.2 1).2 = (pick p.2 0).2.imp p.1.2.1.1 then
    ((pick p.2 1).1 ++ (pick p.2 0).1, p.1.2.1.1) :: p.2.drop 2 else p.2,
  -- contradiction
  fun p => if (pick p.2 0).2 = .bot then
    (without p.1.2.1.1.not (pick p.2 0).1, p.1.2.1.1) :: p.2.drop 1 else p.2,
  -- every
  fun p => if ∀ γ ∈ (pick p.2 0).1, p.1.2.2.1 ∉ γ.free then
    ((pick p.2 0).1, .all p.1.2.2.1 (pick p.2 0).2) :: p.2.drop 1 else p.2,
  fun p => if (pick p.2 0).2 = .all p.1.2.2.1 p.1.2.1.1 ∧ p.1.2.1.1.FreeFor p.1.2.2.1 p.1.2.2.2.1 then
    ((pick p.2 0).1, p.1.2.1.1.subst p.1.2.2.1 p.1.2.2.2.1) :: p.2.drop 1 else p.2,
  -- some
  fun p => if (pick p.2 0).2 = p.1.2.1.1.subst p.1.2.2.1 p.1.2.2.2.1 ∧
      p.1.2.1.1.FreeFor p.1.2.2.1 p.1.2.2.2.1 then
    ((pick p.2 0).1, .ex p.1.2.2.1 p.1.2.1.1) :: p.2.drop 1 else p.2,
  fun p => if (pick p.2 1).2 = .ex p.1.2.2.1 p.1.2.1.1 ∧ p.1.2.2.1 ∉ (pick p.2 0).2.free ∧
      ∀ γ ∈ without p.1.2.1.1 (pick p.2 0).1, p.1.2.2.1 ∉ γ.free then
    ((pick p.2 1).1 ++ without p.1.2.1.1 (pick p.2 0).1, (pick p.2 0).2) :: p.2.drop 2 else p.2,
  -- equality
  fun p => ([], .eq p.1.2.2.2.1 p.1.2.2.2.1) :: p.2,
  fun p => if (pick p.2 1).2 = .eq p.1.2.2.2.2 p.1.2.2.2.1 ∧
      (pick p.2 0).2 = p.1.2.1.1.subst p.1.2.2.1 p.1.2.2.2.2 ∧
      p.1.2.1.1.FreeFor p.1.2.2.1 p.1.2.2.2.2 ∧ p.1.2.1.1.FreeFor p.1.2.2.1 p.1.2.2.2.1 then
    ((pick p.2 1).1 ++ (pick p.2 0).1, p.1.2.1.1.subst p.1.2.2.1 p.1.2.2.2.1) :: p.2.drop 2 else p.2]

/-- Carry out an instruction, and a list of instructions. -/
noncomputable def infer (s : List (Line m)) (i : Inst m) : List (Line m) :=
  (rules.map fun r => r (i, s)).getD i.1 s
noncomputable def derive (w : List (Inst m)) (s : List (Line m)) : List (Line m) := w.foldl infer s

open scoped Classical in
theorem primrec_rules : ∀ r ∈ rules (m := m), Primrec r := by
  let X := Inst m × List (Line m)
  have i : Primrec fun p : X => p.1 := Primrec.fst
  have s : Primrec fun p : X => p.2 := Primrec.snd
  have φ : Primrec fun p : X => p.1.2.1.1 := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp i))
  have ψ : Primrec fun p : X => p.1.2.1.2 := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp i))
  have x : Primrec fun p : X => p.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp i))
  have t : Primrec fun p : X => p.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp i)))
  have u : Primrec fun p : X => p.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp i)))
  have q (n : ℕ) : Primrec fun p : X => pick p.2 n := (list_getD _).comp s (Primrec.const n)
  have q1 (n : ℕ) := Primrec.fst.comp (q n)
  have q2 (n : ℕ) := Primrec.snd.comp (q n)
  have d (n : ℕ) : Primrec fun p : X => p.2.drop n := list_drop.comp (Primrec.const n) s
  have wo {f : X → Fm m} {l : X → List (Fm m)} (hf : Primrec f) (hl : Primrec l) :
      Primrec fun p => without (f p) (l p) :=
    (PrimrecRel.listFilter (R := fun a b : Fm m => a ≠ b) (PrimrecPred.not Primrec.eq)).comp hl hf
  have nf {l : X → List (Fm m)} (hl : Primrec l) :
      PrimrecPred fun p : X => ∀ γ ∈ l p, p.1.2.2.1 ∉ γ.free :=
    (PrimrecRel.forall_mem_list (R := fun (γ : Fm m) (x : ℕ) => x ∉ γ.free)
      (p_free Primrec.snd Primrec.fst).not).comp hl x
  have ap {l k : X → List (Fm m)} (hl : Primrec l) (hk : Primrec k) := list_append.comp hl hk
  have mk {l : X → List (Fm m)} {f : X → Fm m} {r : X → List (Line m)} (hl : Primrec l)
      (hf : Primrec f) (hr : Primrec r) : Primrec fun p => (l p, f p) :: r p :=
    list_cons.comp (hl.pair hf) hr
  have eq {f g : X → Fm m} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun p => f p = g p :=
    Primrec.eq.comp hf hg
  have nt : Primrec fun p : X => p.1.2.1.1.not := p_imp φ (Primrec.const _)
  simp only [rules, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mk (list_cons.comp φ (Primrec.const [])) φ s
  · exact mk (ap (q1 1) (q1 0)) (p_and (q2 1) (q2 0)) (d 2)
  · exact Primrec.ite (eq (q2 0) (p_and φ ψ)) (mk (q1 0) φ (d 1)) s
  · exact Primrec.ite (eq (q2 0) (p_and φ ψ)) (mk (q1 0) ψ (d 1)) s
  · exact mk (q1 0) (p_or (q2 0) φ) (d 1)
  · exact mk (q1 0) (p_or φ (q2 0)) (d 1)
  · exact Primrec.ite ((eq (q2 2) (p_or φ ψ)).and (eq (q2 1) (q2 0)))
      (mk (ap (q1 2) (ap (wo φ (q1 1)) (wo ψ (q1 0)))) (q2 0) (d 3)) s
  · exact mk (wo φ (q1 0)) (p_imp φ (q2 0)) (d 1)
  · exact Primrec.ite (eq (q2 1) (p_imp (q2 0) φ)) (mk (ap (q1 1) (q1 0)) φ (d 2)) s
  · exact Primrec.ite (eq (q2 0) (Primrec.const _)) (mk (wo nt (q1 0)) φ (d 1)) s
  · exact Primrec.ite (nf (q1 0)) (mk (q1 0) (p_all x (q2 0)) (d 1)) s
  · exact Primrec.ite ((eq (q2 0) (p_all x φ)).and (p_freeFor x t φ))
      (mk (q1 0) (p_subst x t φ) (d 1)) s
  · exact Primrec.ite ((eq (q2 0) (p_subst x t φ)).and (p_freeFor x t φ))
      (mk (q1 0) (p_ex x φ) (d 1)) s
  · exact Primrec.ite ((eq (q2 1) (p_ex x φ)).and ((p_free x (q2 0)).not.and (nf (wo φ (q1 0)))))
      (mk (ap (q1 1) (wo φ (q1 0))) (q2 0) (d 2)) s
  · exact mk (Primrec.const []) (p_eq t t) s
  · exact Primrec.ite ((eq (q2 1) (p_eq u t)).and ((eq (q2 0) (p_subst x u φ)).and
      ((p_freeFor x u φ).and (p_freeFor x t φ)))) (mk (ap (q1 1) (q1 0)) (p_subst x t φ) (d 2)) s

theorem primrec_derive : Primrec fun w : List (Inst m) => derive w [] := by
  have h : ∀ l : List (Inst m × List (Line m) → List (Line m)), (∀ r ∈ l, Primrec r) →
      Primrec fun p : Inst m × List (Line m) => l.map fun r => r p := by
    intro l
    induction l with
    | nil => intro _; exact Primrec.const []
    | cons r l ih =>
      intro hl
      exact list_cons.comp (hl r (by simp)) (ih fun r hr => hl r (by simp [hr]))
  have hs : Primrec fun p : Inst m × List (Line m) => (rules.map fun r => r p).getD p.1.1 p.2 :=
    ((option_getD.comp (list_getElem?.comp (h _ primrec_rules) (Primrec.fst.comp Primrec.fst))
      Primrec.snd)).of_eq fun p => by simp [List.getD_eq_getElem?_getD]
  exact list_foldl Primrec.id (Primrec.const [])
    (hs.comp ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))).to₂

/-- The rules lead from correct lines to correct lines. -/
theorem correct_rules : ∀ r ∈ rules (m := m), ∀ (i : Inst m) (s : List (Line m)),
    (∀ q ∈ s, Correct q) → ∀ q ∈ r (i, s), Correct q := by
  have hp : ∀ {s : List (Line m)} (n : ℕ), (∀ q ∈ s, Correct q) → Correct (pick s n) := by
    intro s n hs
    by_cases h : n < s.length
    · rw [pick, List.getD_eq_getElem _ _ h]; exact hs _ (List.getElem_mem h)
    · rw [pick, List.getD_eq_default _ _ (by omega)]
      exact fun M _ S a h => h .bot (by simp)
  have hd : ∀ {s : List (Line m)} (n : ℕ) (q : Line m), (∀ q ∈ s, Correct q) → Correct q →
      ∀ q' ∈ q :: s.drop n, Correct q' := by
    intro s n q hs hq q' h
    rcases List.mem_cons.mp h with rfl | h
    exacts [hq, hs _ (List.mem_of_mem_drop h)]
  -- a removed assumption that is true may be put back
  have hw : ∀ {M : Type} {S : Str (lang m) M} {a : ℕ → M} {φ : Fm m} {Γ : List (Fm m)},
      φ.Holds S a → (∀ γ ∈ without φ Γ, γ.Holds S a) → ∀ γ ∈ Γ, γ.Holds S a := by
    intro M S a φ Γ h k γ hγ
    by_cases e : γ = φ
    · exact e ▸ h
    · exact k γ (List.mem_filter.mpr ⟨hγ, by simpa using e⟩)
  have hu : ∀ {M : Type} (S : Str (lang m) M) (a : ℕ → M) (φ : Fm m) {x : ℕ} (v : M), x ∉ φ.free →
      (φ.Holds S (Function.update a x v) ↔ φ.Holds S a) := fun S a φ x v hx =>
    Semantics.free_variables S φ fun y hy => Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _
  simp only [rules, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rintro ⟨-, ⟨φ, ψ⟩, x, t, u⟩ s hs <;>
    have h0 := hp 0 hs <;> have h1 := hp 1 hs <;> have h2 := hp 2 hs <;> (try dsimp only) <;>
    generalize pick s 0 = q0 at * <;> generalize pick s 1 = q1 at * <;>
    generalize pick s 2 = q2 at * <;> obtain ⟨Γ0, χ0⟩ := q0 <;> obtain ⟨Γ1, χ1⟩ := q1 <;>
    obtain ⟨Γ2, χ2⟩ := q2 <;> (try dsimp only) <;> try split_ifs with c <;> try exact hs
  · refine List.forall_mem_cons.mp (hd 0 _ hs fun M _ S a h => ?_)
    exact h φ (by simp)
  · refine List.forall_mem_cons.mp (hd 2 _ hs fun M _ S a h => ?_)
    exact ⟨h1 M S a fun γ k => h γ (by simp [k]),
      h0 M S a fun γ k => h γ (by simp [k])⟩
  · subst c; refine hd 1 _ hs fun M _ S a h => ?_
    exact (h0 M S a h).1
  · subst c; refine hd 1 _ hs fun M _ S a h => ?_
    exact (h0 M S a h).2
  · refine List.forall_mem_cons.mp (hd 1 _ hs fun M _ S a h => ?_)
    exact Or.inl (h0 M S a h)
  · refine List.forall_mem_cons.mp (hd 1 _ hs fun M _ S a h => ?_)
    exact Or.inr (h0 M S a h)
  · obtain ⟨rfl, rfl⟩ := c
    refine hd 3 _ hs fun M _ S a h => ?_
    rcases h2 M S a fun γ k => h γ (by simp [k]) with k | k
    · exact h1 M S a (hw k fun γ k => h γ (by simp [k]))
    · exact h0 M S a (hw k fun γ k => h γ (by simp [k]))
  · refine List.forall_mem_cons.mp (hd 1 _ hs fun M _ S a h => ?_)
    exact fun k => h0 M S a (hw k h)
  · subst c
    refine hd 2 _ hs fun M _ S a h => ?_
    exact h1 M S a (fun γ k => h γ (by simp [k]))
      (h0 M S a fun γ k => h γ (by simp [k]))
  · subst c
    refine hd 1 _ hs fun M _ S a h => by_contra fun k => ?_
    exact h0 M S a (hw (φ := φ.not) k h)
  · refine hd 1 _ hs fun M _ S a h => ?_
    exact fun v => h0 M S _ fun γ k => (hu S a γ v (c γ k)).2 (h γ k)
  · obtain ⟨rfl, c⟩ := c
    refine hd 1 _ hs fun M _ S a h => ?_
    exact (Semantics.substitution S φ x t c a).2 (h0 M S a h _)
  · obtain ⟨rfl, c⟩ := c
    refine hd 1 _ hs fun M _ S a h => ?_
    exact ⟨_, (Semantics.substitution S φ x t c a).1 (h0 M S a h)⟩
  · obtain ⟨rfl, c1, c2⟩ := c
    refine hd 2 _ hs fun M _ S a h => ?_
    obtain ⟨v, hv⟩ := h1 M S a fun γ k => h γ (by simp [k])
    exact (hu S a χ0 v c1).1 (h0 M S _ (hw hv fun γ k => (hu S a γ v (c2 γ k)).2 (h γ (by simp [k]))))
  · refine List.forall_mem_cons.mp (hd 0 _ hs fun M _ S a h => ?_)
    exact rfl
  · obtain ⟨rfl, rfl, c1, c2⟩ := c
    refine hd 2 _ hs fun M _ S a h => (Semantics.substitution S φ x t c2 a).2 ?_
    have e : u.value S a = t.value S a := h1 M S a fun γ k => h γ (by simp [k])
    rw [← e]
    exact (Semantics.substitution S φ x u c1 a).1 (h0 M S a fun γ k => h γ (by simp [k]))

theorem correct_derive (w : List (Inst m)) : ∀ s, (∀ q ∈ s, Correct q) → ∀ q ∈ derive w s, Correct q := by
  induction w with
  | nil => exact fun s h => h
  | cons i w ih =>
    intro s h
    refine ih _ ?_
    unfold infer
    by_cases k : i.1 < (rules (m := m)).length
    · rw [List.getD_eq_getElem _ _ (by simpa using k), List.getElem_map]
      exact correct_rules _ (List.getElem_mem _) i s h
    · rw [List.getD_eq_default _ _ (by simpa using k)]; exact h

/-- Every derivation can be written as a list of instructions. -/
theorem derive_of_derivable {Γ : Finset (Fm m)} {φ : Fm m} (h : Rules.Derivable Γ φ) :
    ∃ (w : List (Inst m)) (Δ : List (Fm m)), (∀ γ ∈ Δ, γ ∈ Γ) ∧ ∀ s, derive w s = (Δ, φ) :: s := by
  have app : ∀ (v w : List (Inst m)) s, derive (v ++ w) s = derive w (derive v s) :=
    fun _ _ _ => List.foldl_append ..
  have wo : ∀ {φ : Fm m} {Γ : Finset (Fm m)} {Δ : List (Fm m)}, (∀ γ ∈ Δ, γ ∈ insert φ Γ) →
      ∀ γ ∈ without φ Δ, γ ∈ Γ := by
    intro φ Γ Δ h γ hγ
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hγ
    exact (Finset.mem_insert.mp (h γ h1)).resolve_left (by simpa using h2)
  have t0 : Tm m := cst
  -- the last instruction, after one, two or three parts
  have one : ∀ (i : Inst m) {w Δ χ Δ' ψ}, (∀ s, derive w s = (Δ, χ) :: s) →
      (∀ s, infer ((Δ, χ) :: s) i = (Δ', ψ) :: s) → ∀ s, derive (w ++ [i]) s = (Δ', ψ) :: s := by
    intro i w Δ χ Δ' ψ h k s
    rw [app, h]; exact k s
  have two : ∀ (i : Inst m) {w v Δ χ Δ1 χ1 Δ' ψ}, (∀ s, derive w s = (Δ, χ) :: s) →
      (∀ s, derive v s = (Δ1, χ1) :: s) →
      (∀ s, infer ((Δ1, χ1) :: (Δ, χ) :: s) i = (Δ', ψ) :: s) →
      ∀ s, derive (w ++ (v ++ [i])) s = (Δ', ψ) :: s := by
    intro i w v Δ χ Δ1 χ1 Δ' ψ h h' k s
    rw [app, app, h, h']; exact k s
  have ap : ∀ {Γ : Finset (Fm m)} {Δ Δ' : List (Fm m)}, (∀ γ ∈ Δ, γ ∈ Γ) → (∀ γ ∈ Δ', γ ∈ Γ) →
      ∀ γ ∈ Δ ++ Δ', γ ∈ Γ := by
    intro Γ Δ Δ' h h' γ hγ
    exact (List.mem_append.mp hγ).elim (h γ) (h' γ)
  induction h with
  | @assumption Γ φ h =>
    exact ⟨[(0, (φ, φ), 0, (t0, t0))], [φ], by simpa using h, fun s => rfl⟩
  | @and_intro Γ φ ψ _ _ h k =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    obtain ⟨v, Δ', k1, k2⟩ := k
    exact ⟨_, Δ ++ Δ', ap h1 k1, two (1, (φ, φ), 0, (t0, t0)) h2 k2 fun s => rfl⟩
  | @and_left Γ φ ψ _ h =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    exact ⟨_, Δ, h1, one (2, (φ, ψ), 0, (t0, t0)) h2 fun s => ite_eq_left rfl⟩
  | @and_right Γ φ ψ _ h =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    exact ⟨_, Δ, h1, one (3, (φ, ψ), 0, (t0, t0)) h2 fun s => ite_eq_left rfl⟩
  | @or_left Γ φ ψ _ h =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    exact ⟨_, Δ, h1, one (4, (ψ, ψ), 0, (t0, t0)) h2 fun s => rfl⟩
  | @or_right Γ φ ψ _ h =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    exact ⟨_, Δ, h1, one (5, (ψ, ψ), 0, (t0, t0)) h2 fun s => rfl⟩
  | @cases Γ φ ψ χ _ _ _ h k l =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    obtain ⟨v, Δ', k1, k2⟩ := k
    obtain ⟨r, Δ'', l1, l2⟩ := l
    refine ⟨w ++ (v ++ (r ++ [(6, (φ, ψ), 0, (t0, t0))])),
      Δ ++ (without φ Δ' ++ without ψ Δ''), ap h1 (ap (wo k1) (wo l1)), fun s => ?_⟩
    rw [app, app, app, h2, k2, l2]
    exact ite_eq_left ⟨rfl, rfl⟩
  | @imp_intro Γ φ ψ _ h =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    exact ⟨_, without φ Δ, wo h1, one (7, (φ, φ), 0, (t0, t0)) h2 fun s => rfl⟩
  | @imp_elim Γ φ ψ _ _ h k =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    obtain ⟨v, Δ', k1, k2⟩ := k
    exact ⟨_, Δ ++ Δ', ap h1 k1, two (8, (ψ, ψ), 0, (t0, t0)) h2 k2 fun s => ite_eq_left rfl⟩
  | @contradiction Γ φ _ h =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    exact ⟨_, without φ.not Δ, wo h1, one (9, (φ, φ), 0, (t0, t0)) h2 fun s => ite_eq_left rfl⟩
  | @all_intro Γ φ x hx _ h =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    exact ⟨_, Δ, h1, one (10, (φ, φ), x, (t0, t0)) h2 fun s => ite_eq_left fun γ hγ => hx γ (h1 γ hγ)⟩
  | @all_elim Γ φ x t ht _ h =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    exact ⟨_, Δ, h1, one (11, (φ, φ), x, (t, t0)) h2 fun s => ite_eq_left ⟨rfl, ht⟩⟩
  | @ex_intro Γ φ x t ht _ h =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    exact ⟨_, Δ, h1, one (12, (φ, φ), x, (t, t0)) h2 fun s => ite_eq_left ⟨rfl, ht⟩⟩
  | @ex_elim Γ φ χ x hx hχ _ _ h k =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    obtain ⟨v, Δ', k1, k2⟩ := k
    exact ⟨_, Δ ++ without φ Δ', ap h1 (wo k1), two (13, (φ, φ), x, (t0, t0)) h2 k2 fun s =>
      ite_eq_left ⟨rfl, hχ, fun γ hγ => hx γ (wo k1 γ hγ)⟩⟩
  | @eq_refl Γ t => exact ⟨[(14, (.bot, .bot), 0, (t, t))], [], by simp, fun s => rfl⟩
  | @eq_elim Γ φ x s t hs ht _ _ h k =>
    obtain ⟨w, Δ, h1, h2⟩ := h
    obtain ⟨v, Δ', k1, k2⟩ := k
    exact ⟨_, Δ ++ Δ', ap h1 k1, two (15, (φ, φ), x, (t, s)) h2 k2 fun _ =>
      ite_eq_left ⟨rfl, rfl, hs, ht⟩⟩

theorem countable_lang : CountableLanguage (lang m) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · refine Function.Injective.countable (β := ℕ)
      (f := fun g : Fn m k => match g with | .c => 0 | .f i => i.val) ?_
    intro g h e
    cases g <;> cases h
    · rfl
    · exact congrArg Fn.f (Fin.ext e)
  · have : Subsingleton (Rel k) := ⟨fun a b => by cases a; cases b; rfl⟩
    exact inferInstanceAs (Countable (Rel k))

/-- A sentence is true in all structures exactly if some list of instructions derives it. -/
theorem valid_iff_derived (φ : Sentence m) :
    Valid φ.1 ↔ ∃ w : List (Inst m), (([], φ.1) : Line m) ∈ derive w [] := by
  constructor
  · intro h
    -- completeness
    have h1 : Derives (∅ : Set (Fm m)) φ.1 := (N8Truth.Completeness.completeness.{0, 0, 0}
      countable_lang ∅ (by simp [Sentences]) φ.1 φ.2).1.mpr fun M _ S _ => h M S
    obtain ⟨Γ, h2, h3⟩ := h1
    obtain ⟨w, Δ, h4, h5⟩ := derive_of_derivable h3
    have : Δ = [] := List.eq_nil_iff_forall_not_mem.mpr fun γ hγ => h2 (h4 γ hγ)
    exact ⟨w, by simp [h5, this]⟩
  · rintro ⟨w, hw⟩ M _ S a
    exact correct_derive w [] (by simp) _ hw M S a (by simp)

/-- A program can list the sentences that are true in all structures. -/
theorem list_valid : CanList fun φ : Sentence m => Valid φ.1 := by
  have h1 : Primrec fun p : Sentence m × List (Inst m) => p.1.1 :=
    (Primrec.subtypeVal (hp := primrec_isSentence)).comp Primrec.fst
  have h2 : Primrec fun p : Sentence m × List (Inst m) => (([], p.1.1) : Line m) :=
    (Primrec.const []).pair h1
  have h3 : Primrec fun p : Sentence m × List (Inst m) => derive p.2 [] :=
    primrec_derive.comp Primrec.snd
  exact canList_of_test (p_mem h2 h3) valid_iff_derived

/-! ### Step 1 -/

/-- The negation of a sentence. -/
def neg (φ : Sentence m) : Sentence m := ⟨φ.1.not, by
  have := φ.2; simp only [IsSentence] at this ⊢; simp [Formula.not, Formula.free, this]⟩

theorem primrec_neg : Primrec (neg (m := m)) :=
  (Primrec.subtypeVal_iff (hp := primrec_isSentence)).mp
    (p_imp (Primrec.subtypeVal (hp := primrec_isSentence)) (Primrec.const _))

/-- `φ` is true in all structures exactly if `¬φ` is not possible. -/
theorem valid_iff (φ : Sentence m) : Valid φ.1 ↔ ¬ Possible (neg φ).1 := by
  constructor
  · rintro h ⟨M, ⟨v⟩, S, hS⟩
    have : Nonempty M := ⟨v⟩
    exact hS (fun _ => v) (h M S _)
  · intro h M _ S a
    by_contra hn
    refine h ⟨M, inferInstance, S, fun b hb => hn ?_⟩
    exact (Semantics.free_variables S φ.1 fun x hx => by rw [φ.2] at hx; exact hx.elim).1 hb

/-- **Step 1.** The two searches meet. -/
theorem step_one (hm : ¬ ComputablePred fun φ : Sentence m => Valid φ.1) :
    ¬ CanList fun φ : Sentence m => Possible φ.1 := by
  rintro ⟨g, hg, hg'⟩
  obtain ⟨f, hf, hf'⟩ := list_valid (m := m)
  apply hm
  have ex : ∀ φ : Sentence m, ∃ n, f n = some φ ∨ g n = some (neg φ) := by
    intro φ
    by_cases h : Valid φ.1
    · obtain ⟨n, hn⟩ := (hf' φ).1 h
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := (hg' (neg φ)).1 (not_not.mp fun k => h ((valid_iff φ).2 k))
      exact ⟨n, Or.inr hn⟩
  classical
  have e1 : Computable fun p : Sentence m × ℕ => decide (f p.2 = some p.1) :=
    (Primrec.eq (α := Option (Sentence m))).decide.to_comp.comp (hf.comp Computable.snd)
      (Computable.option_some.comp Computable.fst)
  have e2 : Computable fun p : Sentence m × ℕ => decide (g p.2 = some (neg p.1)) :=
    (Primrec.eq (α := Option (Sentence m))).decide.to_comp.comp (hg.comp Computable.snd)
      (Computable.option_some.comp (primrec_neg.to_comp.comp Computable.fst))
  have hP : ComputablePred fun p : Sentence m × ℕ => f p.2 = some p.1 ∨ g p.2 = some (neg p.1) :=
    ⟨inferInstance, (Primrec.or.to_comp.comp e1 e2).of_eq fun p => by simp⟩
  have hs := Computable.find (P := fun (φ : Sentence m) n => f n = some φ ∨ g n = some (neg φ)) hP ex
  refine ⟨Classical.decPred _, (e1.comp (Computable.id.pair hs)).of_eq fun φ => ?_⟩
  refine decide_eq_decide.mpr ⟨fun h => (hf' φ).2 ⟨_, h⟩, fun h => ?_⟩
  exact (Nat.find_spec (ex φ)).resolve_right fun k =>
    (valid_iff φ).1 h ((hg' _).2 ⟨_, k⟩)

/-- x.logic.self.has-a-model.solution. For the language of `logic.self.church` (`m` is such that no
algorithm decides which sentences are true in all structures): (a) no program can list the possible
sentences; (b) a program can list the finitely possible ones; (c) so some possible sentence is not
finitely possible. In the language with one relation symbol only, the sentence `endless` of the
answer is an example, since it is true for `<` on `ℕ` and each structure in which it is true is
infinite. -/
theorem has_a_model :
    (∃ m : ℕ, (¬ ComputablePred fun φ : Sentence m => Valid φ.1) ∧
      (¬ CanList fun φ : Sentence m => Possible φ.1) ∧
      (CanList fun φ : Sentence m => FinPossible φ.1) ∧
      ∃ φ : Sentence m, Possible φ.1 ∧ ¬ FinPossible φ.1) ∧
    IsSentence endless ∧ Possible endless ∧ ¬ FinPossible endless ∧
    ∀ (M : Type) [Nonempty M] (S : Str oneRel M), True' S endless → Infinite M := by
  refine ⟨?_, endless_sentence, endless_possible, endless_not_finPossible,
    fun M _ S hS => endless_infinite S hS⟩
  obtain ⟨m, hm⟩ := church
  refine ⟨m, hm, step_one hm, list_finPossible, ?_⟩
  -- Step 3: otherwise (b) would give a list of the possible sentences
  by_contra! all
  refine step_one hm ?_
  obtain ⟨f, hf, h⟩ := list_finPossible (m := m)
  refine ⟨f, hf, fun φ => Iff.trans ⟨all φ, ?_⟩ (h φ)⟩
  rintro ⟨M, hM, _, S, hS⟩
  exact ⟨M, hM, S, hS⟩

end Arche.Lessons.Next.N8Self.HasAModel
