import Arche.Lessons.Next.N8Self.CaseByCase
import Arche.Lessons.Next.N8Self.SmallNumbers
import Arche.Lessons.Undecidable.Inseparable

/-!
# A question that the theory leaves open

Rosser's theorem, with the clock `C` of the numbering `φ`, for every set `T` of sentences that contains
the axioms of `PA`, has a list of its theorems, and does not prove `0 = S0`.
-/

noncomputable section
namespace Arche.Lessons.Next.N8Self.Undecided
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
open Arche.Lessons.Undecidable.Inseparable
open Arche.Lessons.Next.N8Self.CaseByCase
open Arche.Lessons.Next.N8Self.SmallNumbers (lt Lt sat_lt below compare)

attribute [local irreducible] rec2 nd hd tl neg srt sbt logS

variable {C : Sym 3} {T : Fm Empty 0 → Prop}

/-- The sentence `ρ(e)`: `∃t (C(e, e, t) = 1 ∧ ∀s (s < t → C(e, e, s) ≠ 2))`. -/
def rho (C : Sym 3) (e : ℕ) : Fm Empty 0 :=
  .ex (.and (.eq (a3 C (.num e) (.num e) (x_ 0)) (.num 1))
    (.all (.imp (lt (x_ 1) (x_ 0)) (.ne (a3 C (.num e) (.num e) (x_ 1)) (.num 2)))))

lemma holds_rho (C : Sym 3) (e : ℕ) (I : Mod) : I.Holds (rho C e) ↔
    ∃ t, I.fn C ![I.num e, I.num e, t] = I.num 1 ∧
      ∀ s, Lt s t → I.fn C ![I.num e, I.num e, s] ≠ I.num 2 := by
  simp only [Interp.Holds, rho, Interp.Sat, I.sat_imp, sat_lt, tm_a3, tm_num]
  exact Iff.rfl

/-- The number of `ρ(e)` can be computed from `e`. -/
lemma rho_computable (C : Sym 3) : Computable fun e => numb (rho C e) := by
  let c (i : ℕ) : Tm (Empty ⊕ Fin 2) := a3 nod (.num 3) (a3 nod (.num 3)
    (a3 nod (.num 3) (.num (node 2 (symN C) 0)) (a1 numS (x_ 0))) (a1 numS (x_ 0)))
    (.num (node 1 i 0))
  let s : Sym 2 := lam (a3 nod (.num 9) (a3 nod (.num 6)
    (a3 nod (.num 4) (c 0) (.num (tmN (.num 1 : Tm (Empty ⊕ Fin 1)))))
    (a3 nod (.num 8) (a2 impS (.num (numb (lt (x_ 1) (x_ 0) : Fm Empty 2)))
      (a3 nod (.num 5) (c 1) (.num (tmN (.num 2 : Tm (Empty ⊕ Fin 2)))))) .zero)) .zero)
  have hn : ∀ n e, numS.ev ![e] = tmN (.num e : Tm (Empty ⊕ Fin n)) := fun n e => by
    have := numS_num (I := N) n e
    rwa [N_num, N_num] at this
  refine ((ev2 s).to_comp.comp .id (.const 0)).of_eq fun e => ?_
  change _ = node 9 (node 6 (numb (.eq (a3 C (.num e) (.num e) (x_ 0)) (.num 1) : Fm Empty 1))
    (node 8 (numb (.imp (lt (x_ 1) (x_ 0)) (.ne (a3 C (.num e) (.num e) (x_ 1)) (.num 2)) :
      Fm Empty 2)) 0)) 0
  rw [numb_imp]
  simp only [s, c, id, ev_lam, ev_a3, ev_a2, ev_a1, ev_nod, ev_impS, Tm.ev_num, ev_x, ev_z,
    Matrix.cons_val_zero]
  congr 2
  · rw [hn 1]; rfl
  · rw [hn 2]; rfl

/-- A computable substitution keeps lists. -/
lemma listed_comp {S : ℕ → Prop} (h : Listed S) {f : ℕ → ℕ} (hf : Computable f) :
    Listed fun x => S (f x) := by
  obtain ⟨g, hg, H⟩ := searchDomain h
  exact domainIff.2 ⟨fun x => g (f x), hg.comp hf, fun x => H (f x)⟩

/-- `T` proves no sentence together with its negation. -/
lemma not_both (pa : ∀ E, IsAxiom E → T E) (con : ¬ Proves T bot) {A : Fm Empty 0}
    (h : Proves T A) (h' : Proves T A.neg) : False :=
  con ((proves_iff pa _).1.2 (((proves_iff pa _).1.1 h).explode ((proves_iff pa _).1.1 h') _))

/-- Step 1: if `T` decides each sentence, then the set of all `e` for which `T` proves `ρ(e)` is
decidable. -/
lemma step1 (pa : ∀ E, IsAxiom E → T E) (list : CanList T) (con : ¬ Proves T bot)
    (all : ∀ A, Proves T A ∨ Proves T A.neg) : ComputablePred fun e => Proves T (rho C e) := by
  have ng : Computable fun e => numb (rho C e).neg :=
    ((ev1 neg).to_comp.comp (rho_computable C)).of_eq fun e => by rw [ev_neg, ng_numb]
  have l1 := listed_comp list (rho_computable C)
  have l2 := listed_comp list ng
  simp only [num_iff] at l1 l2
  refine both.2 ⟨l1, ?_⟩
  convert l2 using 2 with e
  exact ⟨(all _).resolve_left, fun h h' => not_both pa con h' h⟩

/-- In a model of `PA` the clock shows at the numerals what it shows in `ℕ`. -/
lemma clock_num (I : Mod) (e t : ℕ) :
    I.fn C ![I.num e, I.num e, I.num t] = I.num (C.ev ![e, e, t]) :=
  (holds_shows C e t _ I).1 ((pa_iff _).1 (pa_shows rfl) I)

/-- Step 2: if the program `e` answers `0` to its own number, `PA` proves `ρ(e)`. -/
lemma step2 (hC : Clock C) {e : ℕ} (h : 0 ∈ φ e e) : PA (rho C e) := by
  obtain ⟨n, hn⟩ := hC.late e e 0 h
  have never : ∀ s, C.ev ![e, e, s] ≠ 2 := fun s hs =>
    Nat.zero_ne_one (Part.mem_unique h (hC.sound e e s 1 hs))
  refine (pa_iff _).2 fun I => (holds_rho C e I).2 ⟨I.num n, ?_, fun s hs => ?_⟩
  · rw [clock_num, hn n le_rfl]
  · -- a number smaller than `n` is one of `0, …, n - 1`
    obtain ⟨i, -, rfl⟩ := below n s hs
    rw [clock_num]; exact fun k => never i (num_inj k)

/-- Step 3: if the program `e` answers `1` to its own number, `PA` proves `¬ρ(e)`. -/
lemma step3 (hC : Clock C) {e : ℕ} (h : 1 ∈ φ e e) : PA (rho C e).neg := by
  obtain ⟨n, hn⟩ := hC.late e e 1 h
  have never : ∀ t, C.ev ![e, e, t] ≠ 1 := fun t ht =>
    Nat.zero_ne_one (Part.mem_unique (hC.sound e e t 0 ht) h)
  refine (pa_iff _).2 fun I => (I.sat_neg _ _).2 fun r => ?_
  obtain ⟨t, ht, hs⟩ := (holds_rho C e I).1 r
  -- such a `t` is not a numeral
  have no : ∀ i, t ≠ I.num i := by
    rintro i rfl
    rw [clock_num] at ht; exact never i (num_inj ht)
  rcases compare n t with k | k | k
  · obtain ⟨i, -, k⟩ := below n t k
    exact no i k
  · exact no n k
  · -- every other `t` is larger than `n`, and is excluded by `s = n`
    exact hs _ k (by rw [clock_num, hn n le_rfl])

/-- `logic.self.undecided.proof`. Let `T` be a set of sentences that contains the axioms of `PA`, let
a program list the sentences that `T` proves, and let `T` not prove `0 = S0`. Then there is a sentence
`A` such that `T` proves neither `A` nor `¬A`. -/
theorem undecided (T : Fm Empty 0 → Prop) (pa : ∀ E, IsAxiom E → T E) (list : CanList T)
    (con : ¬ Proves T bot) : ∃ A, ¬ Proves T A ∧ ¬ Proves T A.neg := by
  by_contra! H
  have all : ∀ A, Proves T A ∨ Proves T A.neg := fun A => or_iff_not_imp_left.2 (H A)
  obtain ⟨C, hC⟩ := exists_clock
  -- Step 4: the set of all `e` for which `T` proves `ρ(e)` would separate the inseparable sets
  refine inseparable.2.2.2 ⟨{e | Proves T (rho C e)}, step1 pa list con all, fun e h => ?_,
    Set.disjoint_left.2 fun e h h' => ?_⟩
  · exact proves_of_pa pa (step2 hC h)
  · exact not_both pa con h' (proves_of_pa pa (step3 hC h))

end Arche.Lessons.Next.N8Self.Undecided
