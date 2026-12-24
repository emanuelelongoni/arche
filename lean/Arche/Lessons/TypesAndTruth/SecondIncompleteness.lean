import Arche.Lessons.TypesAndTruth.Computations
import Arche.Lessons.Modal.Loeb

/-!
# Arithmetic checks its own computations

Steps 4 and 5 of `logic.diagonal.second-incompleteness.proof` and the theorem.
-/

noncomputable section
namespace Arche.Lessons.TypesAndTruth.SecondIncompleteness
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.TypesAndTruth.FixedPoint
open Arche.Lessons.TypesAndTruth.Proofs
open Arche.Lessons.TypesAndTruth.Computations
open Arche.Lessons.Modal

attribute [local irreducible] rec2 nd hd tl neg sbt logS thS
variable {n : ℕ} {I : Mod} {T : Fm Empty 0 → Prop} {t : Sym 1}

/-- `□A` is the sentence `∃p th(p) = ⌜A⌝`. -/
def box (t : Sym 1) (A : Fm Empty 0) : Fm Empty 0 := .ex (.eq (a1 (th t) (x_ 0)) (.num (numb A)))
/-- The sentence `0 = S0` -/
def bot : Fm Empty 0 := .eq .zero (.succ .zero)
/-- The sentence `¬□(0 = S0)` -/
def Con (t : Sym 1) : Fm Empty 0 := (box t bot).neg

lemma holds_box (A : Fm Empty 0) : I.Holds (box t A) ↔ Pr I t (I.num (numb A)) := by
  simp only [Interp.Holds, box, Interp.Sat, tm_a1, tm_num]
  exact Iff.rfl

lemma holds_bot : ¬ I.Holds bot := by
  intro h
  simp only [Interp.Holds, bot, Interp.Sat, tm_S, tm_z] at h
  exact Mod.S_ne _ h.symm

lemma holds_imp (J : Interp) (A B : Fm Empty 0) :
    J.Holds (.imp A B) ↔ (J.Holds A → J.Holds B) := J.sat_imp A B _

/-! ### Step 4: the third condition -/

lemma tmI_num (ρ : ℕ → I.M) : ∀ a : ℕ,
    tmI I ρ (.num a : Tm (Empty ⊕ Fin n)) = I.fn numS ![I.num a]
  | 0 => by rw [num0, numS_z, tmN_zero, num_node, num0, num_symN]; rfl
  | a + 1 => by
    rw [Mod.num, numS_S, ← tmI_num ρ a]; simp only [num_node, num0, num_symN]; rfl

lemma third (hT : Theory T t) (A : Fm Empty 0) (h : I.Holds (box t A)) :
    I.Holds (box t (box t A)) := by
  rw [holds_box] at h ⊢
  obtain ⟨p, hp⟩ := h
  -- the sentence `th(p) = y` for the numerals of `p` and `y` is provable
  have h1 : comp I t (th t) ![p] (I.num (numb A)) := hp ▸ computations hT (th t) ![p]
  -- the formula `th(z) = ⌜A⌝ → ∃p th(p) = ⌜A⌝`
  let L : Fm Empty 1 := .eq (a1 (th t) (x_ 0)) (.num (numb A))
  let R : Fm Empty 1 := .ex (.eq (a1 (th t) (x_ 1)) (.num (numb A)))
  have h2 : Pr I t (fmI I (ins I (fun _ => p) 1) (.imp L R)) := by
    refine Pr.close 1 _ (fun _ => p) (Pr.intro hT (complete hT.pa fun J _ => ?_))
    rw [J.holds_close]
    intro v
    rw [J.sat_imp]
    intro hL
    refine ⟨v 0, ?_⟩
    simp only [L, Interp.Sat, tm_a1, tm_num] at hL ⊢
    rw [show J.tm (snoc (J.env v) (v 0)) (x_ 1) = v 0 from snoc_last (n := 1) _ _]
    exact hL
  rw [fmI_imp] at h2
  have h3 : fmI I (ins I (fun _ => p) 1) L = eqT I (args (nodI I) (I.num 3)
      (nodI I (I.num 2) (I.num (symN (th t))) I.z) 1 fun i => I.fn numS ![![p] i])
      (I.fn numS ![I.num (numb A)]) := by
    rw [num_symN]
    refine congrArg₂ (fun u v => nodI I (I.num 4) u v) ?_ (tmI_num _ _)
    refine congrArg (fun u => args (nodI I) (I.num 3) _ 1 u) ?_
    funext i; fin_cases i; rfl
  have h4 : fmI I (ins I (fun _ => p) 1) R = I.num (numb (box t A)) := by
    rw [num_code' (fun _ => p)]
    refine congrArg (fun u => nodI I (I.num 9) u I.z) ?_
    refine congrArg₂ (fun u v => nodI I (I.num 4) u v) ?_
      ((tmI_num _ _).trans (tmI_num _ _).symm)
    refine congrArg (fun u => args (nodI I) (I.num 3) _ 1 u) ?_
    funext i; fin_cases i; rfl
  rw [h3, h4] at h2
  exact h2.mp h1

/-! ### Step 5: the theorems of Löb and Gödel -/

/-- The three conditions for a formula `P(x)`, where `P(⌜A⌝)` is written for `□A`. -/
structure Conditions (T : Fm Empty 0 → Prop) (P : Fm Empty 0 → Fm Empty 0) : Prop where
  one : ∀ A, Proves T A → PA (P A)
  two : ∀ A B, PA (.imp (P (.imp A B)) (.imp (P A) (P B)))
  three : ∀ A, PA (.imp (P A) (P (P A)))

/-- The language of arithmetic, as a set of sentences with `0 = S0` for `⊥`. -/
def X (P : Fm Empty 0 → Fm Empty 0) : Loeb.Sentences (Fm Empty 0) := ⟨bot, .imp, P⟩

lemma holds_put (P) (s : ℕ → Fm Empty 0) : ∀ f : Loeb.P,
    I.Holds ((X P).put s f) ↔ f.val fun i => I.Holds (s i)
  | .var _ => Iff.rfl
  | .bot => iff_false_intro holds_bot
  | .imp a b => (holds_imp _ _ _).trans (imp_congr (holds_put P s a) (holds_put P s b))

lemma proves_of_pa (pa : ∀ E, IsAxiom E → T E) {A : Fm Empty 0} (h : PA A) : Proves T A :=
  (proves_iff pa A).2.2 fun J _ => (pa_iff A).1 h J

lemma abstract (pa : ∀ E, IsAxiom E → T E) {P : Fm Empty 0 → Fm Empty 0} (B : Fm Empty 1)
    (hB : ∀ (I : Mod) A, I.Holds (P A) ↔ I.Holds (B.at_ (.num (numb A)))) (h : Conditions T P) :
    (∀ A, Proves T (.imp (P A) A) → Proves T A) ∧ (¬ Proves T bot → ¬ Proves T (P bot).neg) := by
  have K : Loeb.Theorems (X P) {A | Proves T A} :=
    { taut := fun f hf s => proves_of_pa pa ((pa_iff _).2 fun I => (holds_put P s f).2 (hf _))
      mp := fun {a b} ha hb => (proves_iff pa b).2.2 fun J hJ =>
        (holds_imp _ _ _).1 ((proves_iff pa _).2.1 hb J hJ) ((proves_iff pa _).2.1 ha J hJ)
      nec := fun ha => proves_of_pa pa (h.one _ ha)
      dist := fun a b => proves_of_pa pa (h.two a b)
      four := fun a => proves_of_pa pa (h.three a) }
  -- the sentence that belongs to the formula `Pr(x) → A`
  have D : Loeb.Diagonal (X P) {A | Proves T A} := by
    intro A
    let C : Fm Empty 1 := .imp B (A.sub wk)
    refine ⟨G C, proves_of_pa pa ((pa_iff _).2 fun I => ?_)⟩
    have g := (holds_iff _ _ _).1 ((pa_iff _).1 (part_b C) I)
    have e : I.Holds (C.at_ (.num (numb (G C)))) ↔ (I.Holds (P (G C)) → I.Holds A) := by
      rw [hB, Interp.Holds, I.sat_at, I.sat_imp, Interp.Holds, I.sat_at, I.sat_sub]
      refine imp_congr Iff.rfl (iff_of_eq (congrArg (fun e => I.Sat e A) ?_))
      exact I.env_none _
    have hi : ∀ a b, I.Holds ((X P).imp a b) ↔ (I.Holds a → I.Holds b) := holds_imp _
    have h0 : ¬ I.Holds (X P).bot := holds_bot
    simp only [Loeb.Sentences.iff, Loeb.Sentences.and, Loeb.Sentences.neg, hi]
    rw [e] at g
    change I.Holds (G C) ↔ (I.Holds ((X P).box (G C)) → I.Holds A) at g
    tauto
  obtain ⟨h1, -, h3⟩ := Loeb.loeb K D
  refine ⟨h1, fun c k => h3 c ?_⟩
  refine (proves_iff pa _).2.2 fun J hJ => (holds_imp _ _ _).2 fun h' => ?_
  exact absurd h' ((J.sat_neg _ _).1 ((proves_iff pa _).2.1 k J hJ))

/-! ### The other sentence that expresses consistency -/

/-- `□'A`: there is a proof `p` of `A` such that no proof `q ≤ p` proves `0 = S0`.
Here `q ≤ p` is written `q - p = 0`, and `sub (p, q)` is the symbol for `q - p`. -/
def box' (t : Sym 1) (A : Fm Empty 0) : Fm Empty 0 :=
  .ex (.and (.eq (a1 (th t) (x_ 0)) (.num (numb A)))
    (.all (.imp (.eq (a2 sub (x_ 0) (x_ 1)) .zero) (.ne (a1 (th t) (x_ 1)) (.num (numb bot))))))

lemma holds_box' (A : Fm Empty 0) : I.Holds (box' t A) ↔ ∃ p, I.fn (th t) ![p] = I.num (numb A) ∧
    ∀ q, I.fn sub ![p, q] = I.z → I.fn (th t) ![q] ≠ I.num (numb bot) := by
  simp only [Interp.Holds, box', Interp.Sat, tm_a1, tm_num, I.sat_imp, tm_a2, tm_z]
  exact Iff.rfl

/-- The condition on `q` in `□'` says `q ≤ p`. -/
lemma guard_iff (p q : ℕ) : sub.ev ![p, q] = 0 ↔ q ≤ p := by
  rw [Recognise.ev_sub]; exact Nat.sub_eq_zero_iff_le

example : sub.ev ![2, 1] = 0 := (guard_iff 2 1).2 (by decide)
example : sub.ev ![1, 2] ≠ 0 := fun h => absurd ((guard_iff 1 2).1 h) (by decide)

/-- The meaning of `□'A` in the standard numbers: there is `p` with `th(p) = ⌜A⌝` such that
`th(q) ≠ ⌜0 = S0⌝` for all `q ≤ p`. -/
theorem standard_box' (A : Fm Empty 0) : N.Holds (box' t A) ↔
    ∃ p, (th t).ev ![p] = numb A ∧ ∀ q ≤ p, (th t).ev ![q] ≠ numb bot := by
  rw [holds_box', N_num, N_num]
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun q =>
    imp_congr_left (guard_iff p q)

/-- `logic.diagonal.second-incompleteness.proof`: let `T` contain the axioms of `PA`, and let the
primitive recursive function `t` decide from the number of a sentence whether it belongs to `T`.
Then `th` enumerates exactly the numbers of the provable sentences, (a), (b) and (c) hold, and the
remark on the sentence `□'` holds. For the meaning of `□'` in the standard numbers see
`standard_box'`. -/
theorem secondIncompleteness (hT : Theory T t) :
    ((∀ p, ∃ A, Proves T A ∧ (th t).ev ![p] = numb A) ∧
      ∀ A, Proves T A ↔ ∃ p, (th t).ev ![p] = numb A) ∧
    ((∀ A, Proves T A → PA (box t A)) ∧
      (∀ A B, PA (.imp (box t (.imp A B)) (.imp (box t A) (box t B)))) ∧
      ∀ A, PA (.imp (box t A) (box t (box t A)))) ∧
    (∀ A, Proves T (.imp (box t A) A) → Proves T A) ∧
    (¬ Proves T bot → ¬ Proves T (Con t)) ∧
    (¬ Proves T bot → (∀ A, Proves T A ↔ N.Holds (box' t A)) ∧ PA (box' t bot).neg ∧
      ¬ Conditions T (box' t)) := by
  have pf : ∀ A, Proves T A ↔ Hil {B | T B} A := fun A => (proves_iff hT.pa A).1
  have en : ∀ A, Proves T A ↔ ∃ p, (th t).ev ![p] = numb A := by
    refine fun A => ⟨fun h => th_complete hT ((pf A).1 h), fun ⟨p, hp⟩ => ?_⟩
    obtain ⟨B, hB, e⟩ := th_sound hT p
    rw [← numb_inj (e.symm.trans hp)]; exact (pf B).2 hB
  have c : Conditions T (box t) :=
    { one := fun A h => (pa_iff _).2 fun I => (holds_box A).2 (Pr.intro hT ((pf A).1 h))
      two := fun A B => (pa_iff _).2 fun I => (holds_imp _ _ _).2 fun h =>
        (holds_imp _ _ _).2 fun h' => by
          rw [holds_box] at h h' ⊢; rw [num_imp] at h; exact h.mp h'
      three := fun A => (pa_iff _).2 fun I => (holds_imp _ _ _).2 (third hT A) }
  obtain ⟨b, g⟩ := abstract hT.pa (.ex (.eq (a1 (th t) (x_ 1)) (x_ 0)))
    (fun I A => by
      rw [holds_box, Interp.Holds, I.sat_at]
      simp only [Interp.Sat, tm_a1, tm_num]; exact Iff.rfl) c
  refine ⟨⟨fun p => ?_, en⟩, ⟨c.one, c.two, c.three⟩, b, g, fun con => ?_⟩
  · obtain ⟨A, h, e⟩ := th_sound hT p; exact ⟨A, (pf A).2 h, e⟩
  have r : PA (box' t bot).neg := (pa_iff _).2 fun I => (I.sat_neg _ _).2 fun h => by
    obtain ⟨p, h1, h2⟩ := (holds_box' bot).1 h
    exact h2 p (sub_self p) h1
  refine ⟨fun A => ?_, r, fun c' => ?_⟩
  · rw [en, holds_box']
    refine exists_congr fun p => ⟨fun h => ⟨?_, fun q _ hq => con ((en bot).2 ⟨q, ?_⟩)⟩, fun h => ?_⟩
    · rw [N_num]; exact h
    · rw [N_num] at hq; exact hq
    · have := h.1; rw [N_num] at this; exact this
  · refine (abstract hT.pa (.ex (.and (.eq (a1 (th t) (x_ 1)) (x_ 0)) (.all (.imp
      (.eq (a2 sub (x_ 1) (x_ 2)) .zero) (.ne (a1 (th t) (x_ 2)) (.num (numb bot)))))))
      (fun I A => ?_) c').2 con (proves_of_pa hT.pa r)
    rw [holds_box', Interp.Holds, I.sat_at]
    simp only [Interp.Sat, tm_a1, tm_num, I.sat_imp, tm_a2, tm_z]; exact Iff.rfl

end Arche.Lessons.TypesAndTruth.SecondIncompleteness
