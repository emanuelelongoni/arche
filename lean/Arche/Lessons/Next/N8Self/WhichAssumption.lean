import Arche.Lessons.Next.N8Self.Undecided

/-!
# Four theories that decide everything, or seem to

Which assumption of Rosser's theorem (`Undecided.undecided`) fails for four sets of sentences.
-/

noncomputable section
namespace Arche.Lessons.Next.N8Self.WhichAssumption
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Recognise
open Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.TypesAndTruth.SecondIncompleteness
open Arche.Lessons.Undecidable.Listable
open Arche.Lessons.Next.N8Self.CaseByCase
open Arche.Lessons.Next.N8Self.Undecided (undecided)

variable {T : Fm Empty 0 → Prop} {n : ℕ}

/-- `T` proves `A` or `¬A` for each sentence `A`. -/
def Decides (T : Fm Empty 0 → Prop) : Prop := ∀ A, Proves T A ∨ Proves T A.neg
/-- `T` contains the axioms of `PA`. -/
def Contains (T : Fm Empty 0 → Prop) : Prop := ∀ E, IsAxiom E → T E

lemma of_mem {A : Fm Empty 0} (h : T A) : Proves T A := Hil.proves (.mem h)

/-! ### Parts (a) and (e): the true sentences -/

/-- The set of all sentences that are true in `ℕ`. -/
def True_ (A : Fm Empty 0) : Prop := N.Holds A

/-- What follows from true sentences is true. -/
lemma proves_true (A : Fm Empty 0) : Proves True_ A ↔ True_ A :=
  ⟨fun h => h.sound N.toInterp fun _ h => h, of_mem⟩

lemma part_a : Contains True_ ∧ Decides True_ ∧ ¬ Proves True_ bot ∧ ¬ CanList True_ := by
  have pa : Contains True_ := N.pa
  have dec : Decides True_ := fun A => by
    rw [proves_true, proves_true]
    exact (em (N.Holds A)).imp_right (N.sat_neg _ _).2
  have con : ¬ Proves True_ bot := fun h => holds_bot ((proves_true _).1 h)
  refine ⟨pa, dec, con, fun list => ?_⟩
  obtain ⟨A, h, h'⟩ := undecided _ pa list con
  exact (dec A).elim h h'

lemma part_e : ¬ Listed (Num True_) := fun h => part_a.2.2.2 (by
  have : Proves True_ = True_ := funext fun A => propext (proves_true A)
  rwa [CanList, this])

/-! ### Theories with one more axiom -/

/-- A program can list what follows from `PA` and one more axiom. -/
lemma canList_with (A : Fm Empty 0) : CanList (with_ IsAxiom A) := by
  have e : Num (with_ IsAxiom A) = fun c => AxN c ∨ c = numb A := by
    funext c
    refine propext ⟨?_, ?_⟩
    · rintro ⟨B, rfl, h | rfl⟩
      · exact .inl ⟨B, rfl, h⟩
      · exact .inr rfl
    · rintro (⟨B, rfl, h⟩ | rfl)
      · exact ⟨B, rfl, .inl h⟩
      · exact ⟨A, rfl, .inr rfl⟩
  refine canList (fun _ h => .inl h) (e ▸ listed_or listed_ax (both.1 ?_).1)
  exact ⟨fun c => inferInstance, (Primrec.eq (α := ℕ)).decide.to_comp.comp .id (.const _)⟩

/-- Part (b): from the contradiction `0 = S0` every sentence follows. -/
lemma part_b : Contains (with_ IsAxiom bot) ∧ (∀ A, Proves (with_ IsAxiom bot) A) ∧
    CanList (with_ IsAxiom bot) :=
  ⟨fun _ h => .inl h, fun A => (proves_iff (fun _ h => .inl h) A).2.2 fun _ hI =>
    absurd (hI bot (.inr rfl)) holds_bot, canList_with _⟩

/-! ### Part (c): the axiom `∀x ∀y x = y` -/

/-- The sentence `∀x ∀y x = y`. -/
def one : Fm Empty 0 := .all (.all (.eq (x_ 0) (x_ 1)))
/-- The set with the only axiom `∀x ∀y x = y`. -/
def One (A : Fm Empty 0) : Prop := A = one

/-- A structure in which the axiom is true has exactly one element. -/
lemma holds_one (I : Interp) : I.Holds one ↔ ∀ a b : I.M, a = b := Iff.rfl

/-- Two structures with one element agree on all formulas: the function symbols have the only
possible meaning. -/
lemma agree {I J : Interp} (hI : ∀ a b : I.M, a = b) (hJ : ∀ a b : J.M, a = b) {P : Type}
    (A : Fm P n) : ∀ (e : P ⊕ Fin n → I.M) (e' : P ⊕ Fin n → J.M), I.Sat e A ↔ J.Sat e' A := by
  have a0 : I.M := I.fn .zero Fin.elim0
  have b0 : J.M := J.fn .zero Fin.elim0
  induction A with
  | eq s t => exact fun e e' => iff_of_true (hI _ _) (hJ _ _)
  | ne s t => exact fun e e' => iff_of_false (fun h => h (hI _ _)) fun h => h (hJ _ _)
  | and A B ia ib => exact fun e e' => and_congr (ia e e') (ib e e')
  | or A B ia ib => exact fun e e' => or_congr (ia e e') (ib e e')
  | all A ih => exact fun e e' => ⟨fun h b => (ih _ _).1 (h a0), fun h a => (ih _ _).2 (h b0)⟩
  | ex A ih => exact fun e e' => ⟨fun ⟨a, h⟩ => ⟨b0, (ih _ _).1 h⟩, fun ⟨b, h⟩ => ⟨a0, (ih _ _).2 h⟩⟩

/-- The structure with one element. -/
def pt : Interp := ⟨Unit, fun _ _ => ()⟩

/-- Every equation has a proof from the axiom. -/
lemma equation {Γ : Set (Fm ℕ 0)} (h : (emb one).neg ∈ Γ) (s t : Tm (ℕ ⊕ Fin 0))
    (h' : .eq s t ∈ Γ) : LK Γ := by
  have e : (emb one).neg = .ex (.ex (.ne (x_ 0) (x_ 1))) := rfl
  rw [e] at h
  refine ex_mem h s (ex_mem (A := .ne (s.bind wk) (x_ 1)) (.inl rfl) t ?_)
  have e' : (Fm.ne (s.bind wk) (x_ 1) : Fm ℕ 1).at_ t = .ne s t := by
    have : (s.bind wk).bind (snoc Tm.var t) = s := by
      rw [Tm.bind_bind]
      conv_rhs => rw [← Tm.bind_var s]
      congr 1; funext x; rcases x with x | x
      · rfl
      · exact x.elim0
    exact congrArg (Fm.ne · t) this
  rw [e']
  exact .ax (.inr (.inr h')) (.inl rfl)

/-- Completeness for this theory: a sentence that is true in the structure with one element has a
proof. The proof is built along the sentence. -/
lemma complete_one : ∀ (r : ℕ) (A : Fm ℕ 0), A.rank = r → ∀ {Γ : Set (Fm ℕ 0)}, Γ.Finite →
    (emb one).neg ∈ Γ → A ∈ Γ → pt.Sat (fun _ => ()) A → LK Γ := by
  intro r
  induction r using Nat.strong_induction_on with | _ r ih =>
  intro A hr Γ f h h' sat
  have at' : ∀ (B : Fm ℕ 1) t, pt.Sat (fun _ => ()) (B.at_ t) ↔ pt.Sat (fun _ => ()) B :=
    fun B t => (pt.sat_at B t _).trans (agree (fun _ _ => rfl) (fun _ _ => rfl) B _ _)
  have ig : ∀ (B : Fm ℕ 1) e, pt.Sat e B ↔ pt.Sat (fun _ => ()) B :=
    fun B e => agree (fun _ _ => rfl) (fun _ _ => rfl) B _ _
  cases A with
  | eq s t => exact equation h s t h'
  | ne s t => exact absurd rfl sat
  | and A B =>
    simp only [Fm.rank] at hr
    exact and_mem h' (ih _ (by omega) A rfl (f.insert _) (.inr h) (.inl rfl) sat.1)
      (ih _ (by omega) B rfl (f.insert _) (.inr h) (.inl rfl) sat.2)
  | or A B =>
    simp only [Fm.rank] at hr
    refine or_mem h' ?_
    rcases sat with sat | sat
    · exact ih _ (by omega) A rfl ((f.insert _).insert _) (.inr (.inr h)) (.inl rfl) sat
    · exact ih _ (by omega) B rfl ((f.insert _).insert _) (.inr (.inr h)) (.inr (.inl rfl)) sat
  | all A =>
    simp only [Fm.rank] at hr
    exact all_mem h' f fun c => ih _ (by omega) (A.at_ (par c)) (A.rank_sub _) (f.insert _) (.inr h)
      (.inl rfl) ((at' A _).2 ((ig A _).1 (sat ())))
  | ex A =>
    simp only [Fm.rank] at hr
    obtain ⟨a, sat⟩ := sat
    exact ex_mem h' (par 0) (ih _ (by omega) (A.at_ (par 0)) (A.rank_sub _) (f.insert _) (.inr h)
      (.inl rfl) ((at' A _).2 ((ig A _).1 sat)))

/-- The theory proves exactly the sentences that are true in the structures with one element. -/
lemma proves_one (A : Fm Empty 0) : Proves One A ↔ pt.Holds A := by
  refine ⟨fun h => h.sound pt ?_, fun h => ⟨{one}, by simp, by simp [One], ?_⟩⟩
  · rintro _ rfl; exact (holds_one pt).2 fun _ _ => rfl
  · refine complete_one _ (emb A) rfl (by simp) (by simp) (by simp) ?_
    exact (pt.holds_emb A _).2 h

/-- The axiom `∀x S x ≠ 0` of `PA`. -/
def succNe : Fm Empty 0 := Fm.close 1 (.ne (x_ 0).succ .zero)

lemma part_c : (∀ I J : Interp, I.Holds one → J.Holds one → ∀ A, I.Holds A ↔ J.Holds A) ∧
    Decides One ∧ IsAxiom succNe ∧ ¬ Proves One succNe ∧ ¬ Contains One ∧ Proves One bot := by
  have ax : IsAxiom succNe := ⟨_, _, .succ_ne, rfl⟩
  have no : ¬ Proves One succNe := fun h => (proves_one _).1 h () rfl
  refine ⟨fun I J hI hJ A => agree ((holds_one I).1 hI) ((holds_one J).1 hJ) A _ _, fun A => ?_,
    ax, no, fun h => no (of_mem (h _ ax)), (proves_one _).2 rfl⟩
  rw [proves_one, proves_one]
  exact (em (pt.Holds A)).imp_right (pt.sat_neg _ _).2

/-! ### Part (d): the false axiom `¬ν(v)` -/

lemma part_d {C : Sym 3} {v : ℕ} (hv : Case C IsAxiom v) :
    let D := with_ IsAxiom (nu C v).neg
    Contains D ∧ CanList D ∧ ¬ Proves D bot ∧ (∃ A, ¬ Proves D A ∧ ¬ Proves D A.neg) ∧
      ¬ Decides D ∧ ¬ N.Holds (nu C v).neg := by
  intro D
  have pa : Contains D := fun _ h => .inl h
  -- if `0 = S0` followed, `PA` would prove `ν(v)`
  have con : ¬ Proves D bot := fun c => hv.whole ((pa_iff _).2 fun I => by
    by_contra n
    refine holds_bot (I := I) (c.sound I.toInterp ?_)
    rintro B (hB | rfl)
    · exact I.pa B hB
    · exact (I.sat_neg _ _).2 n)
  have list : CanList D := canList_with _
  obtain ⟨A, h, h'⟩ := undecided D pa list con
  exact ⟨pa, list, con, ⟨A, h, h'⟩, fun d => (d A).elim h h',
    fun f => (N.sat_neg _ _).1 f hv.isTrue⟩

/-- `x.logic.self.which-assumption.solution`.
(a) The true sentences decide each sentence. They contain the axioms of `PA` and do not prove
`0 = S0`, and no program can list what they prove.
(b) `PA` with `0 = S0` proves every sentence, also `0 = S0`. The other two assumptions hold.
(c) The same sentences are true in all structures in which `∀x ∀y x = y` is true. The theory with
this only axiom decides each sentence. It does not prove the axiom `∀x S x ≠ 0` of `PA`, and so does
not contain the axioms of `PA`. It also proves `0 = S0`, which the solution does not mention.
(d) For each `v` that belongs to `PA` as in `logic.self.case-by-case`, and there is one, `PA` with
`¬ν(v)` satisfies all three assumptions, so that some sentence stays open. The axiom `¬ν(v)` is false.
(e) No program can list the sentences that are true in `ℕ`. -/
theorem which_assumption :
    (Contains True_ ∧ Decides True_ ∧ ¬ Proves True_ bot ∧ ¬ CanList True_) ∧
    (Contains (with_ IsAxiom bot) ∧ Decides (with_ IsAxiom bot) ∧ Proves (with_ IsAxiom bot) bot ∧
      CanList (with_ IsAxiom bot)) ∧
    ((∀ I J : Interp, I.Holds one → J.Holds one → ∀ A, I.Holds A ↔ J.Holds A) ∧
      Decides One ∧ IsAxiom succNe ∧ ¬ Proves One succNe ∧ ¬ Contains One ∧ Proves One bot) ∧
    ((∃ C : Sym 3, Clock C) ∧ ∀ C : Sym 3, Clock C → (∃ v, Case C IsAxiom v) ∧
      ∀ v, Case C IsAxiom v → let D := with_ IsAxiom (nu C v).neg
        Contains D ∧ CanList D ∧ ¬ Proves D bot ∧ (∃ A, ¬ Proves D A ∧ ¬ Proves D A.neg) ∧
          ¬ Decides D ∧ ¬ N.Holds (nu C v).neg) ∧
    ¬ Listed (Num fun A => N.Holds A) :=
  ⟨part_a, ⟨part_b.1, fun A => .inl (part_b.2.1 A), part_b.2.1 _, part_b.2.2⟩, part_c,
    ⟨exists_clock, fun _ hC => ⟨exists_case hC (fun _ h => h) canList_pa
      fun h => holds_bot (h.sound N.toInterp N.pa), fun _ hv => part_d hv⟩⟩, part_e⟩

end Arche.Lessons.Next.N8Self.WhichAssumption
