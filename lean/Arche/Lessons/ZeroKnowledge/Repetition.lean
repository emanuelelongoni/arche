import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Repeated conversations (logic.interactive.repetition)

A conversation of a verifier with a prover about one fixed word, `t` conversations one after the
other, and the two parts of the statement. The random choices are drawn from any discrete
distribution; the prover is an arbitrary function of the messages so far.

`fix_the_past` is the argument of the proof for any sequence of rounds in which the chances of the
next round depend on the past. The protocols of the other files use it too.
-/

namespace Arche.Lessons.ZeroKnowledge.Repetition

open scoped ENNReal

variable {Ω S : Type*}

/-! ### Independent random choices -/

/-- The probability of the event `A`. -/
noncomputable def prob (μ : PMF Ω) (A : Ω → Prop) : ℝ≥0∞ := μ.toOuterMeasure {w | A w}

/-- `t` independent draws from `μ`, in their order. -/
noncomputable def draws (μ : PMF Ω) : ℕ → PMF (List Ω)
  | 0 => PMF.pure []
  | t + 1 => (draws μ t).bind fun past => μ.map fun w => past ++ [w]

lemma prob_eq_one {μ : PMF Ω} {A : Ω → Prop} : prob μ A = 1 ↔ ∀ w ∈ μ.support, A w :=
  μ.toOuterMeasure_apply_eq_one_iff _

lemma prob_le_one (μ : PMF Ω) (A : Ω → Prop) : prob μ A ≤ 1 := by
  rw [prob, PMF.toOuterMeasure_apply, ← μ.tsum_coe]
  exact tsum_le_tsum fun w => Set.indicator_le_self _ _ w

lemma prob_bind {Ω' : Type*} (μ : PMF Ω) (f : Ω → PMF Ω') (A : Ω' → Prop) :
    prob (μ.bind f) A = ∑' w, μ w * prob (f w) A := PMF.toOuterMeasure_bind_apply _ _ _

lemma prob_map {Ω' : Type*} (μ : PMF Ω) (f : Ω → Ω') (A : Ω' → Prop) :
    prob (μ.map f) A = prob μ fun w => A (f w) := PMF.toOuterMeasure_map_apply _ _ _

open Classical in
lemma prob_eq_tsum (μ : PMF Ω) (A : Ω → Prop) : prob μ A = ∑' w, if A w then μ w else 0 := by
  rw [prob, PMF.toOuterMeasure_apply]
  exact tsum_congr fun w => by simp [Set.indicator_apply]

/-! ### Rounds that depend on the past -/

/-- All rounds are accepted. `step s w` is the state (all that has been said) after a round that
began in the state `s` and had the random choices `w`, and `acc s w` says that this round is
accepted. -/
def AllAccepted (step : S → Ω → S) (acc : S → Ω → Prop) : S → List Ω → Prop
  | _, [] => True
  | s, w :: ws => acc s w ∧ AllAccepted step acc (step s w) ws

lemma allAccepted_append (step : S → Ω → S) (acc : S → Ω → Prop) (s : S) (ws : List Ω) (w : Ω) :
    AllAccepted step acc s (ws ++ [w]) ↔
      AllAccepted step acc s ws ∧ acc (ws.foldl step s) w := by
  induction ws generalizing s with
  | nil => simp [AllAccepted]
  | cons v ws ih => simp [AllAccepted, ih, and_assoc]

open Classical in
/-- The probability that `i + 1` rounds are accepted: fix the choices of the first `i` rounds, such
that these are accepted; the choices of the next round are independent of them. -/
lemma prob_succ (μ : PMF Ω) (step : S → Ω → S) (acc : S → Ω → Prop) (s : S) (i : ℕ) :
    prob (draws μ (i + 1)) (AllAccepted step acc s) =
      ∑' past, draws μ i past *
        if AllAccepted step acc s past then prob μ (acc (past.foldl step s)) else 0 := by
  rw [draws, prob_bind]
  refine tsum_congr fun past => ?_
  rw [prob_map]
  congr 1
  split_ifs with h
  · simp only [allAccepted_append, h, true_and]
  · simp only [allAccepted_append, h, false_and]
    simp [prob]

/-- **Fix the past.** If in each state the next round is accepted with probability at most `ε`,
then `t` rounds are accepted with probability at most `ε ^ t`. -/
theorem fix_the_past (μ : PMF Ω) (step : S → Ω → S) (acc : S → Ω → Prop) {ε : ℝ≥0∞}
    (h : ∀ s, prob μ (acc s) ≤ ε) (s : S) (t : ℕ) :
    prob (draws μ t) (AllAccepted step acc s) ≤ ε ^ t := by
  classical
  induction t with
  | zero => simpa using prob_le_one _ _
  | succ i ih =>
    calc prob (draws μ (i + 1)) (AllAccepted step acc s)
        = _ := prob_succ μ step acc s i
      _ ≤ ∑' past, (if AllAccepted step acc s past then draws μ i past else 0) * ε := by
          refine tsum_le_tsum fun past => ?_
          split_ifs
          · gcongr; exact h _
          · simp
      _ = prob (draws μ i) (AllAccepted step acc s) * ε := by
          rw [ENNReal.tsum_mul_right, prob_eq_tsum]
      _ ≤ ε ^ i * ε := by gcongr
      _ = ε ^ (i + 1) := (pow_succ _ _).symm

/-- If the probability is exactly `ε` in each state, then it is `ε ^ t` for `t` rounds. -/
theorem fix_the_past_eq (μ : PMF Ω) (step : S → Ω → S) (acc : S → Ω → Prop) {ε : ℝ≥0∞}
    (h : ∀ s, prob μ (acc s) = ε) (s : S) (t : ℕ) :
    prob (draws μ t) (AllAccepted step acc s) = ε ^ t := by
  classical
  induction t with
  | zero =>
    rw [pow_zero, prob_eq_one]
    intro ws hws
    simp only [draws, PMF.support_pure, Set.mem_singleton_iff] at hws
    subst hws; trivial
  | succ i ih =>
    rw [prob_succ, pow_succ, ← ih, prob_eq_tsum, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun past => by split_ifs <;> simp [h]

/-! ### Conversations -/

/-- A verifier for one word `x`, which is fixed and known to both sides. `Ω` contains his random
choices, `M` his messages and `A` the answers. From his choices and the answers received so far he
computes his next message, or he ends the conversation and accepts or rejects. After at most
`length` answers he has ended it, whatever the answers are. -/
structure Verifier (Ω M A : Type*) where
  next : Ω → List A → M ⊕ Bool
  length : ℕ
  ends : ∀ w (as : List A), as.length = length → ∃ j ≤ length, (next w (as.take j)).isRight

/-- What has been said in one conversation: the messages of the verifier with the answers. -/
abbrev Transcript (M A : Type*) := List (M × A)

/-- A prover for one conversation: an arbitrary function of all that has been said and of the
message that he has to answer. -/
abbrev Prover (M A : Type*) := Transcript M A → M → A

variable {M A : Type*}

/-- The rest of the conversation after `h`, with at most `k` further answers: all that is said, and
whether the verifier accepts. -/
def talk (V : Verifier Ω M A) (P : Prover M A) (w : Ω) : ℕ → Transcript M A → Transcript M A × Bool
  | k, h => match V.next w (h.map Prod.snd), k with
    | .inr verdict, _ => (h, verdict)
    | .inl m, k + 1 => talk V P w k (h ++ [(m, P h m)])
    | .inl _, 0 => (h, false)

/-- The whole conversation. -/
def conversation (V : Verifier Ω M A) (P : Prover M A) (w : Ω) : Transcript M A × Bool :=
  talk V P w V.length []

/-- The verifier accepts. -/
def Accepts (V : Verifier Ω M A) (P : Prover M A) (w : Ω) : Prop := (conversation V P w).2 = true

/-- A prover for several conversations one after the other. He may use all messages of the earlier
conversations. -/
abbrev LongProver (M A : Type*) := List (Transcript M A) → Prover M A

/-- The transcripts of the earlier conversations and of the next one. -/
def nextTranscripts (V : Verifier Ω M A) (Q : LongProver M A) (past : List (Transcript M A))
    (w : Ω) : List (Transcript M A) := past ++ [(conversation V (Q past) w).1]

/-- All conversations with the random choices `ws` are accepted. -/
def AcceptsAll (V : Verifier Ω M A) (Q : LongProver M A) (ws : List Ω) : Prop :=
  AllAccepted (nextTranscripts V Q) (fun past => Accepts V (Q past)) [] ws

/-- Step 1 of logic.interactive.repetition.proof: use the given prover in each conversation. -/
theorem part_a (μ : PMF Ω) (V : Verifier Ω M A) (t : ℕ)
    (h : ∃ P : Prover M A, prob μ (Accepts V P) = 1) :
    ∃ Q : LongProver M A, prob (draws μ t) (AcceptsAll V Q) = 1 := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun _ => P, ?_⟩
  rw [← one_pow t]
  exact fix_the_past_eq μ _ _ (fun _ => hP) _ t

/-- Step 2 of logic.interactive.repetition.proof: when the past is fixed, the prover in the next
conversation is one of the provers for a single conversation. -/
theorem part_b (μ : PMF Ω) (V : Verifier Ω M A) {ε : ℝ≥0∞}
    (h : ∀ P : Prover M A, prob μ (Accepts V P) ≤ ε) (t : ℕ) (Q : LongProver M A) :
    prob (draws μ t) (AcceptsAll V Q) ≤ ε ^ t :=
  fix_the_past μ _ _ (fun past => h (Q past)) _ t

/-- logic.interactive.repetition.proof: both parts. -/
theorem repetition (μ : PMF Ω) (V : Verifier Ω M A) (t : ℕ) :
    ((∃ P : Prover M A, prob μ (Accepts V P) = 1) →
      ∃ Q : LongProver M A, prob (draws μ t) (AcceptsAll V Q) = 1) ∧
    ∀ ε : ℝ≥0∞, (∀ P : Prover M A, prob μ (Accepts V P) ≤ ε) →
      ∀ Q : LongProver M A, prob (draws μ t) (AcceptsAll V Q) ≤ ε ^ t :=
  ⟨part_a μ V t, fun _ h => part_b μ V h t⟩

end Arche.Lessons.ZeroKnowledge.Repetition
