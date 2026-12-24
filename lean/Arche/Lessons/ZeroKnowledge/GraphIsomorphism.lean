import Arche.Lessons.ZeroKnowledge.Shared

/-!
# The proof for isomorphic graphs (logic.interactive.graph-isomorphism)

Completeness, soundness and perfect zero knowledge of the protocol with `t` rounds. The verifier
`V*` in part (c) is an arbitrary function of the two graphs, of a word `z` known in advance, of his
random choices and of what he has received. His question is any number; everything other than `1` is
treated like `0`. The simulator repeats an attempt until the guessed question is the question of
`V*`, and its number of attempts is counted. Steps of a machine are not formalised.
-/

namespace Arche.Lessons.ZeroKnowledge.GraphIsomorphism

open scoped ENNReal
open Repetition Shared

variable {n : ℕ}

lemma card_only {α : Type*} [Fintype α] (a : α) (p : Prop) [DecidablePred fun x : α => x = a ∧ p] :
    (Finset.univ.filter fun x : α => x = a ∧ p).card = open Classical in if p then 1 else 0 := by
  split_ifs with h
  · exact Finset.card_eq_one.mpr ⟨a, by ext; simp [h]⟩
  · exact Finset.card_eq_zero.mpr (by ext; simp [h])

/-- Step (iii) for the prover: `σ` for `b = 0`, and `σ φ⁻¹` for `b = 1`. -/
def answer (φ σ : Perm n) (b : Bool) : Perm n := if b then σ * φ⁻¹ else σ

/-! ### Step 1: true claims -/

lemma answer_right {φ : Perm n} {G₀ G₁ : Graph n} (h : shuffle φ G₀ = G₁) (σ : Perm n) (b : Bool) :
    shuffle (answer φ σ b) (side G₀ G₁ b) = shuffle σ G₀ := by
  cases b
  · rfl
  · simp only [answer, side, ite_true]
    rw [shuffle_mul, shuffle_inv h]

/-- Part (a): in each round the verifier chooses `b` and the prover `σ`, all uniformly and
independently, and all `t` rounds are accepted with certainty. -/
theorem part_a {φ : Perm n} {G₀ G₁ : Graph n} (h : shuffle φ G₀ = G₁) (t : ℕ) :
    prob (draws (uniform (Bool × Perm n)) t) (AllAccepted (fun _ _ => ())
      (fun _ c => shuffle (answer φ c.2 c.1) (side G₀ G₁ c.1) = shuffle c.2 G₀) ()) = 1 := by
  rw [← one_pow t]
  exact fix_the_past_eq _ _ _ (fun _ => prob_eq_one.mpr fun c _ => answer_right h c.2 c.1) _ t

/-! ### Step 2: false claims -/

/-- What is said in one round: the first message of the prover, the question, the answer. A message
of the prover that is not a graph, or not a permutation, is `none`. -/
abbrev Round (n : ℕ) := Option (Graph n) × Bool × Option (Perm n)

/-- An arbitrary prover. Both messages may depend on all earlier rounds, the second one also on the
question. (He knows his first message, as it is a function of the earlier rounds.) -/
structure Prover (n : ℕ) where
  first : List (Round n) → Option (Graph n)
  second : List (Round n) → Bool → Option (Perm n)

/-- The round in which the verifier chooses `b`. -/
def Prover.play (P : Prover n) (past : List (Round n)) (b : Bool) : List (Round n) :=
  past ++ [(P.first past, b, P.second past b)]

/-- The verifier accepts if he has received a graph `H` and a permutation `τ` with `τ(G_b) = H`. -/
def Good (G₀ G₁ : Graph n) (P : Prover n) (past : List (Round n)) (b : Bool) : Prop :=
  ∃ H τ, P.first past = some H ∧ P.second past b = some τ ∧ shuffle τ (side G₀ G₁ b) = H

lemma one_round {G₀ G₁ : Graph n} (h : ¬ Isomorphic G₀ G₁) (P : Prover n)
    (past : List (Round n)) : prob (uniform Bool) (Good G₀ G₁ P past) ≤ 2⁻¹ := by
  classical
  -- For at least one value of `b` there is no answer that is accepted.
  have bad : ∃ b, ¬ Good G₀ G₁ P past b := by
    by_contra! k
    obtain ⟨H, τ, hH, -, e⟩ := k false
    obtain ⟨H', τ', hH', -, e'⟩ := k true
    obtain rfl : H = H' := Option.some.inj (hH.symm.trans hH')
    exact h (Isomorphic.trans ⟨τ, e⟩ (Isomorphic.symm ⟨τ', e'⟩))
  obtain ⟨b, hb⟩ := bad
  rw [uniform_prob]
  have : (Finset.univ.filter (Good G₀ G₁ P past)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun c hc d hd => ?_
    have hc' : c ≠ b := by rintro rfl; exact hb (Finset.mem_filter.mp hc).2
    have hd' : d ≠ b := by rintro rfl; exact hb (Finset.mem_filter.mp hd).2
    revert hc' hd'; cases b <;> cases c <;> cases d <;> simp
  calc _ ≤ (1 : ℝ≥0∞) * (Fintype.card Bool : ℝ≥0∞)⁻¹ := by gcongr; exact_mod_cast this
    _ = 2⁻¹ := by simp

/-- Part (b): the bound of logic.interactive.repetition for `t` rounds. -/
theorem part_b {G₀ G₁ : Graph n} (h : ¬ Isomorphic G₀ G₁) (P : Prover n) (t : ℕ) :
    prob (draws (uniform Bool) t) (AllAccepted P.play (Good G₀ G₁ P) []) ≤ 2⁻¹ ^ t :=
  fix_the_past _ _ _ (one_round h P) _ t

/-! ### Step 3: what is seen in one round -/

/-- A message other than `0` and `1` is treated like `0`. -/
def read (q : ℕ) : Bool := decide (q = 1)

/-- One round with the prover, seen by a verifier who asks `q H` after he has received `H`. -/
noncomputable def realRound (G₀ : Graph n) (φ : Perm n) (q : Graph n → ℕ) :
    PMF (Graph n × Perm n) :=
  (uniform (Perm n)).map fun σ => (shuffle σ G₀, answer φ σ (read (q (shuffle σ G₀))))

/-- `H` has the distribution of `σ(G₀)`. -/
lemma realRound_fst (G₀ : Graph n) (φ : Perm n) (q : Graph n → ℕ) :
    (realRound G₀ φ q).map Prod.fst = (uniform (Perm n)).map fun σ => shuffle σ G₀ := by
  rw [realRound, PMF.map_comp]; rfl

open Classical in
/-- For a given `H` all permutations `τ` with `τ(G_b) = H` have the same probability, and no other
answer occurs. For `b = 1` the bijection is `σ ↦ σ φ⁻¹`. -/
lemma realRound_apply {φ : Perm n} {G₀ G₁ : Graph n} (h : shuffle φ G₀ = G₁) (q : Graph n → ℕ)
    (H : Graph n) (τ : Perm n) : realRound G₀ φ q (H, τ) =
      if shuffle τ (side G₀ G₁ (read (q H))) = H then (Fintype.card (Perm n) : ℝ≥0∞)⁻¹ else 0 := by
  rw [realRound, uniform_map]
  have key (σ : Perm n) : (shuffle σ G₀, answer φ σ (read (q (shuffle σ G₀)))) = (H, τ) ↔
      σ = (if read (q H) then τ * φ else τ) ∧ shuffle τ (side G₀ G₁ (read (q H))) = H := by
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨e, e'⟩
      rw [e] at e'
      subst e'
      refine ⟨?_, by rw [answer_right h, e]⟩
      cases read (q H) <;> simp [answer]
    · rintro ⟨e, e'⟩
      have : τ = answer φ σ (read (q H)) := by
        rw [e]; cases read (q H) <;> simp [answer]
      rw [this, answer_right h] at e'
      exact ⟨e', by rw [e', ← this]⟩
  simp only [key, card_only]
  split_ifs <;> simp

/-! ### Step 4: the simulator for one round -/

/-- One attempt: choose `b'` and `τ`, compute `H = τ(G_{b'})` and the question of `V*` after `H`.
If it is `b'`, write down `H` and `τ`; otherwise forget the attempt. -/
noncomputable def attempt (G₀ G₁ : Graph n) (q : Graph n → ℕ) : PMF (Option (Graph n × Perm n)) :=
  (uniform (Bool × Perm n)).map fun c =>
    if read (q (shuffle c.2 (side G₀ G₁ c.1))) = c.1 then
      some (shuffle c.2 (side G₀ G₁ c.1), c.2) else none

open Classical in
lemma attempt_apply (G₀ G₁ : Graph n) (q : Graph n → ℕ) (H : Graph n) (τ : Perm n) :
    attempt G₀ G₁ q (some (H, τ)) = if shuffle τ (side G₀ G₁ (read (q H))) = H then
      2⁻¹ * (Fintype.card (Perm n) : ℝ≥0∞)⁻¹ else 0 := by
  rw [attempt, uniform_map]
  have key (c : Bool × Perm n) : (if read (q (shuffle c.2 (side G₀ G₁ c.1))) = c.1 then
      some (shuffle c.2 (side G₀ G₁ c.1), c.2) else none) = some (H, τ) ↔
      c = (read (q H), τ) ∧ shuffle τ (side G₀ G₁ (read (q H))) = H := by
    obtain ⟨b, σ⟩ := c
    constructor
    · intro e
      split_ifs at e with c
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨e, rfl⟩ := e
      simp only [e] at c
      exact ⟨by rw [c], by rw [c, e]⟩
    · rintro ⟨e, e'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [e', ite_true]
  simp only [key, card_only]
  have two : ((Fintype.card (Bool × Perm n) : ℕ) : ℝ≥0∞)⁻¹ =
      2⁻¹ * (Fintype.card (Perm n) : ℝ≥0∞)⁻¹ := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
      ENNReal.mul_inv (.inl (by simp)) (.inl (by simp))]
    rfl
  rw [two]
  split_ifs <;> simp

/-- `H` and `b'` are independent: for each `H` the probability that `H` is computed and the guess is
right is half of the probability that the prover sends `H`. -/
lemma right_guess {G₀ G₁ : Graph n} (h : Isomorphic G₀ G₁) (q : Graph n → ℕ) (H : Graph n) :
    ∑' τ, attempt G₀ G₁ q (some (H, τ)) =
      2⁻¹ * (uniform (Perm n)).map (fun σ => shuffle σ G₀) H := by
  classical
  obtain ⟨φ, rfl⟩ := h
  -- For both values of `b'` the graph `H` has the same distribution.
  have same (b : Bool) : copies (side G₀ (shuffle φ G₀) b) H = copies G₀ H := by
    cases b
    · rfl
    · exact copies_shuffle φ G₀ H
  rw [uniform_map, tsum_fintype]
  simp only [attempt_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have := same (read (q H))
  unfold copies at this
  rw [this]; ring

/-- An attempt fails with probability `1/2`. -/
lemma attempt_none {G₀ G₁ : Graph n} (h : Isomorphic G₀ G₁) (q : Graph n → ℕ) :
    attempt G₀ G₁ q none = 2⁻¹ := by
  have s := sum_some (attempt G₀ G₁ q)
  rw [tsum_prod'] at s
  simp only [right_guess h] at s
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] at s
  have e : attempt G₀ G₁ q none = 1 - (1 - attempt G₀ G₁ q none) :=
    (ENNReal.sub_sub_cancel (by simp) (PMF.coe_le_one _ _)).symm
  rw [e, ← s, ENNReal.one_sub_inv_two]

noncomputable instance : Inhabited (Graph n × Perm n) := ⟨(⊥, 1)⟩

lemma half_ne_one : (2⁻¹ : ℝ≥0∞) ≠ 1 := by simp

/-- What the simulator writes down for one round has the distribution of Step 3. -/
lemma loop_real {φ : Perm n} {G₀ G₁ : Graph n} (h : shuffle φ G₀ = G₁) (q : Graph n → ℕ) :
    (loop (attempt G₀ G₁ q)).map Prod.snd = realRound G₀ φ q := by
  classical
  have e := attempt_none ⟨φ, h⟩ q
  ext ⟨H, τ⟩
  rw [loop_result (by rw [e]; exact half_ne_one), realRound_apply h, attempt_apply, e,
    ENNReal.one_sub_inv_two]
  split_ifs
  · rw [ENNReal.div_eq_inv_mul, ← mul_assoc, inv_inv, ENNReal.mul_inv_cancel (by simp) (by simp),
      one_mul]
  · simp

/-- Two attempts on average. -/
lemma loop_two {G₀ G₁ : Graph n} (h : Isomorphic G₀ G₁) (q : Graph n → ℕ) :
    expected (loop (attempt G₀ G₁ q)) (fun y => y.1) = 2 := by
  have e := attempt_none h q
  rw [loop_attempts (by rw [e]; exact half_ne_one), e, ENNReal.one_sub_inv_two, inv_inv]

/-! ### Step 5: all rounds -/

/-- A verifier `V*` who need not follow the rules. `R` contains his random choices, `Z` the words he
may know from the beginning. -/
structure Cheater (n : ℕ) (R Z : Type*) where
  /-- the distribution of his random choices -/
  coins : Graph n × Graph n → Z → PMF R
  /-- his question, computed from the two graphs, `z`, his random choices, the graphs and
  permutations received in the earlier rounds, and the new graph `H` -/
  ask : Graph n × Graph n → Z → R → List (Graph n × Perm n) → Graph n → ℕ

/-- The word `x`, the word `z`, the random choices, and all messages that `V*` receives. -/
abbrev View (n : ℕ) (R Z : Type*) := (Graph n × Graph n) × Z × R × List (Graph n × Perm n)

variable {R Z : Type*}

/-- The view of `V*` in the conversation with the prover who knows `φ`. -/
noncomputable def view (V : Cheater n R Z) (φ : Perm n) (x : Graph n × Graph n) (z : Z) (t : ℕ) :
    PMF (View n R Z) :=
  (V.coins x z).bind fun r =>
    (rounds (fun past => realRound x.1 φ (V.ask x z r past)) t).map fun h => (x, z, r, h)

/-- The simulator. It uses neither `φ` nor the prover. It chooses the random choices of `V*` and
then produces the rounds one after the other. The first component is the total number of attempts;
in each of them the algorithm of `V*` is called once. -/
noncomputable def simulator (V : Cheater n R Z) (x : Graph n × Graph n) (z : Z) (t : ℕ) :
    PMF (ℕ × View n R Z) :=
  (V.coins x z).bind fun r =>
    (countedRounds (fun past => loop (attempt x.1 x.2 (V.ask x z r past))) t).map
      fun s => (s.1, x, z, r, s.2)

/-- Part (c): for every `V*` the output of the simulator has the distribution of the view, and
the expected number of attempts is `2 t`. -/
theorem part_c (V : Cheater n R Z) {φ : Perm n} {G₀ G₁ : Graph n} (h : shuffle φ G₀ = G₁) (z : Z)
    (t : ℕ) :
    (simulator V (G₀, G₁) z t).map Prod.snd = view V φ (G₀, G₁) z t ∧
      expected (simulator V (G₀, G₁) z t) (fun s => s.1) = 2 * t := by
  constructor
  · rw [simulator, view, PMF.map_bind]
    congr 1; funext r
    rw [← countedRounds_snd fun past => loop_real h (V.ask (G₀, G₁) z r past), PMF.map_comp,
      PMF.map_comp]
    rfl
  · rw [simulator, expected_bind]
    simp only [expected_map, countedRounds_expected fun past => loop_two ⟨φ, h⟩ _]
    rw [expected_const, mul_comm]

/-- In particular the view does not depend on the isomorphism that the prover knows. -/
theorem nothing_about_isomorphism (V : Cheater n R Z) {φ φ' : Perm n} {G₀ G₁ : Graph n}
    (h : shuffle φ G₀ = G₁) (h' : shuffle φ' G₀ = G₁) (z : Z) (t : ℕ) :
    view V φ (G₀, G₁) z t = view V φ' (G₀, G₁) z t :=
  (part_c V h z t).1.symm.trans (part_c V h' z t).1

/-- logic.interactive.graph-isomorphism.proof: the three parts. In (c) the simulator is computed
from `V*`, the graphs and `z`; machine steps are not formalised. -/
theorem graph_isomorphism (G₀ G₁ : Graph n) (t : ℕ) :
    (∀ φ, shuffle φ G₀ = G₁ →
      prob (draws (uniform (Bool × Perm n)) t) (AllAccepted (fun _ _ => ())
        (fun _ c => shuffle (answer φ c.2 c.1) (side G₀ G₁ c.1) = shuffle c.2 G₀) ()) = 1) ∧
    (¬ Isomorphic G₀ G₁ → ∀ P : Prover n,
      prob (draws (uniform Bool) t) (AllAccepted P.play (Good G₀ G₁ P) []) ≤ 2⁻¹ ^ t) ∧
    (∀ (R Z : Type) (V : Cheater n R Z) (φ : Perm n) (z : Z), shuffle φ G₀ = G₁ →
      (simulator V (G₀, G₁) z t).map Prod.snd = view V φ (G₀, G₁) z t ∧
        expected (simulator V (G₀, G₁) z t) (fun s => s.1) = 2 * t) :=
  ⟨fun _ h => part_a h t, fun h P => part_b h P t, fun _ _ V _ z h => part_c V h z t⟩

end Arche.Lessons.ZeroKnowledge.GraphIsomorphism
