import Arche.Lessons.ZeroKnowledge.Shared

/-!
# The blind test for two graphs (logic.interactive.graph-non-isomorphism)

The protocol, its parts (a) and (b), and `t` repetitions. That the problem is in `IP` is proved in
`NonIsomorphismIP.lean`, where the verifier is computed by a machine.
-/

namespace Arche.Lessons.ZeroKnowledge.NonIsomorphism

open scoped ENNReal
open Repetition Shared

variable {n : ℕ}

/-- The secret choices of the verifier: `b` and `σ`. -/
abbrev Choice (n : ℕ) := Bool × Perm n

/-- The graph `H = σ(G_b)` that the verifier sends. -/
def sent (G₀ G₁ : Graph n) (c : Choice n) : Graph n := shuffle c.2 (side G₀ G₁ c.1)

/-- An arbitrary prover: a function of the graphs and answers of the earlier rounds and of the new
graph `H`. He does not get `b` and `σ`. -/
abbrev Prover (n : ℕ) := List (Graph n × Bool) → Graph n → Bool

/-- What has been said after one more round. -/
def play (G₀ G₁ : Graph n) (P : Prover n) (past : List (Graph n × Bool)) (c : Choice n) :
    List (Graph n × Bool) := past ++ [(sent G₀ G₁ c, P past (sent G₀ G₁ c))]

/-- The verifier accepts if the answer is `b`. -/
def Right (G₀ G₁ : Graph n) (P : Prover n) (past : List (Graph n × Bool)) (c : Choice n) : Prop :=
  P past (sent G₀ G₁ c) = c.1

/-- The probability that `t` rounds are accepted. -/
noncomputable def success (G₀ G₁ : Graph n) (P : Prover n) (t : ℕ) : ℝ≥0∞ :=
  prob (draws (uniform (Choice n)) t) (AllAccepted (play G₀ G₁ P) (Right G₀ G₁ P) [])

/-! ### Step 1: different graphs -/

open Classical in
/-- The prover tries all permutations. -/
noncomputable def searcher (G₁ : Graph n) : Prover n := fun _ H => decide (Isomorphic G₁ H)

/-- `H` is isomorphic to `G_b` and not to the other graph, so `b` is determined by `H`. -/
lemma searcher_right {G₀ G₁ : Graph n} (h : ¬ Isomorphic G₀ G₁) (past) (c : Choice n) :
    Right G₀ G₁ (searcher G₁) past c := by
  classical
  obtain ⟨b, σ⟩ := c
  cases b
  · exact decide_eq_false fun k => h (Isomorphic.trans ⟨σ, rfl⟩ k.symm)
  · exact decide_eq_true ⟨σ, rfl⟩

/-- Part (a) for one round. -/
theorem part_a {G₀ G₁ : Graph n} (h : ¬ Isomorphic G₀ G₁) :
    ∃ P : Prover n, ∀ past, prob (uniform (Choice n)) (Right G₀ G₁ P past) = 1 :=
  ⟨searcher G₁, fun past => prob_eq_one.mpr fun c _ => searcher_right h past c⟩

/-! ### Step 2: isomorphic graphs -/

/-- For each `H` the events "`b = 0` and `H` is sent" and "`b = 1` and `H` is sent" have the same
probability `N₀ / (2 n!)`. -/
lemma sent_with {G₀ G₁ : Graph n} (h : Isomorphic G₀ G₁) (b : Bool) (H : Graph n) :
    prob (uniform (Choice n)) (fun c => H = sent G₀ G₁ c ∧ b = c.1) =
      copies G₀ H * (2 * (Fintype.card (Perm n) : ℝ≥0∞))⁻¹ := by
  classical
  obtain ⟨φ, rfl⟩ := h
  have same : copies (side G₀ (shuffle φ G₀) b) H = copies G₀ H := by
    cases b
    · rfl
    · exact copies_shuffle φ G₀ H
  rw [uniform_prob, ← same, copies]
  congr 2
  · refine Finset.card_bij (fun c _ => c.2) ?_ ?_ fun σ hσ => ⟨(b, σ), ?_, rfl⟩
    · rintro ⟨c, σ⟩ hc
      obtain ⟨hc, rfl⟩ := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm⟩
    · rintro ⟨c, σ⟩ hc ⟨d, τ⟩ hd e
      exact Prod.ext ((Finset.mem_filter.mp hc).2.2.symm.trans (Finset.mem_filter.mp hd).2.2) e
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2.symm, rfl⟩
  · rw [Fintype.card_prod, Fintype.card_bool]; push_cast; rfl

/-- The numbers of permutations over all `H` add up to `n!`. -/
lemma sum_copies (G : Graph n) : ∑ H : Graph n, copies G H = Fintype.card (Perm n) := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Perm n)))
    (t := (Finset.univ : Finset (Graph n))) (f := fun σ => shuffle σ G) fun _ _ => by simp
  rw [Finset.card_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun H _ => by unfold copies; congr!

/-- Part (b) for one round: whatever the answer `f H` is, for each `H` it is right in exactly one of
the two events. Add this over all `H`. -/
theorem half {G₀ G₁ : Graph n} (h : Isomorphic G₀ G₁) (f : Graph n → Bool) :
    prob (uniform (Choice n)) (fun c => f (sent G₀ G₁ c) = c.1) = 2⁻¹ := by
  classical
  have one (H : Graph n) : (∑ c : Choice n, if H = sent G₀ G₁ c ∧ f H = c.1 then
      uniform (Choice n) c else 0) = copies G₀ H * (2 * (Fintype.card (Perm n) : ℝ≥0∞))⁻¹ := by
    rw [← sent_with h (f H) H, prob_eq_tsum, tsum_fintype]
    exact Finset.sum_congr rfl fun c _ => by congr!
  have pos : (Fintype.card (Perm n) : ℝ≥0∞) ≠ 0 := by simp
  calc prob (uniform (Choice n)) (fun c => f (sent G₀ G₁ c) = c.1)
      = ∑ c, ∑ H, if H = sent G₀ G₁ c ∧ f H = c.1 then uniform (Choice n) c else 0 := by
        rw [prob_eq_tsum, tsum_fintype]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single (sent G₀ G₁ c) (fun H _ hH => by simp [hH]) (by simp)]
        simp
    _ = ∑ H, (copies G₀ H : ℝ≥0∞) * (2 * (Fintype.card (Perm n) : ℝ≥0∞))⁻¹ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun H _ => one H
    _ = 2⁻¹ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, sum_copies,
          ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), mul_left_comm,
          ENNReal.mul_inv_cancel pos (by simp), mul_one]

/-- If the prover makes random choices `s`, the probability is still `1/2`. -/
theorem half_random {G₀ G₁ : Graph n} (h : Isomorphic G₀ G₁) {S : Type*} (ν : PMF S)
    (f : S → Graph n → Bool) :
    prob (ν.bind fun s => (uniform (Choice n)).map fun c => (s, c))
      (fun p => f p.1 (sent G₀ G₁ p.2) = p.2.1) = 2⁻¹ := by
  rw [prob_bind]
  simp only [prob_map, half h]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### Step 3: repetition -/

/-- Different graphs are accepted with certainty for a suitable prover. -/
theorem all_right {G₀ G₁ : Graph n} (h : ¬ Isomorphic G₀ G₁) (t : ℕ) :
    ∃ P : Prover n, success G₀ G₁ P t = 1 := by
  refine ⟨searcher G₁, ?_⟩
  rw [success, ← one_pow t]
  exact fix_the_past_eq _ _ _
    (fun past => prob_eq_one.mpr fun c _ => searcher_right h past c) _ t

/-- Isomorphic graphs are accepted in all of `t` rounds with probability exactly `2 ^ (-t)`. -/
theorem success_eq {G₀ G₁ : Graph n} (h : Isomorphic G₀ G₁) (P : Prover n) (t : ℕ) :
    success G₀ G₁ P t = 2⁻¹ ^ t :=
  fix_the_past_eq _ _ _ (fun past => half h (P past)) _ t

/-- For two rounds the error is `1/4 ≤ 1/3`. -/
theorem two_rounds {G₀ G₁ : Graph n} (h : Isomorphic G₀ G₁) (P : Prover n) :
    success G₀ G₁ P 2 = 4⁻¹ ∧ (4⁻¹ : ℝ≥0∞) ≤ 3⁻¹ := by
  constructor
  · rw [success_eq h, ← ENNReal.inv_pow]; norm_num
  · rw [ENNReal.inv_le_inv]; norm_num

end Arche.Lessons.ZeroKnowledge.NonIsomorphism
