import Arche.Lessons.Processes.MemoryIncrements

/-!
Chains in discrete time on a countable set of states, and such a chain read at the times of an
independent Poisson process. Used for `prob.processes.markov` and `prob.processes.queue`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace Arche.Lessons.Processes.DiscreteChain
open Shared Poisson
noncomputable section

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Countable S] [MeasurableSpace S]
  [MeasurableSingletonClass S] {p : S → S → ℝ} {Y : ℕ → Ω → S}

omit [Countable S] [MeasurableSingletonClass S] in
variable (P p Y) in
/-- `Y₀, Y₁, …` is a chain with the transition probabilities `p i j`, with any distribution of `Y₀`:
the path `x₀, …, x_n` has the probability `P(Y₀ = x₀) p(x₀, x₁) ⋯ p(x_{n-1}, x_n)`. -/
structure IsChain : Prop where
  meas : ∀ n, Measurable (Y n)
  path : ∀ (n : ℕ) (x : ℕ → S), P {ω | ∀ k ≤ n, Y k ω = x k} =
    P {ω | Y 0 ω = x 0} * ∏ k ∈ Finset.range n, ENNReal.ofReal (p (x k) (x (k + 1)))

open Classical in
/-- The entries of the powers of the matrix `p`. -/
def steps (p : S → S → ℝ) : ℕ → S → S → ℝ≥0∞
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j => ∑' l, steps p n i l * ENNReal.ofReal (p l j)

/-- The event `E` depends only on `Y₀, …, Y_n`. -/
def Upto (Y : ℕ → Ω → S) (n : ℕ) (E : Set Ω) : Prop :=
  ∃ A : Set (Fin (n + 1) → S), E = {ω | (fun k : Fin (n + 1) => Y k ω) ∈ A}

omit [MeasurableSpace Ω] [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
lemma Upto.inter {n m : ℕ} (hnm : n ≤ m) {E : Set Ω} (h : Upto Y n E) (i : S) :
    Upto Y m (E ∩ {ω | Y m ω = i}) := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨{z | (fun k : Fin (n + 1) => z (Fin.castLE (by omega) k)) ∈ A ∧ z (Fin.last m) = i}, ?_⟩
  ext ω; simp

lemma measurableSet_upto (hY : ∀ n, Measurable (Y n)) {n : ℕ} {E : Set Ω} (h : Upto Y n E) :
    MeasurableSet E := by
  obtain ⟨A, rfl⟩ := h
  exact (measurable_pi_iff.2 fun k : Fin (n + 1) => hY k) A.to_countable.measurableSet

/-- A probability is the sum over the values of a variable. -/
lemma sum_values {β : Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {Z : Ω → β} (hZ : Measurable Z) (E : Set Ω) :
    P E = ∑' b, P (E ∩ {ω | Z ω = b}) := by
  have := tsum_measure_preimage_singleton (μ := P.restrict E) (countable_univ (α := β))
    fun y _ => hZ (measurableSet_singleton y)
  rw [preimage_univ, Measure.restrict_apply_univ, tsum_univ fun b => P.restrict E (Z ⁻¹' {b})] at this
  rw [← this]
  refine tsum_congr fun b => ?_
  rw [Measure.restrict_apply (hZ (measurableSet_singleton b)), inter_comm]
  rfl

namespace IsChain
variable (h : IsChain P p Y)
include h

/-- One step: given the past, the next state depends only on the present one. -/
lemma one_step {n : ℕ} {E : Set Ω} (hE : Upto Y n E) (i j : S) :
    P (E ∩ {ω | Y n ω = i} ∩ {ω | Y (n + 1) ω = j}) =
      P (E ∩ {ω | Y n ω = i}) * ENNReal.ofReal (p i j) := by
  have hZ : Measurable fun ω (k : Fin (n + 1)) => Y k ω := measurable_pi_iff.2 fun k => h.meas k
  rw [sum_values hZ, sum_values hZ (E ∩ _), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun z => ?_
  obtain ⟨A, rfl⟩ := hE
  by_cases hz : z ∈ A ∧ z (Fin.last n) = i
  · let x : ℕ → S := fun k => if hk : k < n + 1 then z ⟨k, hk⟩ else j
    have xk (k : Fin (n + 1)) : x k = z k := by simp [x, k.is_le]
    have xn : x n = i := by rw [← hz.2, ← xk]; rfl
    have xj : x (n + 1) = j := by simp [x]
    have e1 : ({ω | (fun k : Fin (n + 1) => Y k ω) ∈ A} ∩ {ω | Y n ω = i}) ∩
        {ω | (fun k : Fin (n + 1) => Y k ω) = z} = {ω | ∀ k ≤ n, Y k ω = x k} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨-, h2⟩ k hk
        have := congrFun h2 ⟨k, by omega⟩
        rw [← xk] at this; exact this
      · intro h2
        have e : (fun k : Fin (n + 1) => Y k ω) = z := by
          funext k; rw [h2 k (by omega), xk]
        exact ⟨⟨e ▸ hz.1, by rw [h2 n le_rfl, xn]⟩, e⟩
    have e2 : ({ω | (fun k : Fin (n + 1) => Y k ω) ∈ A} ∩ {ω | Y n ω = i}) ∩
        {ω | Y (n + 1) ω = j} ∩ {ω | (fun k : Fin (n + 1) => Y k ω) = z} =
          {ω | ∀ k ≤ n + 1, Y k ω = x k} := by
      rw [inter_right_comm, e1]
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.le_succ_iff.1 hk with hk | rfl
        · exact h1 k hk
        · rw [h2]; exact xj.symm
      · exact fun h1 => ⟨fun k hk => h1 k (by omega), by rw [h1 _ le_rfl, xj]⟩
    rw [e2, e1, h.path, h.path, Finset.prod_range_succ, xn, xj, mul_assoc]
  · have e : ({ω | (fun k : Fin (n + 1) => Y k ω) ∈ A} ∩ {ω | Y n ω = i}) ∩
        {ω | (fun k : Fin (n + 1) => Y k ω) = z} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ω ⟨⟨h1, h2⟩, h3⟩
      simp only [mem_ofPred_eq] at h1 h2 h3
      exact hz ⟨h3 ▸ h1, by rw [← h3]; exact h2⟩
    rw [inter_right_comm, e, empty_inter, measure_empty, zero_mul]

/-- `k` steps. -/
lemma many_steps {n : ℕ} {E : Set Ω} (hE : Upto Y n E) (i : S) (k : ℕ) (j : S) :
    P (E ∩ {ω | Y n ω = i} ∩ {ω | Y (n + k) ω = j}) =
      P (E ∩ {ω | Y n ω = i}) * steps p k i j := by
  have hE' := hE.inter le_rfl i
  induction k generalizing j with
  | zero =>
    by_cases hij : i = j
    · subst hij; simp [steps]
    · have : E ∩ {ω | Y n ω = i} ∩ {ω | Y (n + 0) ω = j} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro ω ⟨⟨-, h2⟩, h3⟩
        exact hij (h2.symm.trans h3)
      rw [this]; simp [steps, hij]
  | succ k ih =>
    rw [sum_values (h.meas (n + k)), steps, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [← mul_assoc, ← ih l, inter_right_comm]
    have : Upto Y (n + k) (E ∩ {ω | Y n ω = i}) := by
      obtain ⟨A, e⟩ := hE'
      exact ⟨{z | (fun a : Fin (n + 1) => z (Fin.castLE (by omega) a)) ∈ A}, e⟩
    exact h.one_step this l j

/-- The Markov property for several times `u₀ ≤ u₁ ≤ ⋯ ≤ u_m`. -/
theorem many_times (m : ℕ) (u : ℕ → ℕ) (hu : ∀ j < m, u j ≤ u (j + 1)) (x : ℕ → S) :
    Upto Y (u m) {ω | ∀ j ≤ m, Y (u j) ω = x j} ∧
    P {ω | ∀ j ≤ m, Y (u j) ω = x j} = P {ω | Y (u 0) ω = x 0} *
      ∏ j ∈ Finset.range m, steps p (u (j + 1) - u j) (x j) (x (j + 1)) := by
  induction m with
  | zero => exact ⟨⟨{z | z (Fin.last _) = x 0}, by simp⟩, by simp⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hu j (by omega)
    have e : {ω | ∀ j ≤ m + 1, Y (u j) ω = x j} =
        {ω | ∀ j ≤ m, Y (u j) ω = x j} ∩ {ω | Y (u (m + 1)) ω = x (m + 1)} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨fun j hj => h j (by omega), h _ le_rfl⟩, fun h j hj =>
        (Nat.le_succ_iff.1 hj).elim (h.1 j) fun e => by subst e; exact h.2⟩
    have e' : {ω | ∀ j ≤ m, Y (u j) ω = x j} =
        {ω | ∀ j ≤ m, Y (u j) ω = x j} ∩ {ω | Y (u m) ω = x m} :=
      by
      ext ω
      exact ⟨fun h => ⟨h, h m le_rfl⟩, fun h => h.1⟩
    refine ⟨e ▸ h1.inter (hu m (by omega)) _, ?_⟩
    rw [e, e', ← Nat.add_sub_cancel' (hu m (by omega)), h.many_steps h1, ← e', h2,
      Finset.prod_range_succ, mul_assoc]

end IsChain

/-- If `Z` with countably many values is independent of `W`, then the probability of an event about
`W` and `Z` is the mean over the values of `Z`. -/
lemma mean_over {β γ : Type*} [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] {W : Ω → γ} {Z : Ω → β} (hZ : Measurable Z)
    (hi : IndepFun W Z P) {C : β → Set γ} (hC : ∀ b, MeasurableSet (C b)) :
    P {ω | W ω ∈ C (Z ω)} = ∫⁻ ω, P {ω' | W ω' ∈ C (Z ω)} ∂P := by
  rw [sum_values hZ, ← lintegral_map (f := fun b => P {ω' | W ω' ∈ C b})
    (measurable_of_countable _) hZ, lintegral_countable']
  refine tsum_congr fun b => ?_
  rw [Measure.map_apply hZ (measurableSet_singleton b)]
  refine Eq.trans (congrArg P ?_)
    (hi.measure_inter_preimage_eq_mul _ _ (hC b) (measurableSet_singleton b))
  ext ω
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ => ⟨by rwa [h2], h2⟩⟩

end
end Arche.Lessons.Processes.DiscreteChain
