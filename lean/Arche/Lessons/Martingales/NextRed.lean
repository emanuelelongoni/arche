import Arche.Lessons.LimitTheorems.Martingale

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Martingales.NextRed

/-! The pack has `K + 1` cards, numbered by `Fin (K + 1)`; those in `R` are red. A shuffled pack is
a permutation `σ` with the uniform distribution, and `σ j` is the card at place `j`. -/

variable (K : ℕ)

/-- The orders of the pack. -/
abbrev Pack := Equiv.Perm (Fin (K + 1))

instance : MeasurableSpace (Pack K) := ⊤
instance : MeasurableSingletonClass (Pack K) := ⟨fun _ => trivial⟩

/-- All orders are equally likely. -/
abbrev shuffle : Measure (Pack K) := uniformOn Set.univ

instance : IsProbabilityMeasure (shuffle K) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

lemma every (A : Set (Pack K)) : MeasurableSet A := MeasurableSpace.measurableSet_top

/-- The first `n` cards of the pack. -/
def seen (n : ℕ) (σ : Pack K) : {j : Fin (K + 1) // j.val < n} → Fin (K + 1) := fun j => σ j

/-- What is known after `n` cards have been turned over: the cards at the first `n` places. -/
def cards : Filtration ℕ (inferInstance : MeasurableSpace (Pack K)) where
  seq n := MeasurableSpace.comap (seen K n) ⊤
  mono' n m h := by
    rintro _ ⟨B, _, rfl⟩
    refine ⟨{f | (fun j : {j : Fin (K + 1) // j.val < n} => f ⟨j, j.2.trans_le h⟩) ∈ B}, trivial, rfl⟩
  le' _ _ _ := trivial

variable {K} (R : Finset (Fin (K + 1)))

/-- `1` if the card at place `j` (counted from `0`) is red, and `0` otherwise. -/
def red (j : ℕ) (σ : Pack K) : ℝ := if ∃ h : j < K + 1, σ ⟨j, h⟩ ∈ R then 1 else 0

/-- The number of red cards that remain after `n` cards. -/
def rest (n : ℕ) (σ : Pack K) : ℝ := ∑ j ∈ Ico n (K + 1), red R j σ

/-- The proportion of red cards among the `K + 1 - n` cards that remain, for `n ≤ K`; it is
constant from the time `K` on. -/
def M (n : ℕ) (σ : Pack K) : ℝ := rest R (min n K) σ / (K + 1 - (min n K : ℕ))

lemma mean (f : Pack K → ℝ) :
    ∫ σ, f σ ∂(shuffle K) = (Fintype.card (Pack K) : ℝ)⁻¹ * ∑ σ, f σ := by
  rw [integral_fintype Integrable.of_finite, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp [measureReal_def, uniformOn_univ]

lemma redMeas (n j : ℕ) (h : j < n) : Measurable[cards K n] (red R j) := by
  classical
  by_cases hj : j < K + 1
  · have : red R j = (fun f : {j : Fin (K + 1) // j.val < n} → Fin (K + 1) =>
        if f ⟨⟨j, hj⟩, h⟩ ∈ R then (1 : ℝ) else 0) ∘ seen K n := by
      funext σ
      simp only [red, seen, hj, exists_true_left, Function.comp_apply]
      congr
    rw [this]
    exact @Measurable.comp _ _ _ (cards K n) ⊤ _ _ _ measurable_from_top (comap_measurable _)
  · have : red R j = fun _ => 0 := by funext σ; simp [red, hj]
    rw [this]
    exact measurable_const

lemma total (σ : Pack K) : ∑ j ∈ range (K + 1), red R j σ = R.card := by
  rw [sum_range]
  simp only [red, Fin.is_lt, Fin.eta, exists_true_left]
  rw [Equiv.sum_comp σ fun c => if c ∈ R then (1 : ℝ) else 0]
  simp

/-- The number of remaining red cards is known from the cards seen. -/
lemma restMeas {n : ℕ} (hn : n ≤ K + 1) : Measurable[cards K n] (rest R n) := by
  have : rest R n = fun σ => (R.card : ℝ) - ∑ j ∈ range n, red R j σ := by
    funext σ
    rw [← total R σ, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le n) hn, range_eq_Ico, rest]
    ring
  rw [this]
  exact measurable_const.sub (Finset.measurable_sum _ fun j hj => redMeas R n j (mem_range.mp hj))

/-- Given the cards seen, each of the remaining places has the same chance to hold a red card:
exchanging two of these places does not change what has been seen. -/
lemma exchange {n j : ℕ} (hn : n ≤ j) (hj : j < K + 1) {A : Set (Pack K)}
    (hA : MeasurableSet[cards K n] A) :
    ∫ σ in A, red R j σ ∂(shuffle K) = ∫ σ in A, red R n σ ∂(shuffle K) := by
  classical
  obtain ⟨B, _, rfl⟩ := hA
  rw [← integral_indicator (every K _), ← integral_indicator (every K _), mean, mean]
  congr 1
  let s : Equiv.Perm (Fin (K + 1)) := Equiv.swap ⟨n, by omega⟩ ⟨j, hj⟩
  rw [← Equiv.sum_comp (Equiv.mulRight s)]
  refine sum_congr rfl fun σ _ => ?_
  have same : seen K n (σ * s) = seen K n σ := by
    funext i
    have := i.2
    simp only [seen, Equiv.Perm.mul_apply, s]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> (intro e; rw [e] at this; simp at this; try omega)
  have val : red R j (σ * s) = red R n σ := by
    have a : s ⟨j, hj⟩ = ⟨n, by omega⟩ := Equiv.swap_apply_right _ _
    simp [red, hj, show n < K + 1 by omega, a]
  simp only [Equiv.coe_mulRight, Set.indicator, Set.mem_preimage, same, val]

/-- Given the cards seen, the next card is red with the probability `r / m`, if `r` of the `m`
remaining cards are red. -/
lemma next {n : ℕ} (hn : n ≤ K) {A : Set (Pack K)} (hA : MeasurableSet[cards K n] A) :
    ∫ σ in A, red R n σ ∂(shuffle K) = ∫ σ in A, M R n σ ∂(shuffle K) := by
  have h : ∫ σ in A, rest R n σ ∂(shuffle K) =
      ((K : ℝ) + 1 - n) * ∫ σ in A, red R n σ ∂(shuffle K) := by
    unfold rest
    rw [integral_finsetSum _ fun _ _ => Integrable.of_finite,
      sum_congr rfl fun j hj => exchange R (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 hA,
      sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast; rfl
  have p : (0 : ℝ) < K + 1 - n := by
    have : (n : ℝ) ≤ K := by exact_mod_cast hn
    linarith
  simp only [M, min_eq_left hn]
  rw [integral_div, h, mul_div_cancel_left₀ _ p.ne']

/-- Step 1. The proportion of red cards among the remaining ones is a martingale. -/
theorem proportion : Martingale (M R) (cards K) (shuffle K) := by
  have ad (n : ℕ) : StronglyMeasurable[cards K n] (M R n) := by
    refine Measurable.stronglyMeasurable (Measurable.div_const ?_ _)
    exact (restMeas R (by omega)).mono ((cards K).mono (min_le_left n K)) le_rfl
  refine martingale_nat ad (fun _ => Integrable.of_finite) fun n => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq ((cards K).le n) Integrable.of_finite
    (fun _ _ _ => Integrable.of_finite.integrableOn) (fun A hA _ => ?_) (ad n).aestronglyMeasurable
  rcases lt_or_ge n K with h | h
  · -- one card fewer remains, and it was red with probability `r / m`
    have p : (0 : ℝ) < K - n := by
      have : (n : ℝ) < K := by exact_mod_cast h
      linarith
    have e : M R (n + 1) = fun σ => (rest R n σ - red R n σ) / (K - n) := by
      funext σ
      simp only [M, min_eq_left (show n + 1 ≤ K by omega), rest]
      rw [sum_eq_sum_Ico_succ_bot (show n < K + 1 by omega)]
      push_cast
      congr 1 <;> ring
    have r : ∀ σ, rest R n σ = ((K : ℝ) + 1 - n) * M R n σ := by
      intro σ
      simp only [M, min_eq_left h.le]
      rw [mul_div_cancel₀ _ (by linarith)]
    rw [e, integral_div, integral_sub Integrable.of_finite Integrable.of_finite, next R h.le hA]
    simp_rw [r]
    rw [integral_const_mul]
    field_simp
    ring
  · simp only [M, min_eq_right h, min_eq_right (show K ≤ n + 1 by omega)]

/-- Step 2. Whatever the strategy, one wins with the proportion of red cards in the pack. A strategy
is a stopping time `τ ≤ K`: the word is said after `τ` cards, and the next card is at place `τ`. -/
theorem everyStrategy (τ : Pack K → ℕ) (hτ : ∀ σ, τ σ ≤ K)
    (hs : IsStoppingTime (cards K) fun σ => (τ σ : WithTop ℕ)) :
    (shuffle K).real {σ | ∃ h : τ σ < K + 1, σ ⟨τ σ, h⟩ ∈ R} = R.card / (K + 1) := by
  classical
  -- given the cards seen, one wins with probability `M_τ`
  have cond : ∫ σ, red R (τ σ) σ ∂(shuffle K) = ∫ σ, M R (τ σ) σ ∂(shuffle K) := by
    have split (f : ℕ → Pack K → ℝ) : ∫ σ, f (τ σ) σ ∂(shuffle K) =
        ∑ n ∈ range (K + 1), ∫ σ in {σ | τ σ = n}, f n σ ∂(shuffle K) := by
      simp_rw [← integral_indicator (every K _)]
      rw [← integral_finsetSum _ fun _ _ => Integrable.of_finite]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [Set.indicator, Set.mem_ofPred]
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (hτ σ)))]
    rw [split, split]
    refine sum_congr rfl fun n hn => next R (by have := mem_range.mp hn; omega) ?_
    simpa using hs.measurableSet_eq n
  have st := (LimitTheorems.Martingale.stopped (proportion R) τ hs hτ).2
  rw [integral_sub Integrable.of_finite Integrable.of_finite, sub_eq_zero] at st
  have start : ∀ σ, M R 0 σ = (R.card : ℝ) / (K + 1) := by
    intro σ
    simp [M, rest, total R σ]
  have w := integral_indicator_one (μ := shuffle K)
    (every K {σ | ∃ h : τ σ < K + 1, σ ⟨τ σ, h⟩ ∈ R})
  rw [← w]
  calc _ = ∫ σ, red R (τ σ) σ ∂(shuffle K) := by
        refine integral_congr_ae (ae_of_all _ fun σ => ?_)
        simp [red, Set.indicator]
    _ = _ := by rw [cond, st]; simp [start]

/-- x.prob.martingales.next-red.solution. With 26 red and 26 black cards every strategy wins with
probability `1/2`. -/
theorem half (R : Finset (Fin 52)) (hR : R.card = 26) (τ : Pack 51 → ℕ) (hτ : ∀ σ, τ σ ≤ 51)
    (hs : IsStoppingTime (cards 51) fun σ => (τ σ : WithTop ℕ)) :
    (shuffle 51).real {σ | ∃ h : τ σ < 52, σ ⟨τ σ, h⟩ ∈ R} = 1 / 2 := by
  rw [everyStrategy R τ hτ hs, hR]
  norm_num

end Arche.Lessons.Martingales.NextRed
