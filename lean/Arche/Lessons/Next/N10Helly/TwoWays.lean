import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! Certificate for `geo.helly.two-ways.proof`. The space is any real vector space `E` of finite
dimension `n = finrank ℝ E`. -/

open Finset Module
namespace Arche.Lessons.Next.N10Helly.TwoWays

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `w` gives weights of a convex combination of the points `x i` with the value `p`. -/
def Weights {ι : Type*} [Fintype ι] (x : ι → E) (p : E) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • x i = p

/-- Step 1. The map `c ↦ (∑ c i, ∑ c i x i)` into a space of dimension `n + 1` has a kernel. -/
lemma relation [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (x : ι → E)
    (hm : finrank ℝ E + 2 ≤ Fintype.card ι) :
    ∃ c : ι → ℝ, ∑ i, c i = 0 ∧ ∑ i, c i • x i = 0 ∧ (∃ i, 0 < c i) ∧ ∃ i, c i < 0 := by
  let f : (ι → ℝ) →ₗ[ℝ] ℝ × E := Fintype.linearCombination ℝ (fun i => ((1 : ℝ), x i))
  have hf : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [finrank_prod, finrank_self, finrank_fintype_fun_eq_card]; omega
  obtain ⟨c, hc, h0⟩ := (Submodule.ne_bot_iff _).1 hf
  have e : ∑ i, c i • ((1 : ℝ), x i) = 0 := by
    simpa [f, Fintype.linearCombination_apply] using hc
  have h1 : ∑ i, c i = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst e
  have h2 : ∑ i, c i • x i = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd e
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  obtain ⟨i, -, hi⟩ := exists_pos_of_sum_zero_of_exists_nonzero c h1 ⟨k, mem_univ _, hk⟩
  obtain ⟨j, -, hj⟩ := exists_pos_of_sum_zero_of_exists_nonzero (fun i => -c i)
    (by simp [h1]) ⟨k, mem_univ _, neg_ne_zero.2 hk⟩
  exact ⟨c, h1, h2, ⟨i, hi⟩, ⟨j, neg_pos.1 hj⟩⟩

/-- Step 2. Slide along the relation until the first weight vanishes: `lam` is the smallest of the
numbers `t i / c i` with `c i > 0`. -/
lemma slide {ι : Type*} [Fintype ι] {x : ι → E} {p : E} {t c : ι → ℝ} (ht : ∀ i, 0 < t i)
    (h : Weights x p t) (h1 : ∑ i, c i = 0) (h2 : ∑ i, c i • x i = 0) (hc : ∃ i, 0 < c i) :
    ∃ i, 0 < c i ∧ ∃ w, Weights x p w ∧ w i = 0 := by
  classical
  obtain ⟨k, hk⟩ := hc
  obtain ⟨i, hi, hmin⟩ := exists_min_image (univ.filter fun i => 0 < c i) (fun i => t i / c i)
    ⟨k, by simpa using hk⟩
  have hi : 0 < c i := by simpa using hi
  set lam := t i / c i with hlam
  have pos : 0 < lam := div_pos (ht i) hi
  refine ⟨i, hi, fun j => t j - lam * c j, ⟨fun j => ?_, ?_, ?_⟩, ?_⟩
  · by_cases hj : 0 < c j
    · have := hmin j (by simpa using hj)
      exact sub_nonneg.2 ((le_div_iff₀ hj).1 this)
    · nlinarith [ht j, mul_nonneg pos.le (neg_nonneg.2 (not_lt.1 hj))]
  · rw [sum_sub_distrib, ← mul_sum, h1, h.2.1]; ring
  · simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, h2, h.2.2, smul_zero, sub_zero]
  · simp only [hlam]; field_simp; ring

/-- Steps 1 and 2 together: the two indices. -/
lemma two_indices [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (x : ι → E) (p : E) (t : ι → ℝ)
    (hm : finrank ℝ E + 2 ≤ Fintype.card ι) (ht : ∀ i, 0 < t i) (h : Weights x p t) :
    ∃ i j, i ≠ j ∧ (∃ w, Weights x p w ∧ w i = 0) ∧ ∃ w, Weights x p w ∧ w j = 0 := by
  obtain ⟨c, h1, h2, hp, ⟨l, hl⟩⟩ := relation x hm
  obtain ⟨i, hi, w, hw, hwi⟩ := slide ht h h1 h2 hp
  obtain ⟨j, hj, v, hv, hvj⟩ := slide (c := fun i => -c i) ht h (by simp [h1])
    (by simp [neg_smul, h2]) ⟨l, neg_pos.2 hl⟩
  refine ⟨i, j, ?_, ⟨w, hw, hwi⟩, ⟨v, hv, hvj⟩⟩
  rintro rfl
  linarith

/-- Step 3. Leave out the points whose weight has become `0`, and repeat. -/
lemma few [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (x : ι → E) (p : E) (N : ℕ) :
    ∀ t : ι → ℝ, Weights x p t → (univ.filter fun i => 0 < t i).card = N →
      ∃ w, Weights x p w ∧ (univ.filter fun i => 0 < w i).card ≤ finrank ℝ E + 1 := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro t h hN
    by_cases hs : N ≤ finrank ℝ E + 1
    · exact ⟨t, h, hN.trans_le hs⟩
    -- the points with a positive weight
    have zero : ∀ i, ¬ 0 < t i → t i = 0 := fun i hi => le_antisymm (not_lt.1 hi) (h.1 i)
    have hw : Weights (fun i : {i // 0 < t i} => x i) p (fun i => t i) := by
      refine ⟨fun i => h.1 i, ?_, ?_⟩
      · rw [← h.2.1]
        exact Fintype.sum_of_injective _ Subtype.val_injective _ _
          (fun i hi => zero i fun h' => hi ⟨⟨i, h'⟩, rfl⟩) fun _ => rfl
      · rw [← h.2.2]
        exact Fintype.sum_of_injective _ Subtype.val_injective _ _
          (fun i hi => by rw [zero i fun h' => hi ⟨⟨i, h'⟩, rfl⟩, zero_smul]) fun _ => rfl
    obtain ⟨i, -, -, ⟨w, w1, w2⟩, -⟩ := two_indices _ p _
      (by rw [Fintype.card_subtype]; omega) (fun i => i.2) hw
    let v : ι → ℝ := fun j => if hj : 0 < t j then w ⟨j, hj⟩ else 0
    have ev : ∀ j : {i // 0 < t i}, w j = v j := fun j => by simp [v, j.2]
    have ov : ∀ j, j ∉ Set.range (Subtype.val : {i // 0 < t i} → ι) → v j = 0 := by
      intro j hj
      exact dite_eq_right fun h' => hj ⟨⟨j, h'⟩, rfl⟩
    refine ih _ ?_ v ⟨fun j => ?_, ?_, ?_⟩ rfl
    · rw [← hN]
      refine card_lt_card ⟨fun j hj => ?_, fun hh => ?_⟩
      · by_contra h'
        have h' : ¬ 0 < t j := by simpa using h'
        simp [v, h'] at hj
      · have := hh (by simpa using i.2 : (i : ι) ∈ univ.filter fun i => 0 < t i)
        rw [mem_filter, ← ev i, w2] at this
        exact lt_irrefl _ this.2
    · by_cases hj : 0 < t j
      · simpa [v, hj] using w1.1 ⟨j, hj⟩
      · simp [v, hj]
    · rw [← w1.2.1]
      exact (Fintype.sum_of_injective _ Subtype.val_injective _ _ ov ev).symm
    · rw [← w1.2.2]
      exact (Fintype.sum_of_injective _ Subtype.val_injective _ _
        (fun j hj => by rw [ov j hj, zero_smul]) fun j => by rw [ev j]).symm

/-- **geo.helly.two-ways.proof.** There are two different indices such that `p` is a convex
combination of the points without the one, and also without the other; and `p` is a convex
combination of at most `n + 1` of the points. -/
theorem two_ways [FiniteDimensional ℝ E] {m : ℕ} (hm : finrank ℝ E + 2 ≤ m) (x : Fin m → E)
    (p : E) (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (h1 : ∑ i, t i = 1) (hp : p = ∑ i, t i • x i) :
    (∃ i j, i ≠ j ∧
      (∃ w : Fin m → ℝ, (∀ k, 0 ≤ w k) ∧ w i = 0 ∧ ∑ k, w k = 1 ∧ ∑ k, w k • x k = p) ∧
      ∃ w : Fin m → ℝ, (∀ k, 0 ≤ w k) ∧ w j = 0 ∧ ∑ k, w k = 1 ∧ ∑ k, w k • x k = p) ∧
    ∃ I : Finset (Fin m), I.card ≤ finrank ℝ E + 1 ∧
      ∃ w : Fin m → ℝ, (∀ k ∈ I, 0 < w k) ∧ ∑ k ∈ I, w k = 1 ∧ ∑ k ∈ I, w k • x k = p := by
  have h : Weights x p t := ⟨fun i => (ht i).le, h1, hp.symm⟩
  constructor
  · obtain ⟨i, j, ne, ⟨w, w1, w2⟩, ⟨v, v1, v2⟩⟩ := two_indices x p t (by simpa using hm) ht h
    exact ⟨i, j, ne, ⟨w, w1.1, w2, w1.2⟩, ⟨v, v1.1, v2, v1.2⟩⟩
  · obtain ⟨w, w1, hc⟩ := few x p _ t h rfl
    have zero : ∀ i, i ∉ univ.filter (fun i => 0 < w i) → w i = 0 := fun i hi =>
      le_antisymm (not_lt.1 fun h' => hi (by simpa using h')) (w1.1 i)
    refine ⟨_, hc, w, fun k hk => (mem_filter.1 hk).2, ?_, ?_⟩
    · rw [← w1.2.1]; exact sum_subset (subset_univ _) fun i _ hi => zero i hi
    · rw [← w1.2.2]
      exact sum_subset (subset_univ _) fun i _ hi => by rw [zero i hi, zero_smul]

end Arche.Lessons.Next.N10Helly.TwoWays
