import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Auxiliary finite probability for the folder `Probabilistic`: random subsets whose elements are
chosen independently, and independence of events that depend on different coordinates. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.Shared

section Bernoulli
variable {V : Type*} [Fintype V] (p : V → ℝ)

/-- The probability that the random set, which contains each `v` independently with the
probability `p v`, is exactly `R`. -/
def weight (R : Finset V) : ℝ := (∏ v ∈ R, p v) * ∏ v ∈ Rᶜ, (1 - p v)

/-- The mean of a function of the random set. -/
def mean (f : Finset V → ℝ) : ℝ := ∑ R, weight p R * f R

/-- The probability of an event for the random set. -/
def prob (A : Finset V → Prop) : ℝ := mean p fun R => if A R then 1 else 0

variable {p}
lemma weight_nonneg (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (R : Finset V) : 0 ≤ weight p R :=
  mul_nonneg (prod_nonneg fun v _ => h0 v) (prod_nonneg fun v _ => sub_nonneg.mpr (h1 v))

variable (p)
/-- The probability that a set `S` is chosen and a set `T` is avoided. -/
lemma cylinder (S T : Finset V) (h : Disjoint S T) :
    prob p (fun R => S ⊆ R ∧ Disjoint T R) = (∏ v ∈ S, p v) * ∏ v ∈ T, (1 - p v) := by
  have e : ∏ v : V, ((if v ∈ T then 0 else p v) + (if v ∈ S then 0 else 1 - p v)) =
      (∏ v ∈ S, p v) * ∏ v ∈ T, (1 - p v) := by
    have : ∀ v : V, ((if v ∈ T then 0 else p v) + (if v ∈ S then 0 else 1 - p v)) =
        (if v ∈ S then p v else 1) * (if v ∈ T then 1 - p v else 1) := by
      intro v
      by_cases hs : v ∈ S
      · have : v ∉ T := disjoint_left.mp h hs
        simp [hs, this]
      · by_cases ht : v ∈ T <;> simp [hs, ht]
    simp_rw [this, prod_mul_distrib]
    simp
  rw [← e, prod_add]
  unfold prob mean weight
  rw [powerset_univ]
  refine sum_congr rfl fun R _ => ?_
  rw [← compl_eq_univ_sdiff]
  beta_reduce
  split_ifs with hR
  · rw [mul_one]
    congr 1
    · exact prod_congr rfl fun v hv => by simp [disjoint_right.mp hR.2 hv]
    · exact prod_congr rfl fun v hv => by
        have : v ∉ S := fun hs => (mem_compl.mp hv) (hR.1 hs)
        simp [this]
  · rw [mul_zero]
    symm
    by_cases hS : S ⊆ R
    · have : ¬ Disjoint T R := fun t => hR ⟨hS, t⟩
      obtain ⟨v, hv, hw⟩ := not_disjoint_iff.mp this
      rw [prod_eq_zero hw (by simp [hv]), zero_mul]
    · obtain ⟨v, hv, hw⟩ := not_subset.mp hS
      rw [prod_eq_zero (mem_compl.mpr hw) (by simp [hv]), mul_zero]

lemma total : ∑ R, weight p R = 1 := by
  simpa [prob, mean] using cylinder p ∅ ∅ (disjoint_empty_left _)

lemma contains (S : Finset V) : prob p (fun R => S ⊆ R) = ∏ v ∈ S, p v := by
  simpa using cylinder p S ∅ (disjoint_empty_right _)

lemma avoids (T : Finset V) : prob p (fun R => Disjoint T R) = ∏ v ∈ T, (1 - p v) := by
  simpa using cylinder p ∅ T (disjoint_empty_left _)

lemma mean_const (a : ℝ) : mean p (fun _ => a) = a := by
  unfold mean; rw [← sum_mul, total, one_mul]

lemma mean_add (f g : Finset V → ℝ) :
    mean p (fun R => f R + g R) = mean p f + mean p g := by
  simp [mean, mul_add, sum_add_distrib]

lemma mean_sub (f g : Finset V → ℝ) :
    mean p (fun R => f R - g R) = mean p f - mean p g := by
  simp [mean, mul_sub, sum_sub_distrib]

lemma mean_mul (a : ℝ) (f : Finset V → ℝ) : mean p (fun R => a * f R) = a * mean p f := by
  simp only [mean, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma mean_sum {κ : Type*} (s : Finset κ) (f : κ → Finset V → ℝ) :
    mean p (fun R => ∑ k ∈ s, f k R) = ∑ k ∈ s, mean p (f k) := by
  simp only [mean, mul_sum]; exact sum_comm

/-- The mean of the number of elements with a random property is the sum of the probabilities. -/
lemma mean_card {κ : Type*} (s : Finset κ) (A : κ → Finset V → Prop)
    [∀ R, DecidablePred fun k => A k R] :
    mean p (fun R => ((s.filter fun k => A k R).card : ℝ)) = ∑ k ∈ s, prob p (A k) := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [mean_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold prob; congr!

variable {p}
lemma mean_mono (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) {f g : Finset V → ℝ}
    (h : ∀ R, f R ≤ g R) : mean p f ≤ mean p g :=
  sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (h R) (weight_nonneg h0 h1 R)

lemma prob_mono (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) {A B : Finset V → Prop}
    (h : ∀ R, A R → B R) : prob p A ≤ prob p B :=
  mean_mono h0 h1 fun R => by
    by_cases a : A R
    · simp [a, h R a]
    · simp only [a, ite_false]; split_ifs <;> norm_num

/-- Some choice is not worse than the mean. -/
lemma exists_le_mean (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (f : Finset V → ℝ) :
    ∃ R, f R ≤ mean p f := by
  obtain ⟨R, _, hR⟩ := exists_min_image univ f univ_nonempty
  exact ⟨R, (mean_const p (f R)).symm.trans_le (mean_mono h0 h1 fun T => hR T (mem_univ _))⟩

end Bernoulli

section Coordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]

/-- Two events that depend on disjoint sets of coordinates are independent for the uniform
choice of all coordinates. The bijection exchanges the coordinates outside `S` of two choices. -/
lemma independentCount (A B : (∀ i, V i) → Prop) [DecidablePred A] [DecidablePred B] (S : Finset ι)
    (hA : ∀ x y, (∀ i ∈ S, x i = y i) → (A x ↔ A y))
    (hB : ∀ x y, (∀ i ∉ S, x i = y i) → (B x ↔ B y)) :
    (univ.filter fun x => A x ∧ B x).card * Fintype.card (∀ i, V i) =
      (univ.filter A).card * (univ.filter B).card := by
  let mix (x y : ∀ i, V i) : ∀ i, V i := fun i => if i ∈ S then x i else y i
  have m1 (x y) : mix (mix x y) (mix y x) = x := by
    funext i; by_cases h : i ∈ S <;> simp [mix, h]
  rw [← card_univ, ← card_product, ← card_product]
  refine card_nbij' (fun z => (mix z.1 z.2, mix z.2 z.1)) (fun z => (mix z.1 z.2, mix z.2 z.1))
    ?_ ?_ (fun z _ => Prod.ext (m1 _ _) (m1 _ _)) (fun z _ => Prod.ext (m1 _ _) (m1 _ _))
  · rintro ⟨x, y⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at h ⊢
    exact ⟨(hA _ _ fun i hi => by simp [mix, hi]).mp h.1,
      (hB _ _ fun i hi => by simp [mix, hi]).mp h.2⟩
  · rintro ⟨x, y⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and, and_true] at h ⊢
    exact ⟨(hA _ _ fun i hi => by simp [mix, hi]).mp h.1,
      (hB _ _ fun i hi => by simp [mix, hi]).mp h.2⟩

/-- Fixing the values of `K` coordinates of a point of the cube divides the number of points
by `2 ^ K`. -/
lemma prescribed (K : Finset ι) (b : ι → Bool)
    [DecidablePred fun x : ι → Bool => ∀ j ∈ K, x j = b j] :
    ((univ.filter fun x : ι → Bool => ∀ j ∈ K, x j = b j).card : ℝ) =
      2 ^ Fintype.card ι * (1 / 2) ^ K.card := by
  have e : (univ.filter fun x : ι → Bool => ∀ j ∈ K, x j = b j) =
      Fintype.piFinset fun j => if j ∈ K then {b j} else univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun j => ?_
    by_cases h : j ∈ K <;> simp [h]
  rw [e, Fintype.card_piFinset, Nat.cast_prod]
  have : ∀ j, (((if j ∈ K then {b j} else univ : Finset Bool).card : ℕ) : ℝ) =
      2 * (if j ∈ K then 1 / 2 else 1) := by
    intro j; by_cases h : j ∈ K <;> simp [h]
  simp_rw [this, prod_mul_distrib]
  simp

end Coordinates
end Arche.Lessons.Probabilistic.Shared
