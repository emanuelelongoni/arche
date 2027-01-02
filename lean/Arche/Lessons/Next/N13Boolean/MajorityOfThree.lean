import Arche.Lessons.YesNoFunctions.InfluenceCoefficients
import Arche.Lessons.YesNoFunctions.Noise

/-! The majority of three votes: its expansion, its influences, and errors in the count. -/
namespace Arche.Lessons.Next.N13Boolean.MajorityOfThree
open Finset hiding inf
open YesNoFunctions.Shared YesNoFunctions.Expansion YesNoFunctions.InfluenceCoefficients
open YesNoFunctions.Noise

/-- The majority: `1` if at least two of the three signs are `1`, and `-1` otherwise. -/
def maj (x : Cube (Fin 3)) : ℝ := if 2 ≤ #{i | x i = 1} then 1 else -1

lemma maj_yesNo : YesNo maj := fun x => by unfold maj; split_ifs <;> simp

/-- The right side of the formula. -/
noncomputable def right (x : Cube (Fin 3)) : ℝ :=
  1 / 2 * sgn (x 0) + 1 / 2 * sgn (x 1) + 1 / 2 * sgn (x 2)
    - 1 / 2 * (sgn (x 0) * sgn (x 1) * sgn (x 2))

/-- If all three signs are changed, the majority changes its sign. -/
lemma maj_neg (x : Cube (Fin 3)) : maj (-x) = -maj x := by
  have h : 2 ≤ #{i | (-x) i = 1} ↔ ¬ 2 ≤ #{i | x i = 1} := by revert x; decide
  unfold maj
  by_cases c : 2 ≤ #{i | x i = 1}
  · rw [ite_eq_right (fun d => h.mp d c), ite_eq_left c]
  · rw [ite_eq_left (h.mpr c), ite_eq_right c, neg_neg]

/-- If all three signs are changed, the right side changes its sign. -/
lemma right_neg (x : Cube (Fin 3)) : right (-x) = -right x := by
  simp only [right, Pi.neg_apply, sgn_neg]; ring

/-- For three signs `1` and for two signs `1` the right side is `1`. -/
lemma right_eq_one {x : Cube (Fin 3)} (h : 2 ≤ #{i | x i = 1}) : right x = 1 := by
  have c : (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1) ∨ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = -1) ∨
      (x 0 = 1 ∧ x 1 = -1 ∧ x 2 = 1) ∨ (x 0 = -1 ∧ x 1 = 1 ∧ x 2 = 1) := by
    revert x; decide
  unfold right
  rcases c with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> norm_num

/-- The formula for the majority. -/
lemma maj_eq (x : Cube (Fin 3)) : maj x = right x := by
  have yes {y : Cube (Fin 3)} (h : 2 ≤ #{i | y i = 1}) : maj y = right y := by
    rw [right_eq_one h, maj, ite_eq_left h]
  by_cases h : 2 ≤ #{i | x i = 1}
  · exact yes h
  · have h' : 2 ≤ #{i | (-x) i = 1} := by revert x; decide
    have := yes h'
    rwa [maj_neg, right_neg, neg_inj] at this

/-- The coefficients: `1/2` at the three sets with one element, `-1/2` at the whole set. -/
noncomputable def co (S : Finset (Fin 3)) : ℝ :=
  if #S = 1 then 1 / 2 else if #S = 3 then -1 / 2 else 0

lemma subsets : (univ : Finset (Finset (Fin 3)))
    = {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide

/-- A sum over all sets of places. -/
lemma sum_subsets (F : Finset (Fin 3) → ℝ) : ∑ S, F S
    = F ∅ + F {0} + F {1} + F {2} + F {0, 1} + F {0, 2} + F {1, 2} + F {0, 1, 2} := by
  rw [subsets]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]; ring

lemma maj_coeff (S : Finset (Fin 3)) : coeff maj S = co S := by
  symm
  refine coeff_unique (fun x => ?_) S
  rw [maj_eq, sum_subsets]
  simp [co, right, chi]
  ring

/-- The vote `i` changes the result if and only if the other two votes are different. -/
lemma decides (x : Cube (Fin 3)) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    maj x ≠ maj (flip i x) ↔ x j ≠ x k := by
  have h : (2 ≤ #{l | x l = 1} ↔ 2 ≤ #{l | flip i x l = 1}) ↔ x j = x k := by
    unfold YesNoFunctions.Shared.flip; revert x i j k; decide
  rw [not_iff_not, ← h]
  unfold maj
  split_ifs <;> norm_num <;> tauto

/-- Two different votes are different with probability `1/2`. -/
lemma prob_differ {j k : Fin 3} (hjk : j ≠ k) : prob (fun x : Cube (Fin 3) => x j ≠ x k) = 1 / 2 := by
  have : #{x : Cube (Fin 3) | x j ≠ x k} = 4 := by revert j k; decide
  rw [prob, this]; norm_num

open Classical in
/-- For a yes-no function the influence is the probability that the change of `x_i` matters. -/
lemma inf_eq_prob {f : Cube (Fin 3) → ℝ} (hf : YesNo f) (i : Fin 3) :
    inf i f = prob (fun x => f x ≠ f (flip i x)) := by
  rw [prob_eq_mean, inf]
  congr 1; funext x; unfold diff
  rcases hf x with a | a <;> rcases hf (flip i x) with b | b <;> rw [a, b] <;> norm_num

open Classical in
/-- The influence, by counting. -/
lemma inf_count (i : Fin 3) : inf i maj = 1 / 2 := by
  obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by revert i; decide
  rw [inf_eq_prob maj_yesNo, ← prob_differ hjk]
  simp only [prob_eq_mean, decides _ hij hik hjk]

/-- The influence by the formula: two of the sets with nonzero coefficient contain `i`. -/
lemma inf_formula (i : Fin 3) :
    ({S | i ∈ S ∧ coeff maj S ≠ 0} : Finset (Finset (Fin 3))) = {{i}, univ} ∧
      inf i maj = coeff maj {i} ^ 2 + coeff maj univ ^ 2 ∧
      coeff maj {i} ^ 2 = 1 / 4 ∧ coeff maj univ ^ 2 = 1 / 4 := by
  have sets : ({S | i ∈ S ∧ coeff maj S ≠ 0} : Finset (Finset (Fin 3))) = {{i}, univ} := by
    have c (S : Finset (Fin 3)) : coeff maj S ≠ 0 ↔ #S = 1 ∨ #S = 3 := by
      rw [maj_coeff, co]; split_ifs <;> norm_num <;> tauto
    simp only [c]
    revert i; decide
  refine ⟨sets, ?_, by rw [maj_coeff, co]; norm_num, by rw [maj_coeff, co]; norm_num⟩
  rw [inf_eq, ← sum_pair (f := fun S => coeff maj S ^ 2) (show {i} ≠ univ by clear sets; revert i; decide),
    ← sets]
  refine (sum_subset (fun S => by simp +contextual) fun S h h' => ?_).symm
  have : coeff maj S = 0 := by
    by_contra c; exact h' (by simpa [c] using h)
  simp [this]

/-- The stability of the majority. -/
lemma maj_stab (ρ : ℝ) : stab ρ maj = 3 / 4 * ρ + 1 / 4 * ρ ^ 3 := by
  rw [stab_eq, mean_mul_noise, sum_subsets]
  simp [maj_coeff, co]
  ring

/-- The stability of a single vote. -/
lemma single_stab (ρ : ℝ) (i : Fin 3) : stab ρ (fun x : Cube (Fin 3) => sgn (x i)) = ρ := by
  have c (S : Finset (Fin 3)) :
      coeff (fun x : Cube (Fin 3) => sgn (x i)) S = if S = {i} then 1 else 0 := by
    symm
    exact coeff_unique (c := fun S => if S = {i} then 1 else 0) (fun x => by simp [chi]) S
  rw [stab_eq, mean_mul_noise]
  simp [c]

open Classical in
/-- The probability that the result of `f` changes when each vote is counted wrongly with
probability `δ`, independently of the votes and of the other errors. The point `q.1` holds the
votes, `q.2` is `-1` at the wrongly counted votes. -/
noncomputable def changes (δ : ℝ) (f : Cube (Fin 3) → ℝ) : ℝ :=
  ∑ q : Cube (Fin 3) × Cube (Fin 3) with f q.1 ≠ f (q.1 * q.2),
    1 / 2 ^ 3 * ∏ i, if q.2 i = 1 then 1 - δ else δ

lemma changes_eq (δ : ℝ) {f : Cube (Fin 3) → ℝ} (hf : YesNo f) :
    changes δ f = 1 / 2 * (1 - stab (1 - 2 * δ) f) := by
  rw [← prob_ne _ hf]
  simp only [changes, pairProb, weight, Fintype.card_fin]
  refine sum_congr rfl fun q _ => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- Certifies `comb.boolean.eg-majority-of-three`: the expansion and its coefficients, the squares,
the influences found in two ways, the total influence, and the errors in the count. -/
theorem majority_of_three :
    (∀ x, maj x = 1 / 2 * sgn (x 0) + 1 / 2 * sgn (x 1) + 1 / 2 * sgn (x 2)
      - 1 / 2 * (sgn (x 0) * sgn (x 1) * sgn (x 2))) ∧
    ((∀ i, coeff maj {i} = 1 / 2) ∧ coeff maj univ = -1 / 2 ∧
      (∀ S, #S ≠ 1 → S ≠ univ → coeff maj S = 0) ∧
      (∀ i, coeff maj {i} ^ 2 = 1 / 4) ∧ coeff maj univ ^ 2 = 1 / 4 ∧
      ∑ S, coeff maj S ^ 2 = 1) ∧
    ((∀ (x : Cube (Fin 3)) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
        (maj x ≠ maj (flip i x) ↔ x j ≠ x k)) ∧
      (∀ j k : Fin 3, j ≠ k → prob (fun x : Cube (Fin 3) => x j ≠ x k) = 1 / 2) ∧
      (∀ i, ({S | i ∈ S ∧ coeff maj S ≠ 0} : Finset (Finset (Fin 3))) = {{i}, univ} ∧
        inf i maj = coeff maj {i} ^ 2 + coeff maj univ ^ 2) ∧
      (∀ i, inf i maj = 1 / 2) ∧ totalInf maj = 3 / 2) ∧
    ((∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        changes δ maj = 1 / 2 * (1 - 3 / 4 * (1 - 2 * δ) - 1 / 4 * (1 - 2 * δ) ^ 3)) ∧
      changes 0.1 maj = 0.136 ∧
      ∀ i, changes 0.1 (fun x => sgn (x i)) = 0.1) := by
  have err (δ : ℝ) :
      changes δ maj = 1 / 2 * (1 - 3 / 4 * (1 - 2 * δ) - 1 / 4 * (1 - 2 * δ) ^ 3) := by
    rw [changes_eq δ maj_yesNo, maj_stab]; ring
  refine ⟨maj_eq, ⟨fun i => by simp [maj_coeff, co], by simp [maj_coeff, co], fun S h h' => ?_,
    fun i => (inf_formula i).2.2.1, (inf_formula 0).2.2.2, ?_⟩,
    ⟨fun x i j k => decides x, fun j k => prob_differ,
      fun i => ⟨(inf_formula i).1, (inf_formula i).2.1⟩, inf_count, ?_⟩,
    fun δ _ _ => err δ, ?_, fun i => ?_⟩
  · have h3 : #S ≠ 3 := fun e => h' (by rw [← card_eq_iff_eq_univ, e]; rfl)
    simp [maj_coeff, co, h, h3]
  · rw [sum_subsets]
    simp [maj_coeff, co]; norm_num
  · simp [totalInf, inf_count]; norm_num
  · rw [err]; norm_num
  · rw [changes_eq _ fun x => sgn_eq _, single_stab]; norm_num

end Arche.Lessons.Next.N13Boolean.MajorityOfThree
