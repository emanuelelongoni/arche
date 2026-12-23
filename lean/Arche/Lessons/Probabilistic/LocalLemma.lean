import Arche.Lessons.FiniteChance.LocalLemma

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.LocalLemma
open Arche.Lessons.FiniteChance Arche.Lessons.FiniteChance.LocalLemma

variable {Ω : Type} [Fintype Ω] (P : Space.Law Ω) {ι : Type*} (A : ι → Finset Ω)

/-- `F` is formed from the events `A j` with `j ∈ T`: whether a point lies in `F` is determined
by the events `A j`, `j ∈ T`, in which it lies. -/
def FormedFrom (T : Set ι) (F : Finset Ω) : Prop :=
  ∀ x y, (∀ j ∈ T, x ∈ A j ↔ y ∈ A j) → (x ∈ F ↔ y ∈ F)

/-- `A i` is independent of every event formed from the `A j` with `j ∉ D i ∪ {i}`. -/
def Dependencies (D : ι → Finset ι) : Prop :=
  ∀ i, i ∉ D i ∧ ∀ F, FormedFrom A {j | j ∉ D i ∧ j ≠ i} F →
    mass P (A i ∩ F) = mass P (A i) * mass P F

/-- The conditional probability `P(E | B)`. -/
def cond (E B : Finset Ω) : ℝ := mass P (E ∩ B) / mass P B

lemma massNonneg (E : Finset Ω) : 0 ≤ mass P E := sum_nonneg fun x _ => P.pos x

/-- `P(B_{S ∪ {j}}) = P(B_S) (1 - P(A_j | B_S))`. -/
lemma avoidInsert (S : Finset ι) (j : ι) (h : 0 < mass P (avoid A S)) :
    mass P (avoid A (insert j S)) = mass P (avoid A S) * (1 - cond P (A j) (avoid A S)) := by
  rw [remove, cond]
  field_simp

/-- Step 1, by induction on the size of `S`. -/
lemma step1 (D : ι → Finset ι) (hD : Dependencies P A D) (x : ι → ℝ)
    (x0 : ∀ i, 0 ≤ x i) (x1 : ∀ i, x i < 1)
    (hx : ∀ i, mass P (A i) ≤ x i * ∏ j ∈ D i, (1 - x j)) (S : Finset ι) :
    0 < mass P (avoid A S) ∧ ∀ i ∉ S, cond P (A i) (avoid A S) ≤ x i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  -- one more avoided event costs at most the factor `1 - x j`
  have factor (T : Finset ι) (j : ι) (hj : j ∉ T) (h : insert j T ⊆ S) :
      (1 - x j) * mass P (avoid A T) ≤ mass P (avoid A (insert j T)) := by
    obtain ⟨pos, bound⟩ := ih T (lt_of_lt_of_le (ssubset_insert hj) h)
    rw [avoidInsert P A T j pos, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [bound j hj]) pos.le
  have positive : 0 < mass P (avoid A S) := by
    rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · simp [h, avoid, mass, P.total]
    have e := factor (S.erase j) j (notMem_erase _ _) (by simp [hj])
    rw [insert_erase hj] at e
    exact lt_of_lt_of_le
      (mul_pos (sub_pos.mpr (x1 j)) (ih _ (erase_ssubset hj)).1) e
  refine ⟨positive, fun i hi => ?_⟩
  let S₁ := S ∩ D i
  let S₂ := S \ D i
  have join : S₁ ∪ S₂ = S := by ext; simp [S₁, S₂]
  have sub : S₂ ⊆ S := sdiff_subset
  -- the numerator
  have numerator : mass P (A i ∩ avoid A S) ≤ mass P (A i) * mass P (avoid A S₂) := by
    rw [← (hD i).2 (avoid A S₂)]
    · refine monoProb P (inter_subset_inter (Subset.refl _) fun y hy => ?_)
      simp only [avoid, mem_filter, mem_univ, true_and] at hy ⊢
      exact fun j hj => hy j (sub hj)
    · intro y z hyz
      simp only [avoid, mem_filter, mem_univ, true_and]
      refine forall₂_congr fun j hj => not_congr (hyz j ⟨(mem_sdiff.mp hj).2, ?_⟩)
      rintro rfl
      exact hi (sub hj)
  -- the denominator, a product over the elements of `S₁` taken one after another
  have denominator (U : Finset ι) (hU : U ⊆ S₁) :
      (∏ j ∈ U, (1 - x j)) * mass P (avoid A S₂) ≤ mass P (avoid A (U ∪ S₂)) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert j U hj rec =>
      obtain ⟨hj₁, hU₁⟩ := insert_subset_iff.mp hU
      rw [prod_insert hj, mul_assoc, insert_union]
      refine (mul_le_mul_of_nonneg_left (rec hU₁) (sub_pos.mpr (x1 j)).le).trans (factor _ _ ?_ ?_)
      · simp [hj, S₂, (mem_inter.mp hj₁).2]
      · rw [← insert_union]
        exact (union_subset_union hU (Subset.refl _)).trans join.subset
  have den := denominator S₁ (Subset.refl _)
  rw [join] at den
  have fewer : ∏ j ∈ D i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) :=
    prod_le_prod_of_subset_of_le_one₀ inter_subset_right
      (fun j _ => (sub_pos.mpr (x1 j)).le) (fun j _ _ => by linarith [x0 j])
  rw [cond, div_le_iff₀ positive]
  calc _ ≤ mass P (A i) * mass P (avoid A S₂) := numerator
    _ ≤ (x i * ∏ j ∈ S₁, (1 - x j)) * mass P (avoid A S₂) :=
      mul_le_mul_of_nonneg_right
        ((hx i).trans (mul_le_mul_of_nonneg_left fewer (x0 i))) (massNonneg P _)
    _ ≤ x i * mass P (avoid A S) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left den (x0 i)

/-- Step 2. The probability of avoiding all events is a product of conditional ones. -/
lemma step2 [Fintype ι] (D : ι → Finset ι) (hD : Dependencies P A D) (x : ι → ℝ)
    (x0 : ∀ i, 0 ≤ x i) (x1 : ∀ i, x i < 1)
    (hx : ∀ i, mass P (A i) ≤ x i * ∏ j ∈ D i, (1 - x j)) :
    ∏ i, (1 - x i) ≤ mass P (avoid A univ) := by
  have all (S : Finset ι) : ∏ i ∈ S, (1 - x i) ≤ mass P (avoid A S) := by
    induction S using Finset.induction_on with
    | empty => simp [avoid, mass, P.total]
    | @insert j S hj rec =>
      obtain ⟨pos, bound⟩ := step1 P A D hD x x0 x1 hx S
      rw [prod_insert hj, avoidInsert P A S j pos, mul_comm]
      exact mul_le_mul rec (by linarith [bound j hj]) (sub_pos.mpr (x1 j)).le pos.le
  exact all univ

/-- `∏ (1 - y j) ≥ 1 - ∑ y j` for numbers in `[0, 1]`. -/
lemma oneSub (S : Finset ι) (y : ι → ℝ) (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ 1) :
    1 - ∑ j ∈ S, y j ≤ ∏ j ∈ S, (1 - y j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj rec =>
    rw [prod_insert hj, sum_insert hj]
    have := mul_le_mul_of_nonneg_left rec (sub_nonneg.mpr (h1 j))
    have t := mul_nonneg (h0 j) (sum_nonneg fun i (_ : i ∈ S) => h0 i)
    linarith

/-- comb.probabilistic.local-lemma.proof. The bound with weights, and the sufficient condition
with the weights `2 P(A i)`. -/
theorem localLemma [Fintype ι] (D : ι → Finset ι) (hD : Dependencies P A D) :
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i < 1) →
      (∀ i, mass P (A i) ≤ x i * ∏ j ∈ D i, (1 - x j)) →
      ∏ i, (1 - x i) ≤ mass P (avoid A univ)) ∧
    ((∀ i, ∑ j ∈ D i, mass P (A j) ≤ 1 / 4) → (∀ i, mass P (A i) ≤ 1 / 4) →
      (∀ i, mass P (A i) ≤ 2 * mass P (A i) * ∏ j ∈ D i, (1 - 2 * mass P (A j))) ∧
      ∏ i, (1 - 2 * mass P (A i)) ≤ mass P (avoid A univ) ∧ 0 < mass P (avoid A univ)) := by
  refine ⟨step2 P A D hD, fun hs hq => ?_⟩
  have x0 i : 0 ≤ 2 * mass P (A i) := by linarith [massNonneg P (A i)]
  have x1 i : 2 * mass P (A i) < 1 := by linarith [hq i]
  have cond i : mass P (A i) ≤ 2 * mass P (A i) * ∏ j ∈ D i, (1 - 2 * mass P (A j)) := by
    have h := oneSub (D i) (fun j => 2 * mass P (A j)) x0 fun j => (x1 j).le
    rw [← mul_sum] at h
    have : (1 : ℝ) / 2 ≤ ∏ j ∈ D i, (1 - 2 * mass P (A j)) := by linarith [hs i]
    nlinarith [mul_le_mul_of_nonneg_left this (x0 i)]
  have bound := step2 P A D hD _ x0 x1 cond
  exact ⟨cond, bound, lt_of_lt_of_le (prod_pos fun i _ => by linarith [x1 i]) bound⟩

end Arche.Lessons.Probabilistic.LocalLemma
