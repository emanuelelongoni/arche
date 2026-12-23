import Arche.Lessons.Probabilistic.Shared
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Arche.Lessons.Probabilistic.JansonBounds
open Shared

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)

/-! ### The random set: Harris's inequality and conditioning -/

lemma weight_prod (R : Finset Ω) : weight p R = ∏ v, if v ∈ R then p v else 1 - p v := by
  rw [prod_ite, weight]
  congr 1
  · exact prod_congr (by ext; simp) fun _ _ => rfl
  · exact prod_congr (by ext; simp) fun _ _ => rfl

lemma weight_modular (R T : Finset Ω) :
    weight p R * weight p T ≤ weight p (R ⊓ T) * weight p (R ⊔ T) := by
  refine le_of_eq ?_
  simp only [weight_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  by_cases h : v ∈ R <;> by_cases h' : v ∈ T <;> simp [h, h', mul_comm]

lemma prob_not (A : Finset Ω → Prop) : prob p (fun R => ¬ A R) = 1 - prob p A := by
  have : prob p (fun R => ¬ A R) = mean p fun R => 1 - if A R then 1 else 0 := by
    unfold prob; congr 1; funext R; by_cases h : A R <;> simp [h]
  rw [this, mean_sub, mean_const, prob]

lemma prob_split (A B : Finset Ω → Prop) :
    prob p A = prob p (fun R => A R ∧ B R) + prob p (fun R => A R ∧ ¬ B R) := by
  rw [prob, prob, prob, ← mean_add]
  congr 1; funext R; by_cases h : A R <;> by_cases h' : B R <;> simp [h, h']

variable {p}

/-- Harris's inequality for the random set, for two increasing events. -/
lemma harris (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (A B : Finset Ω → Prop)
    (hA : ∀ R T, R ⊆ T → A R → A T) (hB : ∀ R T, R ⊆ T → B R → B T) :
    prob p A * prob p B ≤ prob p fun R => A R ∧ B R := by
  have mono (A : Finset Ω → Prop) (hA : ∀ R T, R ⊆ T → A R → A T) :
      Monotone fun R => if A R then (1 : ℝ) else 0 := by
    intro R T h
    by_cases a : A R
    · simp [a, hA R T h a]
    · simp only [a, ite_false]; split_ifs <;> norm_num
  have pos (A : Finset Ω → Prop) : 0 ≤ fun R => if A R then (1 : ℝ) else 0 := by
    intro R; simp only [Pi.zero_apply]; split_ifs <;> norm_num
  have := fkg _ _ (weight p) (fun R => weight_nonneg h0 h1 R) (pos A) (pos B) (mono A hA)
    (mono B hB) (weight_modular p)
  rw [total, one_mul] at this
  refine this.trans_eq ?_
  unfold prob mean
  refine sum_congr rfl fun R _ => ?_
  by_cases a : A R <;> by_cases b : B R <;> simp [a, b]

/-- An increasing event and a decreasing one. -/
lemma harris_mixed (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (A F : Finset Ω → Prop)
    (hA : ∀ R T, R ⊆ T → A R → A T) (hF : ∀ R T, R ⊆ T → F T → F R) :
    prob p (fun R => A R ∧ F R) ≤ prob p A * prob p F := by
  have h := harris h0 h1 A (fun R => ¬ F R) hA fun R T s a b => a (hF R T s b)
  rw [prob_not] at h
  linarith [prob_split p A F]

/-- Two decreasing events. -/
lemma harris_decreasing (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (E F : Finset Ω → Prop)
    (hE : ∀ R T, R ⊆ T → E T → E R) (hF : ∀ R T, R ⊆ T → F T → F R) :
    prob p E * prob p F ≤ prob p fun R => E R ∧ F R := by
  have h := harris_mixed h0 h1 (fun R => ¬ E R) F (fun R T s a b => a (hE R T s b)) hF
  rw [prob_not] at h
  have c := prob_split p F E
  have e1 : prob p (fun R => F R ∧ E R) = prob p fun R => E R ∧ F R := by
    congr 1; funext R; exact propext and_comm
  have e2 : prob p (fun R => F R ∧ ¬ E R) = prob p fun R => ¬ E R ∧ F R := by
    congr 1; funext R; exact propext and_comm
  rw [e1, e2] at c
  linarith

variable (p)
/-- Under the condition `S ⊆ R` the elements of `S` are in `R`, and the others are still
independent with their old probabilities. -/
def given (S : Finset Ω) : Ω → ℝ := fun v => if v ∈ S then 1 else p v

lemma given_eq (S : Finset Ω) (A : Finset Ω → Prop) :
    prob p (fun R => S ⊆ R ∧ A R) = (∏ v ∈ S, p v) * prob (given p S) A := by
  have e : ∏ v ∈ S, p v = ∏ v, if v ∈ S then p v else 1 := by simp
  have w (R : Finset Ω) : (∏ v ∈ S, p v) * weight (given p S) R =
      if S ⊆ R then weight p R else 0 := by
    rw [e, weight_prod, ← prod_mul_distrib]
    split_ifs with h
    · rw [weight_prod]
      refine prod_congr rfl fun v _ => ?_
      by_cases hv : v ∈ S
      · simp [given, hv, h hv]
      · simp [given, hv]
    · obtain ⟨v, hv, hR⟩ := not_subset.mp h
      exact prod_eq_zero (mem_univ v) (by simp [given, hv, hR])
  unfold prob mean
  rw [mul_sum]
  refine sum_congr rfl fun R _ => ?_
  rw [← mul_assoc, w]
  by_cases h : S ⊆ R <;> by_cases h' : A R <;> simp [h, h']

/-- The probability of an event that does not depend on `v` does not depend on `p v`. -/
lemma prob_single (q : Ω → ℝ) (v : Ω) (hq : ∀ u, u ≠ v → p u = q u) (F : Finset Ω → Prop)
    (hF : ∀ R, v ∉ R → (F R ↔ F (insert v R))) : prob p F = prob q F := by
  have key (p : Ω → ℝ) : prob p F = ∑ R ∈ (univ.erase v).powerset,
      (∏ u ∈ univ.erase v, if u ∈ R then p u else 1 - p u) * if F R then 1 else 0 := by
    unfold prob mean
    rw [← powerset_univ, ← insert_erase (mem_univ v), sum_powerset_insert (notMem_erase _ _),
      ← sum_add_distrib, insert_erase (mem_univ v)]
    refine sum_congr rfl fun R hR => ?_
    have hv : v ∉ R := fun h => (mem_erase.mp (mem_powerset.mp hR h)).1 rfl
    have w1 : weight p R = (1 - p v) *
        ∏ u ∈ univ.erase v, if u ∈ R then p u else 1 - p u := by
      rw [weight_prod, ← mul_prod_erase univ _ (mem_univ v)]; simp [hv]
    have w2 : weight p (insert v R) = p v *
        ∏ u ∈ univ.erase v, if u ∈ R then p u else 1 - p u := by
      rw [weight_prod, ← mul_prod_erase univ _ (mem_univ v)]
      congr 1
      · simp
      · exact prod_congr rfl fun u hu => by simp [(mem_erase.mp hu).1]
    rw [w1, w2]
    by_cases h : F R
    · simp only [h, (hF R hv).mp h, ite_true]; ring
    · have h' : ¬ F (insert v R) := fun a => h ((hF R hv).mpr a)
      simp only [h, h', ite_false]; ring
  rw [key p, key q]
  refine sum_congr rfl fun R _ => ?_
  congr 1
  exact prod_congr rfl fun u hu => by rw [hq u (mem_erase.mp hu).1]

/-- An event that does not depend on the elements of `S` is independent of `S ⊆ R`. -/
lemma given_outside (S : Finset Ω) (F : Finset Ω → Prop)
    (hF : ∀ v ∈ S, ∀ R, v ∉ R → (F R ↔ F (insert v R))) : prob (given p S) F = prob p F := by
  induction S using Finset.induction_on with
  | empty => rw [show given p ∅ = p by funext v; simp [given]]
  | @insert v S hv ih =>
    rw [← ih fun u hu => hF u (mem_insert_of_mem hu)]
    refine prob_single _ _ v (fun u hu => ?_) F (hF v (mem_insert_self _ _))
    simp [given, hu]

/-! ### The events `B i` -/

variable {κ : Type*} (S : κ → Finset Ω)

/-- The event `B i` that `S i` is contained in the random set. -/
def B (i : κ) (R : Finset Ω) : Prop := S i ⊆ R

/-- No event `B j` with `j ∈ J` happens. -/
def None (J : Finset κ) (R : Finset Ω) : Prop := ∀ j ∈ J, ¬ B S j R

omit [Fintype Ω] in
lemma none_decreasing (J : Finset κ) (R T : Finset Ω) (h : R ⊆ T) (hT : None S J T) :
    None S J R := fun j hj hR => hT j hj (Subset.trans hR h)

variable {p}

lemma prob_nonneg (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (A : Finset Ω → Prop) :
    0 ≤ prob p A :=
  sum_nonneg fun R _ => mul_nonneg (weight_nonneg h0 h1 R) (by beta_reduce; split_ifs <;> norm_num)

/-- Step 1. The lower bound. -/
lemma step1 (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (J : Finset κ) :
    ∏ i ∈ J, (1 - prob p (B S i)) ≤ prob p (None S J) := by
  induction J using Finset.induction_on with
  | empty => simp [None, prob, mean_const]
  | @insert i J hi ih =>
    have e : None S (insert i J) = fun R => ¬ B S i R ∧ None S J R := by
      funext R; simp [None]
    rw [prod_insert hi, e]
    refine le_trans ?_ (harris_decreasing h0 h1 _ _
      (fun R T h a b => a (Subset.trans b h)) (none_decreasing S J))
    rw [prob_not]
    refine mul_le_mul_of_nonneg_left ih ?_
    rw [← prob_not]
    exact prob_nonneg h0 h1 _

/-- The indices in `J` whose sets overlap `S i`. -/
def overlap (i : κ) (J : Finset κ) : Finset κ := J.filter fun j => ¬ Disjoint (S i) (S j)

/-- Step 2, multiplied by the probability of the condition. -/
lemma step2 (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (i : κ) (J : Finset κ) :
    (prob p (B S i) - ∑ j ∈ overlap S i J, prob p (fun R => B S i R ∧ B S j R)) *
      prob p (None S J) ≤ prob p (fun R => B S i R ∧ None S J R) := by
  let F := None S (J.filter fun j => Disjoint (S i) (S j))
  let E := None S (overlap S i J)
  have hN R : None S J R ↔ F R ∧ E R := by
    simp only [F, E, None, overlap, mem_filter]
    constructor
    · exact fun h => ⟨fun j hj => h j hj.1, fun j hj => h j hj.1⟩
    · rintro ⟨h, h'⟩ j hj
      by_cases d : Disjoint (S i) (S j)
      · exact h j ⟨hj, d⟩
      · exact h' j ⟨hj, d⟩
  have g0 v : 0 ≤ given p (S i) v := by unfold given; split_ifs <;> [norm_num; exact h0 v]
  have g1 v : given p (S i) v ≤ 1 := by unfold given; split_ifs <;> [norm_num; exact h1 v]
  have b0 : 0 ≤ ∏ v ∈ S i, p v := prod_nonneg fun v _ => h0 v
  -- `B i` and `F` depend on disjoint sets of elements
  have outside : prob (given p (S i)) F = prob p F := by
    refine given_outside p (S i) F fun v hv R _ => forall₂_congr fun j hj => not_congr ?_
    have hvj : v ∉ S j := disjoint_left.mp (mem_filter.mp hj).2 hv
    exact (subset_insert_iff_of_notMem hvj).symm
  have indep : prob p (fun R => B S i R ∧ F R) = prob p (B S i) * prob p F := by
    rw [show prob p (B S i) = ∏ v ∈ S i, p v from contains p (S i), ← outside]
    exact given_eq p (S i) F
  -- Harris's inequality for the conditional probability
  have each (j : κ) : prob p (fun R => (B S i R ∧ F R) ∧ B S j R) ≤
      prob p (fun R => B S i R ∧ B S j R) * prob p F := by
    have e1 : prob p (fun R => (B S i R ∧ F R) ∧ B S j R) =
        prob p (fun R => S i ⊆ R ∧ (B S j R ∧ F R)) := by
      congr 1; funext R; simp only [B, eq_iff_iff]; tauto
    rw [e1, given_eq, show prob p (fun R => B S i R ∧ B S j R) = _ from given_eq p (S i) (B S j),
      mul_assoc, ← outside]
    exact mul_le_mul_of_nonneg_left (harris_mixed g0 g1 (B S j) F
      (fun R T h a => Subset.trans a h) (none_decreasing S _)) b0
  have union : prob p (fun R => (B S i R ∧ F R) ∧ ¬ E R) ≤
      ∑ j ∈ overlap S i J, prob p (fun R => (B S i R ∧ F R) ∧ B S j R) := by
    unfold prob
    rw [← mean_sum]
    refine mean_mono h0 h1 fun R => ?_
    split_ifs with h
    · obtain ⟨hR, hE⟩ := h
      simp only [E, None, not_forall, not_not] at hE
      obtain ⟨j, hj, hB⟩ := hE
      refine le_trans ?_ (single_le_sum (fun k _ => ?_) hj)
      · simp [hR, hB]
      · beta_reduce; split_ifs <;> norm_num
    · exact sum_nonneg fun k _ => by split_ifs <;> norm_num
  have split := prob_split p (fun R => B S i R ∧ F R) E
  have e : prob p (fun R => B S i R ∧ None S J R) = prob p (fun R => (B S i R ∧ F R) ∧ E R) := by
    congr 1; funext R; rw [hN, and_assoc]
  have sums : ∑ j ∈ overlap S i J, prob p (fun R => (B S i R ∧ F R) ∧ B S j R) ≤
      (∑ j ∈ overlap S i J, prob p (fun R => B S i R ∧ B S j R)) * prob p F := by
    rw [sum_mul]; exact sum_le_sum fun j _ => each j
  have main : (prob p (B S i) - ∑ j ∈ overlap S i J, prob p (fun R => B S i R ∧ B S j R)) *
      prob p F ≤ prob p (fun R => B S i R ∧ None S J R) := by
    rw [e, sub_mul]; linarith
  have less : prob p (None S J) ≤ prob p F := prob_mono h0 h1 fun R h => ((hN R).mp h).1
  rcases le_total 0 (prob p (B S i) -
      ∑ j ∈ overlap S i J, prob p (fun R => B S i R ∧ B S j R)) with h | h
  · exact (mul_le_mul_of_nonneg_left less h).trans main
  · exact (mul_nonpos_of_nonpos_of_nonneg h (prob_nonneg h0 h1 _)).trans (prob_nonneg h0 h1 _)

variable (p) in
/-- The sum of the probabilities of the events with indices in `J`. -/
def mu (J : Finset κ) : ℝ := ∑ i ∈ J, prob p (B S i)

variable (p) in
/-- The sum over the ordered pairs of different indices in `J` whose sets overlap. -/
def delta (J : Finset κ) : ℝ :=
  ∑ z ∈ (J ×ˢ J).filter (fun z => z.1 ≠ z.2 ∧ ¬ Disjoint (S z.1) (S z.2)),
    prob p (fun R => B S z.1 R ∧ B S z.2 R)

/-- Each pair with the new index occurs twice among the ordered pairs. -/
lemma delta_insert (i : κ) (J : Finset κ) (hi : i ∉ J) :
    delta p S (insert i J) =
      delta p S J + 2 * ∑ j ∈ overlap S i J, prob p (fun R => B S i R ∧ B S j R) := by
  have comm (i j : κ) : prob p (fun R => B S i R ∧ B S j R) =
      prob p (fun R => B S j R ∧ B S i R) := by
    congr 1; funext R; exact propext and_comm
  unfold delta overlap
  simp only [sum_filter, sum_product, sum_insert hi]
  rw [sum_add_distrib]
  have a : ∑ j ∈ J, (if i ≠ j ∧ ¬ Disjoint (S i) (S j) then
      prob p (fun R => B S i R ∧ B S j R) else 0) =
      ∑ j ∈ J, if ¬ Disjoint (S i) (S j) then prob p (fun R => B S i R ∧ B S j R) else 0 :=
    sum_congr rfl fun j hj => by
      have : i ≠ j := by rintro rfl; exact hi hj
      simp [this]
  have b : ∑ j ∈ J, (if j ≠ i ∧ ¬ Disjoint (S j) (S i) then
      prob p (fun R => B S j R ∧ B S i R) else 0) =
      ∑ j ∈ J, if ¬ Disjoint (S i) (S j) then prob p (fun R => B S i R ∧ B S j R) else 0 :=
    sum_congr rfl fun j hj => by
      have : j ≠ i := by rintro rfl; exact hi hj
      have d : Disjoint (S j) (S i) ↔ Disjoint (S i) (S j) := disjoint_comm
      rw [comm i j]; simp [this, d]
  rw [a, b]
  simp
  ring

/-- Step 3. The upper bound, by avoiding the events one by one. -/
lemma step3 (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (J : Finset κ) :
    prob p (None S J) ≤ Real.exp (-mu p S J + delta p S J / 2) := by
  induction J using Finset.induction_on with
  | empty => simp [None, prob, mean_const, mu, delta]
  | @insert i J hi ih =>
    have e : prob p (None S (insert i J)) =
        prob p (None S J) - prob p (fun R => B S i R ∧ None S J R) := by
      have := prob_split p (None S J) (B S i)
      have e1 : prob p (fun R => None S J R ∧ B S i R) = prob p fun R => B S i R ∧ None S J R := by
        congr 1; funext R; exact propext and_comm
      have e2 : prob p (fun R => None S J R ∧ ¬ B S i R) = prob p (None S (insert i J)) := by
        congr 1; funext R; simp [None, and_comm]
      rw [e1, e2] at this; linarith
    set s := ∑ j ∈ overlap S i J, prob p (fun R => B S i R ∧ B S j R) with hs
    have two := step2 S h0 h1 i J
    rw [← hs] at two
    have exponent : -mu p S (insert i J) + delta p S (insert i J) / 2 =
        (-mu p S J + delta p S J / 2) + (-(prob p (B S i) - s)) := by
      rw [delta_insert S i J hi, mu, sum_insert hi, ← mu]; ring
    rw [exponent, Real.exp_add, e]
    calc _ ≤ prob p (None S J) * (1 - (prob p (B S i) - s)) := by linarith
      _ ≤ prob p (None S J) * Real.exp (-(prob p (B S i) - s)) :=
        mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (prob_nonneg h0 h1 _)
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le

/-- comb.probabilistic.janson.proof, the two bounds. -/
theorem bounds [Fintype κ] (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) :
    ∏ i, (1 - prob p (B S i)) ≤ prob p (fun R => ∀ i, ¬ S i ⊆ R) ∧
      prob p (fun R => ∀ i, ¬ S i ⊆ R) ≤
        Real.exp (-∑ i, prob p (B S i) + (∑ z ∈ (univ : Finset (κ × κ)).filter
          (fun z => z.1 ≠ z.2 ∧ ¬ Disjoint (S z.1) (S z.2)),
            prob p (fun R => S z.1 ⊆ R ∧ S z.2 ⊆ R)) / 2) := by
  have e : None S univ = fun R => ∀ i, ¬ S i ⊆ R := by funext R; simp [None, B]
  rw [← e]
  refine ⟨step1 S h0 h1 univ, (step3 S h0 h1 univ).trans_eq ?_⟩
  rw [mu, delta, univ_product_univ]
  rfl

end Arche.Lessons.Probabilistic.JansonBounds
