import Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand2.Plans

noncomputable section
namespace Arche.Lessons.Astra.ProbEvidence3.Plans
open Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand2.Plans
open Finset MeasureTheory

abbrev Θ := Set.Ioo (0 : ℝ) 1
def half : Θ := ⟨1/2, by norm_num⟩

/-- Independent coin tosses, specified by their finite cylinder probabilities. -/
def Coin (θ : Θ) (P : Measure Tosses) : Prop :=
  ∀ n : ℕ, ∀ s ⊆ range n,
    P.real {x | tails x n = s} = (θ:ℝ)^(n-s.card) * (1-(θ:ℝ))^s.card

lemma fair {P : Measure Tosses} (h : Coin half P) : Fair P := by
  intro n s hs
  have hc : s.card ≤ n := by simpa using card_le_card hs
  rw [h n s hs]
  change (1/2 : ℝ)^(n-s.card) * (1-1/2 : ℝ)^s.card = _
  rw [show (1-1/2 : ℝ) = 1/2 by norm_num, ← pow_add, Nat.sub_add_cancel hc, div_pow, one_pow]

def counts : Set Tosses := {x | (tails x 12).card = 3}
def full : Set Tosses := {x | x ∈ counts ∧ x 11 = false}
def stopped : Set Tosses := {x | (tails x 11).card = 2 ∧ x 11 = false}

lemma next_tail {x : Tosses} (h : x 11 = false) : tails x 12 = insert 11 (tails x 11) := by
  unfold tails
  rw [show 12 = 11+1 from rfl, range_add_one, filter_insert]
  simp [h]

lemma report : full = stopped := by
  ext x
  by_cases hx : x 11 = false
  · have hn : 11 ∉ tails x 11 := by simp [tails]
    simp [full,counts,stopped,hx,next_tail hx,card_insert_of_notMem hn]
  · simp [full,stopped,hx]

lemma measurable_tails (n : ℕ) (s : Finset ℕ) : MeasurableSet {x : Tosses | tails x n = s} := by
  have E : {x : Tosses | tails x n = s} = ⋂ i : ℕ, {x : Tosses | i ∈ tails x n ↔ i ∈ s} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff]
  rw [E]
  apply MeasurableSet.iInter
  intro i
  by_cases h : i ∈ s <;> by_cases q : i < n <;> simp [tails,h,q] <;> measurability

lemma mass (P : Measure Tosses) [IsProbabilityMeasure P] (n k : ℕ) (A : Set Tosses)
    (ma : MeasurableSet A) (v : ℝ)
    (hv : ∀ s ⊆ range n, s.card = k → P.real ({x | tails x n = s} ∩ A) = v) :
    P.real {x | (tails x n).card = k ∧ x ∈ A} = (n.choose k : ℝ) * v := by
  let f := fun s => {x | tails x n = s} ∩ A
  have eq : {x | (tails x n).card = k ∧ x ∈ A} = ⋃ s ∈ (range n).powersetCard k, f s := by
    ext x
    have h : tails x n ⊆ range n := filter_subset _ _
    simp [f,h, and_assoc]
  have hd : Set.PairwiseDisjoint (↑((range n).powersetCard k)) f := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi.1) hj.1)
  have he (s) (hs : s ∈ (range n).powersetCard k) : P.real (f s) = v :=
    hv s (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2
  rw [eq,measureReal_biUnion_finset hd (fun s _ => (measurable_tails n s).inter ma),
    sum_congr rfl he, sum_const]
  simp [nsmul_eq_mul]

def kernel (θ : Θ) := (θ:ℝ)^9 * (1-(θ:ℝ))^3

lemma likelihood {P : Measure Tosses} [IsProbabilityMeasure P] {θ : Θ} (h : Coin θ P) :
    (∀ s ⊆ range 12, s.card = 3 → P.real {x | tails x 12 = s} = kernel θ) ∧
    P.real counts = 220 * kernel θ ∧ P.real stopped = 55 * kernel θ ∧
    P.real full = 55 * kernel θ := by
  have single (s : Finset ℕ) (hs : s ⊆ range 12) (hc : s.card = 3) :
      P.real {x | tails x 12 = s} = kernel θ := by rw [h 12 s hs,hc]; rfl
  have H := mass P 12 3 Set.univ MeasurableSet.univ (kernel θ)
    (fun s hs hc => by rw [Set.inter_univ]; exact single s hs hc)
  have H' := mass P 11 2 {x | x 11 = false} (by measurability) (kernel θ)
  have hstop : P.real stopped = 55 * kernel θ := by
    rw [show (55:ℝ) = (Nat.choose 11 2 : ℝ) by norm_num [Nat.choose]]
    apply H'
    intro s hs hc
    have no : 11 ∉ s := fun h => (lt_irrefl 11) (mem_range.mp (hs h))
    have ev : {x | tails x 11 = s} ∩ {x | x 11 = false} =
        {x | tails x 12 = insert 11 s} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl,hx⟩
        exact next_tail hx
      · intro e
        have hx : x 11 = false := (mem_filter.mp
          (show 11 ∈ tails x 12 by rw [e]; simp)).2
        rw [next_tail hx] at e
        have g := congrArg (fun z : Finset ℕ => z.erase 11) e
        have hx' : 11 ∉ tails x 11 := by simp [tails]
        exact ⟨by simpa [hx',no] using g,hx⟩
    rw [ev]
    apply single
    · exact insert_subset (by simp) (hs.trans (range_mono (by decide)))
    · rw [card_insert_of_notMem no,hc]
  rw [report]
  refine ⟨single,?_,hstop,hstop⟩
  simpa [counts,show Nat.choose 12 3 = 220 by decide] using H

/-- The Bayes formula for the posterior of a set, with the prior as reference law. -/
def posterior (π : Measure Θ) (L : Θ → ℝ) (A : Set Θ) :=
  (∫ θ in A, L θ ∂π) / (∫ θ, L θ ∂π)

lemma positive (π : Measure Θ) [IsProbabilityMeasure π] : 0 < ∫ θ, kernel θ ∂π := by
  have pos (θ : Θ) : 0 < kernel θ :=
    mul_pos (pow_pos θ.property.1 _) (pow_pos (sub_pos.mpr θ.property.2) _)
  have int : Integrable kernel π := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold kernel; fun_prop) (.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (pos θ).le]
    exact (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr θ.property.2.le) 3)
      (pow_le_one₀ θ.property.1.le θ.property.2.le (n := 9))).trans
      (pow_le_one₀ (sub_nonneg.mpr θ.property.2.le) (sub_le_self _ θ.property.1.le) (n := 3))
  have hs : Function.support kernel = Set.univ :=
    Set.eq_univ_of_forall (fun θ => (pos θ).ne')
  rw [integral_pos_iff_support_of_nonneg (fun θ => (pos θ).le) int,hs,measure_univ]
  exact zero_lt_one

lemma cancel (π : Measure Θ) [IsProbabilityMeasure π] (L : Θ → ℝ)
    {c : ℝ} (hc : 0 < c) (h : ∀ θ, L θ = c * kernel θ) :
    (0 < ∫ θ, L θ ∂π) ∧ posterior π L = posterior π kernel := by
  rw [funext h,integral_const_mul]
  refine ⟨mul_pos hc (positive π),?_⟩
  funext A
  unfold posterior
  rw [integral_const_mul,integral_const_mul,mul_div_mul_left _ _ hc.ne']

theorem two_plans (P : Θ → Measure Tosses) [∀ θ, IsProbabilityMeasure (P θ)]
    (hp : ∀ θ, Coin θ (P θ)) (π : Measure Θ) [IsProbabilityMeasure π] :
    let fixed := (P half).real {x | 9 ≤ (heads x 12).card}
    let untilThird := (P half).real {x | beforeThird x}
    let L := fun A θ => (P θ).real A
    (∀ x, beforeThird x ↔ (tails x 11).card ≤ 2) ∧
    fixed = 299/4096 ∧ untilThird = 67/2048 ∧
    (0.0729 < fixed ∧ fixed < 0.0730) ∧ (0.0327 < untilThird ∧ untilThird < 0.0328) ∧
    ¬ fixed < 0.05 ∧ untilThird < 0.05 ∧
    full = stopped ∧
    (∀ θ, (∀ s ⊆ range 12, s.card = 3 → L {x | tails x 12 = s} θ = kernel θ) ∧
      L counts θ = 220 * kernel θ ∧ L stopped θ = 55 * kernel θ ∧
      L full θ = 55 * kernel θ) ∧
    (0 < ∫ θ, L counts θ ∂π) ∧ (0 < ∫ θ, L stopped θ ∂π) ∧
    posterior π (L counts) = posterior π (L stopped) ∧
    posterior π (L full) = posterior π (L stopped) ∧
    posterior π (L stopped) = posterior π kernel := by
  intro fixed untilThird L
  obtain ⟨stop,_,_,ha,hb⟩ := same_tosses_two_plans (P half) (fair (hp half))
  obtain ⟨hc,ec⟩ := cancel π (L counts) (c := 220) (by norm_num)
    (fun θ => (likelihood (hp θ)).2.1)
  obtain ⟨hs,es⟩ := cancel π (L stopped) (c := 55) (by norm_num)
    (fun θ => (likelihood (hp θ)).2.2.1)
  refine ⟨stop,ha,hb,?_,?_,?_,?_,report,fun θ => likelihood (hp θ),hc,hs,
    ec.trans es.symm, by rw [report],es⟩
  all_goals norm_num [fixed,untilThird,ha,hb]

end Arche.Lessons.Astra.ProbEvidence3.Plans
