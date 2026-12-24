import Arche.Lessons.Concentration.Differences

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
namespace Arche.Lessons.Concentration.EmptyBins

variable {m n : ℕ}

/-- The boxes that stay empty when the `i`-th ball lies in the box `x i`. -/
def empty (x : Fin m → Fin n) : Finset (Fin n) := Finset.univ.filter fun b => ∀ i, x i ≠ b

/-- Moving one ball makes at most one more box empty. -/
lemma move {x y : Fin m → Fin n} {i : Fin m} (h : ∀ j, j ≠ i → x j = y j) :
    ((empty y).card : ℝ) ≤ (empty x).card + 1 := by
  have : empty y ⊆ insert (x i) (empty x) := by
    intro b hb
    simp only [empty, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    by_contra hc
    push Not at hc
    obtain ⟨hc, j, hj⟩ := hc
    by_cases e : j = i
    · exact hc (e ▸ hj).symm
    · exact hb j (h j e ▸ hj)
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Fin m → Ω → Fin n}

/-- The number of empty boxes. -/
def Z (X : Fin m → Ω → Fin n) (ω : Ω) : ℝ := (empty fun i => X i ω).card

/-- x.prob.concentration.empty-bins.solution, step 1: the mean. -/
theorem mean (hX : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (even : ∀ i b, P.real {ω | X i ω = b} = 1 / n) :
    ∫ ω, Z X ω ∂P = n * (1 - 1 / (n : ℝ)) ^ m := by
  have set (b : Fin n) : {ω | ∀ i, X i ω ≠ b} = ⋂ i ∈ Finset.univ, X i ⁻¹' {b}ᶜ := by
    ext ω; simp
  have ms (i : Fin m) (b : Fin n) : MeasurableSet (X i ⁻¹' {b}) := hX i (measurableSet_singleton b)
  have ms' (b : Fin n) : MeasurableSet {ω | ∀ i, X i ω ≠ b} := by
    rw [set]; exact Finset.measurableSet_biInter _ fun i _ => (ms i b).compl
  have one (b : Fin n) : P.real {ω | ∀ i, X i ω ≠ b} = (1 - 1 / (n : ℝ)) ^ m := by
    rw [set, measureReal_def, ind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ => {b}ᶜ) (fun i _ => (measurableSet_singleton b).compl), ENNReal.toReal_prod]
    have (i : Fin m) : (P (X i ⁻¹' {b}ᶜ)).toReal = 1 - 1 / (n : ℝ) := by
      rw [preimage_compl, ← measureReal_def, probReal_compl_eq_one_sub (ms i b), ← even i b]; rfl
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have sum (ω : Ω) : Z X ω = ∑ b, {ω | ∀ i, X i ω ≠ b}.indicator (fun _ => (1 : ℝ)) ω := by
    simp [Z, empty, Set.indicator]
  simp_rw [sum]
  rw [integral_finsetSum _ fun b _ => (integrable_const 1).indicator (ms' b)]
  simp_rw [integral_indicator_const _ (ms' _), one]
  simp

/-- x.prob.concentration.empty-bins.solution, step 2: the deviation from the mean. -/
theorem deviation (hX : ∀ i, Measurable (X i)) (ind : iIndepFun X P) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ |Z X ω - ∫ ω, Z X ω ∂P|} ≤ 2 * exp (-2 * r ^ 2 / m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine measureReal_le_one.trans ?_
    simp
  let f : (Fin m → Fin n) → ℝ := fun x => (empty x).card
  have fm : Measurable f := measurable_of_finite f
  have bd (x) : |f x| ≤ n := by
    simp only [f, Nat.abs_cast]
    exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin n).le
  have change (i : Fin m) (x y : Fin m → Fin n) (h : ∀ j, j ≠ i → x j = y j) :
      |f x - f y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [move h, move fun j hj => (h j hj).symm]
  have sum : ∑ _i : Fin m, (1 : ℝ) ^ 2 = m := by simp
  have pos : 0 < ∑ _i : Fin m, (1 : ℝ) ^ 2 := by rw [sum]; exact_mod_cast hm
  have up := Differences.mcdiarmid hX ind fm ⟨n, bd⟩ change pos hr
  have down := Differences.mcdiarmid hX ind fm.neg ⟨n, fun x => by simpa using bd x⟩
    (fun i x y h => by
      simpa [abs_sub_comm, neg_add_eq_sub] using change i x y h) pos hr
  rw [sum] at up down
  have cover : {ω | r ≤ |Z X ω - ∫ ω, Z X ω ∂P|} ⊆
      {ω | r ≤ f (fun i => X i ω) - ∫ ω, f (fun i => X i ω) ∂P} ∪
      {ω | r ≤ (-f) (fun i => X i ω) - ∫ ω, (-f) (fun i => X i ω) ∂P} := by
    intro ω hω
    simp only [mem_union, mem_ofPred_eq, Pi.neg_apply, integral_neg] at hω ⊢
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · refine Or.inr (h.trans (le_of_eq ?_)); simp only [Z, f]; ring
  refine (measureReal_mono cover).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- x.prob.concentration.empty-bins.solution. -/
theorem solution (hX : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (even : ∀ i b, P.real {ω | X i ω = b} = 1 / n) :
    ∫ ω, Z X ω ∂P = n * (1 - 1 / (n : ℝ)) ^ m ∧
      ∀ r, 0 ≤ r → P.real {ω | r ≤ |Z X ω - ∫ ω, Z X ω ∂P|} ≤ 2 * exp (-2 * r ^ 2 / m) :=
  ⟨mean hX ind even, fun _ hr => deviation hX ind hr⟩

end Arche.Lessons.Concentration.EmptyBins
