import Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Logistic

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Fifth
open Real Logistic
open scoped RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)

def sample (x : ℝ) (y : Bool) : Fin 5 → E :=
  ![!₂[-1,-1],!₂[-1,-2],!₂[1,3],!₂[1,4],if y then !₂[1,x] else !₂[-1,-x]]

def chance (x : ℝ) (y : Bool) (a b : ℝ) :=
  (1 - sigmoid (a+b)) * (1 - sigmoid (a+2*b)) * sigmoid (a+3*b) * sigmoid (a+4*b) *
    (if y then sigmoid (a+b*x) else 1 - sigmoid (a+b*x))

lemma actual (x : ℝ) (y : Bool) (v : E) :
    exp (L (sample x y) v) = chance x y (v 0) (v 1) := by
  have eq : exp (L (sample x y) v) = ∏ i, sigmoid ⟪sample x y i,v⟫ := by
    rw [L,← Finset.sum_neg_distrib,exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [exp_neg, exp_log (by positivity), sigmoid_def]
  rw [eq, chance]
  cases y <;> simp [Fin.prod_univ_succ,sample, PiLp.inner_apply,Fin.sum_univ_two,← sigmoid_neg]
    <;> ring_nf

lemma separated (x : ℝ) (y : Bool) :
    (∃ v, Separates (sample x y) v) ↔ (y = true ∧ 2 ≤ x) ∨ (y = false ∧ x ≤ 3) := by
  constructor
  · rintro ⟨v,h,i,hi⟩
    have h2 := h 1
    have h3 := h 2
    have h5 := h 4
    simp [sample,PiLp.inner_apply, Fin.sum_univ_two] at h2 h3
    have hb : 0 < v 1 := by
      by_contra! hn
      have e1 : v 1 = 0 := by linarith
      have e0 : v 0 = 0 := by linarith
      have ez : v = 0 := by ext j; fin_cases j <;> simp [e0,e1]
      simp [ez] at hi
    cases y <;> simp [sample,PiLp.inner_apply, Fin.sum_univ_two] at h5 ⊢
    · by_contra! hx
      nlinarith
    · by_contra! hx
      nlinarith
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · refine ⟨!₂[-2,1],fun i => ?_,0,?_⟩
      · fin_cases i <;> norm_num [sample,PiLp.inner_apply,Fin.sum_univ_two]; linarith
      · norm_num [sample,PiLp.inner_apply,Fin.sum_univ_two]
    · refine ⟨!₂[-3,1],fun i => ?_,0,?_⟩
      · fin_cases i <;> norm_num [sample,PiLp.inner_apply,Fin.sum_univ_two]; linarith
      · norm_num [sample,PiLp.inner_apply,Fin.sum_univ_two]

def best (x : ℝ) (y : Bool) : Prop :=
  ∃ a b, ∀ a' b', chance x y a' b' ≤ chance x y a b

lemma equivalent (x : ℝ) (y : Bool) :
    best x y ↔ ∃ v, ∀ w, L (sample x y) w ≤ L (sample x y) v := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨!₂[a,b],fun w => ?_⟩
    rw [← exp_le_exp,actual,actual]
    exact h _ _
  · rintro ⟨v,h⟩
    refine ⟨v 0,v 1,fun a b => ?_⟩
    have he := exp_le_exp.mpr (h !₂[a,b])
    rw [actual,actual] at he
    exact he

lemma last_step (x : ℝ) (y : Bool) :
    (¬ ∃ v, Separates (sample x y) v) ↔ (y = true ∧ x < 2) ∨ (y = false ∧ 3 < x) := by
  rw [separated]
  cases y <;> simp

theorem certificate (x : ℝ) (y : Bool) :
    best x y ↔ (y = true ∧ x < 2) ∨ (y = false ∧ 3 < x) :=
  (equivalent x y).trans ((criterion _).trans (last_step x y))

theorem border : ¬ best 3 false := by simp [certificate]

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Fifth
