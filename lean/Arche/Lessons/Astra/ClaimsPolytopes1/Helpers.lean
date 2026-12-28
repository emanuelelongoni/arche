import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsPolytopes1.Helpers

abbrev I := Fin 10
abbrev V := I → ℝ
abbrev Signs := I → Bool
def term (b : Bool) (x : ℝ) := if b then x else -x
def score (s : Signs) (x : V) := ∑ i, term (s i) (x i)
def body : Set V := {x | ∀ s, score s x ≤ 1}
def pole (ib : I × Bool) : V := fun j => if j = ib.1 then term ib.2 1 else 0

lemma normtest (x : V) : x ∈ body ↔ ∑ i, |x i| ≤ 1 := by
  constructor
  · intro h
    convert h (fun i => decide (0 ≤ x i)) using 1
    unfold score
    apply Finset.sum_congr rfl
    intro i _
    simp [term, abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  · intro h s
    exact le_trans (Finset.sum_le_sum fun i _ => by
      unfold term
      split
      · exact le_abs_self _
      · exact neg_le_abs _) h

lemma necessary (s : Signs) :
    ∃ x : V, 1 < score s x ∧ ∀ t, t ≠ s → score t x ≤ 1 := by
  let x := fun i => term (s i) (1/9)
  have same (i) : term (s i) (x i) = 1/9 := by simp [x, term]; split <;> simp
  refine ⟨x, by norm_num [score,same,I], ?_⟩
  intro t h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have neg : term (t i) (x i) = -(1/9) := by
    unfold x
    cases h₁ : t i <;> cases h₂ : s i <;> simp_all [term]
  calc
    _ = ∑ j, term (t j) (x j) := rfl
    _ ≤ ∑ j : I, ((1/9:ℝ) - if j = i then 2/9 else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = i
      · subst j; rw [neg]; norm_num
      · simp only [ite_eq_right hj,sub_zero,x,term]
        split_ifs <;> norm_num
    _ ≤ 1 := by norm_num [Finset.sum_sub_distrib,I]

lemma hull : body = convexHull ℝ (Set.range pole) := by
  apply le_antisymm
  · intro x hx
    let w := fun i => |x i|
    let f := fun i => pole (i, decide (0 ≤ x i))
    have hn := (normtest x).mp hx
    have zero : (0 : V) ∈ convexHull ℝ (Set.range pole) := by
      have mid := convex_convexHull ℝ (Set.range pole)
        (subset_convexHull ℝ _ (Set.mem_range_self (0,true)))
        (subset_convexHull ℝ _ (Set.mem_range_self (0,false)))
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      convert mid using 1
      ext j
      simp [pole,term]; split <;> simp
    have mix := (convex_convexHull ℝ (Set.range pole)).sum_mem
      (t := (Finset.univ : Finset (Option I)))
      (w := fun o => Option.elim o (1 - ∑ i,w i) w)
      (z := fun o => Option.elim o 0 f)
      (by rintro (_|i) _; exact sub_nonneg.mpr hn; exact abs_nonneg _)
      (by simp [Fintype.sum_option])
      (by rintro (_|i) _; exact zero; exact subset_convexHull ℝ _ (Set.mem_range_self _))
    convert mix using 1
    ext j
    simp [Fintype.sum_option,Finset.sum_apply,f,pole,w,term]
    split <;> simp_all [abs_of_nonneg,abs_of_neg]
  · apply convexHull_min
    · rintro _ ⟨⟨i,b⟩,rfl⟩
      rw [normtest]
      cases b <;> simp [pole,term,apply_ite abs]
    · intro x hx y hy a b ha hb hab s
      have e : score s (a • x + b • y) = a * score s x + b * score s y := by
        simp only [score,Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [term]; split <;> ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left (hx s) ha, mul_le_mul_of_nonneg_left (hy s) hb]

lemma bound {x : V} (hx : x ∈ body) (i : I) : |x i| ≤ 1 :=
  (Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
    ((normtest x).mp hx)

lemma corners : body.extremePoints ℝ = Set.range pole := by
  apply Set.Subset.antisymm
  · rw [hull]
    exact extremePoints_convexHull_subset
  rintro _ ⟨⟨i,b⟩,rfl⟩
  apply mem_extremePoints_iff_left.mpr
  refine ⟨by rw [hull]; exact subset_convexHull ℝ _ (Set.mem_range_self _), ?_⟩
  rintro x hx y hy ⟨a,d,ha,hd,had,hxy⟩
  have eq := congrFun hxy i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pole,ite_true] at eq
  have bx := abs_le.mp (bound hx i)
  have by' := abs_le.mp (bound hy i)
  have xi : x i = term b 1 := by
    cases b <;> simp [term] at eq ⊢
    · nlinarith [mul_le_mul_of_nonneg_left by'.1 hd.le]
    · nlinarith [mul_le_mul_of_nonneg_left by'.2 hd.le]
  ext j
  by_cases h : j = i
  · simpa [pole,h] using xi
  have l := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => |x k|)
    (Finset.subset_univ ({j,i} : Finset I)) (fun _ _ _ => abs_nonneg _)
  have z := l.trans ((normtest x).mp hx)
  have ai : |x i| = 1 := by rw [xi]; cases b <;> simp [term]
  simp [h,ai] at z
  simpa [pole,h] using z

theorem helpers : Fintype.card Signs = 1024 ∧
    (∀ s, ∃ x : V, 1 < score s x ∧ ∀ t, t ≠ s → score t x ≤ 1) ∧
    (body.extremePoints ℝ).ncard = 20 ∧
    ∀ x : V, x ∈ body ↔ ∃ t : V, (∀ i, x i ≤ t i ∧ -x i ≤ t i) ∧ ∑ i, t i ≤ 1 := by
  refine ⟨by simp [Signs,I],necessary,?_,?_⟩
  · have inj : Function.Injective pole := by
      rintro ⟨i,b⟩ ⟨j,d⟩ e
      have hi := congrFun e i
      by_cases h : i = j
      · subst j; cases b <;> cases d <;> simp_all [pole,term] <;> norm_num at hi
      · cases b <;> simp [pole,term,h] at hi
    rw [corners, Set.ncard_range_of_injective inj]
    simp [I]
  · intro x
    rw [normtest]
    constructor
    · exact fun hx => ⟨fun i => |x i|,fun i => ⟨le_abs_self _,neg_le_abs _⟩,hx⟩
    rintro ⟨t,ht,hs⟩
    exact le_trans (Finset.sum_le_sum fun i _ => abs_le.mpr ⟨neg_le.mp (ht i).2,(ht i).1⟩) hs

end Arche.Lessons.Astra.ClaimsPolytopes1.Helpers
