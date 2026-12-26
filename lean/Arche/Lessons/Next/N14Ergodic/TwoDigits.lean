import Arche.Lessons.Next.N14Ergodic.SquaresMotion

open Filter Topology Finset MeasureTheory
noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.TwoDigits
open ArcsUniformly LeadingDigits Tower SquaresMotion Arche.Lessons.Ergodic.InvariantMean

/-- The arc `J = [0, α)` for `α = log₁₀ 2`. -/
lemma arc_one : arc 1 = (fun t : ℝ => (t:S)) '' Set.Ico 0 (Real.logb 10 2) := by
  unfold arc; norm_num

lemma isArc_one : IsArc (arc 1) (Real.logb 10 2) := by
  have := isArc (d := 1) le_rfl
  norm_num at this ⊢; exact this

/-- The integral of `g(x) g(y)` over the torus. -/
lemma lam_prod (g : C(S,ℝ)) :
    lam 1 ⟨fun x => g (x 0) * g (x 1), by fun_prop⟩ = haar g * haar g := by
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin 2) (fun _ => (g : S → ℝ))
    (μ := fun _ => AddCircle.haarAddCircle)
  simp only [Fin.prod_univ_two] at this
  exact this

/-- Step 1: the square `J × J` of the torus. -/
lemma square_spread {α : ℝ} (hα : Irrational α) {J : Set S} {ℓ : ℝ} (hJ : IsArc J ℓ) :
    Tendsto (share (fun k => place α (k+1)) {x | x 0 ∈ J ∧ x 1 ∈ J}) atTop (𝓝 (ℓ^2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨hl,hu⟩ := motion_unique hα
  obtain ⟨g₁,g₂,h₀,h₁,h₂,h₃,i₁,i₂⟩ := between hJ (show 0 < ε/8 by positivity)
  have b₁ : 0 ≤ haar g₁ := integral_nonneg h₀
  have b₂ : haar g₂ ≤ 1 := by
    have := integral_mono (integrable g₂) (integrable_const (1:ℝ)) h₃
    rw [integral_const, probReal_univ, one_smul] at this
    exact this
  have b₃ : 0 ≤ haar g₂ := integral_nonneg fun x =>
    (Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans (h₂ x)
  let f (g : C(S,ℝ)) : C(X 1, ℝ) := ⟨fun x => g (x 0) * g (x 1), by fun_prop⟩
  obtain ⟨N₀,_,h⟩ := squeeze _ hl hu (B := {x | x 0 ∈ J ∧ x 1 ∈ J}) (ℓ := ℓ^2) (half_pos hε)
    (f₁ := f g₁) (f₂ := f g₂)
    (fun x => by
      change g₁ (x 0) * g₁ (x 1) ≤ _
      have p (y) : g₁ y ≤ 1 := (h₁ y).trans (Set.indicator_le_self' (fun _ _ => zero_le_one) y)
      by_cases a : x 0 ∈ J
      · by_cases b : x 1 ∈ J
        · rw [Set.indicator_of_mem (show x ∈ {x : X 1 | x 0 ∈ J ∧ x 1 ∈ J} from ⟨a,b⟩)]
          change _ ≤ (1:ℝ)
          nlinarith [p (x 0), p (x 1), h₀ (x 0), h₀ (x 1)]
        · have z : g₁ (x 1) = 0 :=
            le_antisymm ((h₁ _).trans (Set.indicator_of_notMem b _).le) (h₀ _)
          rw [z, mul_zero]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
      · have z : g₁ (x 0) = 0 :=
          le_antisymm ((h₁ _).trans (Set.indicator_of_notMem a _).le) (h₀ _)
        rw [z, zero_mul]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun x => by
      change _ ≤ g₂ (x 0) * g₂ (x 1)
      have p (y) : 0 ≤ g₂ y := (Set.indicator_nonneg (fun _ _ => zero_le_one) y).trans (h₂ y)
      have q {y} (hy : y ∈ J) : 1 ≤ g₂ y := (Set.indicator_of_mem hy (1 : S → ℝ)).ge.trans (h₂ y)
      by_cases a : x ∈ {x : X 1 | x 0 ∈ J ∧ x 1 ∈ J}
      · rw [Set.indicator_of_mem a]
        exact one_le_mul_of_one_le_of_one_le (q a.1) (q a.2)
      · rw [Set.indicator_of_notMem a]; exact mul_nonneg (p _) (p _))
    (by
      rw [show lam 1 (f g₁) = _ from lam_prod g₁]
      rcases le_total ℓ (haar g₁) with c | c <;> nlinarith [hJ.1, hJ.2.1])
    (by
      rw [show lam 1 (f g₂) = _ from lam_prod g₂]
      rcases le_total (haar g₂) ℓ with c | c <;> nlinarith [hJ.1, hJ.2.1])
  refine ⟨N₀,fun N hN => ?_⟩
  have := h N hN (place α 1)
  simp_rw [motion_iterate] at this
  rw [Real.dist_eq]
  exact lt_of_le_of_lt this (half_lt_self hε)

/-- Step 2: `t` and `2t` lie in `[0,α)` modulo `1` exactly if `t` lies in `[0,α/2)`. -/
lemma double_iff {a : ℝ} (ha : a < 1/2) (x : S) :
    (x ∈ (fun t : ℝ => (t:S)) '' Set.Ico 0 a ∧ 2 • x ∈ (fun t : ℝ => (t:S)) '' Set.Ico 0 a) ↔
      x ∈ (fun t : ℝ => (t:S)) '' Set.Ico 0 (a/2) := by
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,s,hs,e⟩
    have e : (s:S) = ((2*t : ℝ) : S) := by
      rw [two_mul, AddCircle.coe_add, ← two_nsmul]; exact e
    have := coe_inj ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ e
    exact ⟨t,⟨ht.1, by linarith [hs.2]⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,⟨ht.1, by linarith [ht.1, ht.2]⟩,rfl⟩,2*t,
      ⟨by linarith [ht.1], by linarith [ht.2]⟩,?_⟩
    change ((2*t : ℝ) : S) = 2 • (t:S)
    rw [two_mul, AddCircle.coe_add, two_nsmul]

lemma first_pow (d : ℕ) (h1 : 1 ≤ d) (h9 : d ≤ 9) (e : ℕ) :
    First d ((2:ℝ)^e) ↔ ((e * Real.logb 10 2 : ℝ) : S) ∈ arc d := by
  rw [first_arc h1 h9 (by positivity), Real.logb_pow]

lemma valid2 : ∀ n ∈ Icc 1 1000, 1 ≤ lead (2*n) ∧ lead (2*n) ≤ 9 := by decide +kernel

open Classical in
/-- x.ana.orbit-means.two-digits.solution. The share among `n = 1, …, N` is
`share (fun k => k+1) {n | …} N`. -/
theorem twoDigits :
    -- (a)
    Tendsto (share (fun k => k+1) {n : ℕ | First 1 ((2:ℝ)^n) ∧ First 1 ((2:ℝ)^(n^2))}) atTop
      (𝓝 (Real.logb 10 2 ^ 2)) ∧
    (0.0906 ≤ Real.logb 10 2 ^ 2 ∧ Real.logb 10 2 ^ 2 < 0.0907) ∧
    -- (b)
    Tendsto (share (fun k => k+1) {n : ℕ | First 1 ((2:ℝ)^n) ∧ First 1 ((2:ℝ)^(2*n))}) atTop
      (𝓝 (Real.logb 10 2 / 2)) ∧
    (0.1505 ≤ Real.logb 10 2 / 2 ∧ Real.logb 10 2 / 2 < 0.1506) ∧
    -- (c)
    (∀ d : ℕ, 1 ≤ d → d ≤ 9 →
      Tendsto (share (fun k => k+1) {n : ℕ | First d ((3:ℝ)^n * 2^(n^2))}) atTop
        (𝓝 (Real.logb 10 (1+1/d)))) ∧
    -- the counts of the remark
    ((Icc 1 1000).filter fun n => First 1 ((2:ℝ)^n) ∧ First 1 ((2:ℝ)^(n^2))).card = 95 ∧
    ((Icc 1 1000).filter fun n => First 1 ((2:ℝ)^n) ∧ First 1 ((2:ℝ)^(2*n))).card = 152 := by
  obtain ⟨lo,up⟩ := log_two
  have v : ∀ n ∈ Icc 1 1000, 1 ≤ lead n ∧ lead n ≤ 9 :=
    fun n hn => valid n (by simp at hn ⊢; omega)
  refine ⟨?_, ⟨by nlinarith, by nlinarith⟩, ?_, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · refine (square_spread irrational_log isArc_one).congr fun N => ?_
    refine share_congr (fun k => ?_) N
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [first_pow 1 le_rfl (by norm_num), first_pow 1 le_rfl (by norm_num), Nat.cast_pow]
    rfl
  · have hJ : IsArc ((fun t : ℝ => (t:S)) '' Set.Ico 0 (Real.logb 10 2 / 2))
        (Real.logb 10 2 / 2) :=
      ⟨by linarith, by linarith, 0, Set.image_mono (by rw [zero_add]; exact Set.Ioo_subset_Ico_self),
        Set.image_mono (by rw [zero_add]; exact Set.Ico_subset_Icc_self)⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀,_,h⟩ := arcsUniformly irrational_log hJ (half_pos hε)
    refine ⟨N₀,fun N hN => ?_⟩
    have := h N hN ((Real.logb 10 2 : ℝ) : S)
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ this) (half_lt_self hε)
    congr 2
    refine share_congr (fun k => ?_) N
    change (_ ∧ _) ↔ _
    rw [first_pow 1 le_rfl (by norm_num), first_pow 1 le_rfl (by norm_num), arc_one,
      ← AddCircle.coe_add, ← double_iff (by linarith)]
    have e1 : ((k+1:ℕ):ℝ) * Real.logb 10 2 = Real.logb 10 2 + k * Real.logb 10 2 := by
      push_cast; ring
    have e2 : ((2*(k+1):ℕ):ℝ) * Real.logb 10 2 =
        (Real.logb 10 2 + k * Real.logb 10 2) + (Real.logb 10 2 + k * Real.logb 10 2) := by
      push_cast; ring
    rw [e1, e2, AddCircle.coe_add (p := 1) (Real.logb 10 2 + k * Real.logb 10 2), two_nsmul]
  · intro d h1 h9
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀,_,h⟩ := (towerTheorem 1).2 _ irrational_log _ _ (isArc h1) (ε/2) (half_pos hε)
    refine ⟨N₀,fun N hN => ?_⟩
    -- (k+1)²α + (k+1) log₁₀ 3 as a polynomial in k
    have := h N hN ![Real.logb 10 2 + Real.logb 10 3, 2 * Real.logb 10 2 + Real.logb 10 3]
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ this) (half_lt_self hε)
    congr 2
    refine share_congr (fun k => ?_) N
    change First d ((3:ℝ)^(k+1) * 2^((k+1)^2)) ↔ _
    rw [first_arc h1 h9 (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow]
    refine iff_of_eq (congrArg (fun t : ℝ => (t:S) ∈ arc d) ?_)
    simp [Fin.sum_univ_two]; ring
  · have : (Icc 1 1000).filter (fun n => First 1 ((2:ℝ)^n) ∧ First 1 ((2:ℝ)^(n^2))) =
        (Icc 1 1000).filter (fun n => lead n = 1 ∧ lead (n^2) = 1) :=
      filter_congr fun n hn => and_congr (lead_iff (v n hn) 1) (lead_iff (lead_square n hn) 1)
    rw [this]
    decide +kernel
  · have : (Icc 1 1000).filter (fun n => First 1 ((2:ℝ)^n) ∧ First 1 ((2:ℝ)^(2*n))) =
        (Icc 1 1000).filter (fun n => lead n = 1 ∧ lead (2*n) = 1) :=
      filter_congr fun n hn => and_congr (lead_iff (v n hn) 1) (lead_iff (valid2 n hn) 1)
    rw [this]
    decide +kernel

end Arche.Lessons.Next.N14Ergodic.TwoDigits
