import Mathlib
open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.Agm

def means (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,b)
  | n+1 => let p := means a b n; ((p.1+p.2)/2, √(p.1*p.2))

variable {a b : ℝ}

lemma pos (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < (means a b n).1 ∧ 0 < (means a b n).2 := by
  induction n with
  | zero => exact ⟨ha,hb⟩
  | succ n ih =>
    obtain ⟨u,v⟩ := ih
    simp only [means]
    constructor <;> positivity

lemma ordered (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (means a b (n+1)).2 ≤ (means a b (n+1)).1 := by
  obtain ⟨u,v⟩ := pos ha hb n
  simp only [means]
  apply sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg ((means a b n).1 - (means a b n).2)]

lemma convergence (ha : 0 < a) (hb : 0 < b) :
    ∃ m : ℝ, 0 < m ∧ Tendsto (fun n => (means a b n).1) atTop (𝓝 m) ∧
      Tendsto (fun n => (means a b n).2) atTop (𝓝 m) ∧
      ∀ n, (means a b (n+1)).2 ≤ m ∧ m ≤ (means a b (n+1)).1 := by
  let A := fun n => (means a b (n+1)).1
  let B := fun n => (means a b (n+1)).2
  have le : ∀ n, B n ≤ A n := ordered ha hb
  have step (n) : A (n+1) = (A n + B n)/2 := rfl
  have ma : Antitone A := antitone_nat_of_succ_le fun n => by rw [step]; linarith [le n]
  have mb : Monotone B := monotone_nat_of_le_succ fun n => by
    have u : 0 < A n := (pos ha hb (n+1)).1
    have v : 0 < B n := (pos ha hb (n+1)).2
    change B n ≤ √(A n * B n)
    exact (le_sqrt v.le (by positivity)).mpr (by nlinarith [le n])
  have la := tendsto_atTop_ciInf ma (show BddBelow (range A) from
    ⟨B 0, by rintro _ ⟨n,rfl⟩; exact (mb (Nat.zero_le n)).trans (le n)⟩)
  have lb := tendsto_atTop_ciSup mb (show BddAbove (range B) from
    ⟨A 0, by rintro _ ⟨n,rfl⟩; exact (le n).trans (ma (Nat.zero_le n))⟩)
  have gap (n) : A (n+1)-B (n+1) ≤ (A n-B n)/2 := by
    rw [step]; linarith [mb (Nat.le_succ n)]
  have g := la.sub lb
  have e := le_of_tendsto_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr g) (g.div_const 2) gap
  have eq : iSup B = iInf A := by linarith [le_of_tendsto_of_tendsto' lb la le]
  rw [eq] at lb
  have bounds (n) : B n ≤ iInf A ∧ iInf A ≤ A n :=
    ⟨le_of_tendsto_of_tendsto tendsto_const_nhds lb
      ((eventually_ge_atTop n).mono fun _ h => mb h),
     le_of_tendsto_of_tendsto la tendsto_const_nhds
      ((eventually_ge_atTop n).mono fun _ h => ma h)⟩
  exact ⟨_, lt_of_lt_of_le (pos ha hb 1).2 (bounds 0).1,
    (tendsto_add_atTop_iff_nat 1).mp la, (tendsto_add_atTop_iff_nat 1).mp lb, bounds⟩

def F (a b t : ℝ) := 1 / √(a^2*cos t^2+b^2*sin t^2)
def I (a b : ℝ) := ∫ t in Ioo 0 (π/2), F a b t
def G (a b x : ℝ) := 1 / √((x^2+a^2)*(x^2+b^2))

lemma tangent (ha : 0 < a) (hb : 0 < b) : I a b = ∫ x in Ioi 0, G a b x := by
  let f := fun t => b*tan t
  have sub : Ioo 0 (π/2) ⊆ Ioo (-(π/2)) (π/2) :=
    fun t h => ⟨by linarith [h.1,pi_pos], h.2⟩
  have image : f '' Ioo 0 (π/2) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t,h,rfl⟩
      exact mul_pos hb (tan_pos_of_pos_of_lt_pi_div_two h.1 h.2)
    · intro hx
      change 0 < x at hx
      refine ⟨arctan (x/b), ⟨arctan_pos.mpr (by positivity), arctan_lt_pi_div_two _⟩, ?_⟩
      simp [f,tan_arctan]; field_simp
  have mono : MonotoneOn f (Ioo 0 (π/2)) := fun _ h _ k e =>
    mul_le_mul_of_nonneg_left (strictMonoOn_tan.monotoneOn (sub h) (sub k) e) hb.le
  have d : ∀ t ∈ Ioo 0 (π/2), HasDerivWithinAt f (b*(1/cos t^2)) (Ioo 0 (π/2)) t :=
    fun t h => ((Real.hasDerivAt_tan (cos_pos_of_mem_Ioo (sub h)).ne').const_mul b).hasDerivWithinAt
  rw [← image, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo d mono]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have c := cos_pos_of_mem_Ioo (sub ht)
  have e : (f t)^2+b^2 = b^2/cos t^2 := by
    unfold f
    rw [tan_eq_sin_div_cos]
    field_simp
    nlinarith [sin_sq_add_cos_sq t]
  have r : ((f t)^2+a^2)*((f t)^2+b^2) =
      (b/cos t^2)^2*(a^2*cos t^2+b^2*sin t^2) := by
    rw [e]
    unfold f
    rw [tan_eq_sin_div_cos]
    field_simp
    ring
  simp only [G,F,smul_eq_mul,r,sqrt_mul (sq_nonneg _),sqrt_sq (show 0 ≤ b/cos t^2 by positivity)]
  field_simp

def U (c x : ℝ) := (x-c/x)/2

lemma invariant (ha : 0 < a) (hb : 0 < b) : I a b = I ((a+b)/2) (√(a*b)) := by
  let c := a*b
  let A := (a+b)/2
  have hc : 0 < c := mul_pos ha hb
  have image : U c '' Ioi 0 = univ := by
    apply eq_univ_of_forall
    intro y
    have h : |y| < √(y^2+c) := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have p : 0 < y+√(y^2+c) := by linarith [(abs_lt.mp h).1]
    refine ⟨y+√(y^2+c),p,?_⟩
    unfold U
    field_simp
    nlinarith [sq_sqrt (show 0 ≤ y^2+c by positivity)]
  have mono : MonotoneOn (U c) (Ioi 0) := by
    intro x hx y hy h
    exact div_le_div_of_nonneg_right (sub_le_sub h (div_le_div_of_nonneg_left hc.le hx h)) (by norm_num)
  have d : ∀ x ∈ Ioi 0, HasDerivWithinAt (U c) ((x+c/x)/(2*x)) (Ioi 0) x := by
    intro x hx
    change 0 < x at hx
    have dx := hasDerivAt_id' x
    convert ((dx.sub ((hasDerivAt_const x c).div dx hx.ne')).div_const 2).hasDerivWithinAt using 1
    · rfl
    field_simp
    ring
  have all : (∫ y, G A (√c) y) = 2 * ∫ y in Ioi 0, G A (√c) y := by
    rw [← integral_comp_abs]
    simp [G]
  have tr := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi d mono (G A (√c))
  rw [image, setIntegral_univ, all] at tr
  rw [tangent ha hb, tangent (by positivity) (by positivity)]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  change _ = 2 * ∫ y in Ioi 0, G A (√c) y
  rw [tr, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  have h₁ : U c x ^ 2 + (√c)^2 = ((x+c/x)/2)^2 := by
    rw [sq_sqrt hc.le]; unfold U; field_simp; ring
  have h₂ : U c x ^ 2 + A^2 = (x^2+a^2)*(x^2+b^2)/(2*x)^2 := by
    unfold U A c
    field_simp
    ring
  simp only [smul_eq_mul,G,h₁,h₂,sqrt_mul (show 0 ≤ (x^2+a^2)*(x^2+b^2)/(2*x)^2 by positivity),
    sqrt_div (show 0 ≤ (x^2+a^2)*(x^2+b^2) by positivity),
    sqrt_sq (show 0 ≤ 2*x by positivity), sqrt_sq (show 0 ≤ (x+c/x)/2 by positivity)]
  field_simp

set_option maxHeartbeats 600000 in
lemma bounds (hb : 0 < b) (h : b ≤ a) :
    π/(2*a) ≤ I a b ∧ I a b ≤ π/(2*b) := by
  have r (t : ℝ) : b ≤ √(a^2*cos t^2+b^2*sin t^2) ∧ √(a^2*cos t^2+b^2*sin t^2) ≤ a := by
    have e : b^2 ≤ a^2 := by gcongr
    constructor
    · apply (le_sqrt hb.le (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg (cos t)),
        congrArg (b^2 * ·) (sin_sq_add_cos_sq t)]
    · refine sqrt_le_iff.mpr ⟨hb.le.trans h, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg (sin t)),
        congrArg (a^2 * ·) (sin_sq_add_cos_sq t)]
  have i : IntegrableOn (F a b) (Ioo 0 (π/2)) := by
    apply IntegrableOn.mono_set _ Ioo_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    unfold F
    apply ContinuousOn.div continuousOn_const
    · exact (show Continuous (fun t => √(a^2*cos t^2+b^2*sin t^2)) by fun_prop).continuousOn
    · exact fun t _ => (hb.trans_le (r t).1).ne'
  have k (x : ℝ) : IntegrableOn (fun _ => 1/x) (Ioo 0 (π/2)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have l := setIntegral_mono_on (k a) i measurableSet_Ioo fun t _ =>
    one_div_le_one_div_of_le (hb.trans_le (r t).1) (r t).2
  have u := setIntegral_mono_on i (k b) measurableSet_Ioo fun t _ =>
    one_div_le_one_div_of_le hb (r t).1
  simp only [setIntegral_const, volume_real_Ioo, sub_zero, max_eq_left pi_div_two_pos.le,
    smul_eq_mul] at l u
  unfold I
  constructor
  · convert l using 1; ring
  · convert u using 1; ring

/-- ana.elliptic.agm.proof. Both means converge to the same positive limit,
with the integral squeezed between the reciprocal bounds. -/
theorem gauss (ha : 0 < a) (hb : 0 < b) :
    ∃ m : ℝ, 0 < m ∧ Tendsto (fun n => (means a b n).1) atTop (𝓝 m) ∧
      Tendsto (fun n => (means a b n).2) atTop (𝓝 m) ∧ I a b = π/(2*m) ∧
      ∀ n, (means a b (n+1)).2 ≤ m ∧ m ≤ (means a b (n+1)).1 := by
  obtain ⟨m,hm,la,lb,e⟩ := convergence ha hb
  have same (n : ℕ) : I a b = I (means a b n).1 (means a b n).2 := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (invariant (pos ha hb n).1 (pos ha hb n).2)
  have s (n : ℕ) : π/(2*(means a b (n+1)).1) ≤ I a b ∧ I a b ≤ π/(2*(means a b (n+1)).2) := by
    rw [same (n+1)]
    exact bounds (pos ha hb _).2 (ordered ha hb n)
  have l := tendsto_const_nhds (x := π) |>.div
    (((tendsto_add_atTop_iff_nat 1).mpr la).const_mul 2) (by positivity)
  have u := tendsto_const_nhds (x := π) |>.div
    (((tendsto_add_atTop_iff_nat 1).mpr lb).const_mul 2) (by positivity)
  exact ⟨m,hm,la,lb, tendsto_nhds_unique tendsto_const_nhds
    (tendsto_of_tendsto_of_tendsto_of_le_of_le l u (fun n => (s n).1) (fun n => (s n).2)),e⟩
end Arche.Lessons.Elliptic.Agm
