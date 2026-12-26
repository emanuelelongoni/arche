import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault1.Plane

noncomputable section

def len (x y : ℝ) := Real.sqrt (x^2 + y^2)
def stretches (a b c d : ℝ) : Set ℝ :=
  {z | ∃ x y : ℝ, x^2+y^2 = 1 ∧ len (a*x+b*y) (c*x+d*y) = z}
def cond (a b c d : ℝ) := sSup (stretches a b c d) / sInf (stretches a b c d)

lemma sqLen (x y : ℝ) : (len x y)^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
lemma posLen (x y : ℝ) : 0 ≤ len x y := Real.sqrt_nonneg _
lemma unit (x y : ℝ) (h : x^2+y^2 = 1) : len x y = 1 := by simp [len,h]

lemma bounds (h x y : ℝ) (hp : 0 < h) (hl : h < 1) :
    let z := len (x+(1-h)*y) ((1-h)*x+y)
    h * len x y ≤ z ∧ z ≤ (2-h)*len x y ∧
    (h * len x y = z ↔ x = -y) ∧ (z = (2-h)*len x y ↔ x = y) := by
  intro z
  have zl : z^2 - (h * len x y)^2 = 2*(1-h)*(x+y)^2 := by
    unfold z
    rw [mul_pow, sqLen, sqLen]
    ring
  have zu : ((2-h)*len x y)^2 - z^2 = 2*(1-h)*(x-y)^2 := by
    unfold z
    rw [mul_pow, sqLen, sqLen]
    ring
  have h₀ : 0 < 2*(1-h) := by linarith
  have l := mul_nonneg hp.le (posLen x y)
  have u := mul_nonneg (show 0 ≤ 2-h by linarith) (posLen x y)
  have p : 0 ≤ z := posLen _ _
  refine ⟨le_of_sq_le_sq (by nlinarith [mul_nonneg h₀.le (sq_nonneg (x+y))]) p,
    le_of_sq_le_sq (by nlinarith [mul_nonneg h₀.le (sq_nonneg (x-y))]) u, ?_, ?_⟩
  · rw [← sq_eq_sq₀ l p, eq_comm, ← sub_eq_zero, zl]
    simp [(show 1-h ≠ 0 by linarith), eq_neg_iff_add_eq_zero]
  · rw [← sq_eq_sq₀ p u, eq_comm, ← sub_eq_zero, zu]
    simp [(show 1-h ≠ 0 by linarith), sub_eq_zero]

theorem m1 :
    (∀ x y : ℝ, let z := len (x+0.99*y) (0.99*x+y)
                0.01 * len x y ≤ z ∧ z ≤ 1.99*len x y ∧
                (0.01 * len x y = z ↔ x = -y) ∧ (z = 1.99*len x y ↔ x = y)) ∧
    (∀ x y : ℝ, (x+0.99*y = 1.99 ∧ 0.99*x+y = 1.99) ↔ x = 1 ∧ y = 1) ∧
    (∀ x y : ℝ, (x+0.99*y = 1.98 ∧ 0.99*x+y = 2) ↔ x = 0 ∧ y = 2) ∧
    (∀ x y : ℝ, (x+0.99*y = 2 ∧ 0.99*x+y = 1.98) ↔ x = 2 ∧ y = 0) := by
  refine ⟨fun x y => ?_, ?_, ?_, ?_⟩
  · convert bounds 0.01 x y (by norm_num) (by norm_num) using 1; norm_num
  all_goals
    intro x y
    constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith

end

theorem m7 (h : ℝ) (hp : 0 < h) (hl : h < 1) :
    cond 1 (1-h) (1-h) 1 = (2-h)/h ∧
    ((2-h)/h * (1/10^6) ≤ 1/10^2 ↔ 2/10001 ≤ h) := by
  let r := Real.sqrt (1/2)
  have hr : r^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have ha : r^2 + (-r)^2 = 1 := by nlinarith
  have hb : r^2 + r^2 = 1 := by linarith
  have low : IsLeast (stretches 1 (1-h) (1-h) 1) h := by
    constructor
    · refine ⟨r,-r,ha,?_⟩
      simpa [unit _ _ ha] using ((bounds h r (-r) hp hl).2.2.1.mpr (by simp)).symm
    · rintro _ ⟨x,y,hxy,rfl⟩
      simpa [unit _ _ hxy] using (bounds h x y hp hl).1
  have high : IsGreatest (stretches 1 (1-h) (1-h) 1) (2-h) := by
    constructor
    · refine ⟨r,r,hb,?_⟩
      simpa [unit _ _ hb] using (bounds h r r hp hl).2.2.2.mpr rfl
    · rintro _ ⟨x,y,hxy,rfl⟩
      simpa [unit _ _ hxy] using (bounds h x y hp hl).2.1
  constructor
  · rw [cond, high.csSup_eq, low.csInf_eq]
  · field_simp
    constructor <;> intro <;> linarith

lemma diag (a : ℝ) (ha : 1 ≤ a) : cond a 0 0 1 = a := by
  have hs : 1 ≤ a^2 := by nlinarith
  have low : IsLeast (stretches a 0 0 1) 1 := by
    constructor
    · exact ⟨0,1,by norm_num,by simp [len]⟩
    · rintro _ ⟨x,y,hxy,rfl⟩
      simp only [zero_mul,add_zero,zero_add,one_mul]
      apply le_of_sq_le_sq _ (posLen _ _)
      rw [sqLen, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg x)]
  have high : IsGreatest (stretches a 0 0 1) a := by
    constructor
    · exact ⟨1,0,by norm_num,by simp [len, Real.sqrt_sq (show 0 ≤ a by linarith)]⟩
    · rintro _ ⟨x,y,hxy,rfl⟩
      simp only [zero_mul,add_zero,zero_add,one_mul]
      apply le_of_sq_le_sq _ (show 0 ≤ a by linarith)
      rw [sqLen, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg y), congrArg (a^2 * ·) hxy]
  rw [cond, high.csSup_eq, low.csInf_eq, div_one]

theorem m8 : cond 1000 0 0 1 = 1000 ∧ cond 1 0 0 1 = 1 :=
  ⟨diag _ (by norm_num), diag _ le_rfl⟩

end Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault1.Plane
