import Mathlib

namespace Arche.Lessons.Inequalities.CauchySchwarz
open Finset
noncomputable section
variable {n : ℕ}

def Q (a : Fin n → ℝ) := ∑ i, a i ^ 2
def D (a b : Fin n → ℝ) := ∑ i, a i * b i
def PropList (a b : Fin n → ℝ) := ∀ i j, a i * b j = a j * b i
def Claim (a b : Fin n → ℝ) :=
  D a b ^ 2 ≤ Q a * Q b ∧ (D a b ^ 2 = Q a * Q b ↔ PropList a b)

variable (a b : Fin n → ℝ)

private lemma nn : 0 ≤ Q a := sum_nonneg fun _ _ => sq_nonneg _
private lemma vanish (h : Q a = 0) : ∀ i, a i = 0 := by
  intro i
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _)).mp h i (mem_univ i))

private lemma zeroRight (h : Q b = 0) : Claim a b := by
  simp [Claim, Q, D, PropList, vanish b h]

private lemma converse (h : PropList a b) : D a b ^ 2 = Q a * Q b := by
  unfold D Q
  rw [sq, sum_mul, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  linear_combination -(a i * b j) * h i j

private lemma expand (t : ℝ) :
    Q (fun i => a i - t*b i) = Q a - 2*t*D a b + t^2*Q b := by
  unfold Q D
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- ana.ineq.cauchy-schwarz.proof-a-sum-of-squares-has-no-two-roots -/
theorem quadratic : Claim a b := by
  rcases (nn b).eq_or_lt with z|p
  · exact zeroRight a b z.symm
  have polynomial (t : ℝ) := And.intro (nn (fun i => a i - t*b i)) (expand a b t)
  let t := D a b / Q b
  obtain ⟨pos, e⟩ := polynomial t
  have gap : Q (fun i => a i - t*b i) * Q b = Q a * Q b - D a b ^ 2 := by
    rw [e]; unfold t; field_simp; ring
  refine ⟨by linarith [mul_nonneg pos p.le], ?_, converse a b⟩
  intro eq i j
  have z := vanish (fun i => a i - t*b i)
    ((mul_eq_zero.mp (gap.trans (by linarith))).resolve_right p.ne')
  rw [sub_eq_zero.mp (z i), sub_eq_zero.mp (z j)]
  ring

private lemma lagrange :
    Q a * Q b - D a b ^ 2 = (1/2:ℝ) * ∑ i, ∑ j, (a i*b j-a j*b i)^2 := by
  have term (i j : Fin n) : (a i*b j-a j*b i)^2 =
      a i^2*b j^2 - 2*(a i*b i)*(a j*b j) + b i^2*a j^2 := by ring
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  unfold Q D
  ring

/-- ana.ineq.cauchy-schwarz.proof-by-an-identity -/
theorem identityProof : Claim a b := by
  let f := fun i j => (a i*b j-a j*b i)^2
  have gap : Q a * Q b - D a b ^ 2 = (1/2:ℝ) * ∑ i, ∑ j, f i j := lagrange a b
  have pos (i) (_ : i ∈ univ) : 0 ≤ ∑ j, f i j := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith [sum_nonneg pos], ?_⟩
  have zero : (∑ i, ∑ j, f i j) = 0 ↔ PropList a b := by
    rw [sum_eq_zero_iff_of_nonneg pos]
    simp [f, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), sub_eq_zero, PropList]
  rw [← zero]
  constructor <;> intro e <;> linarith

private lemma unitBound (ha : Q a = 1) (hb : Q b = 1) : |D a b| ≤ 1 := by
  have term (i) : |a i*b i| ≤ (a i^2+b i^2)/2 := by
    have two : a i^2*b i^2 ≤ ((a i^2+b i^2)/2)^2 := by
      nlinarith [sq_nonneg (a i^2-b i^2)]
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 2 ≠ (0:ℕ))).mp
    rwa [sq_abs, mul_pow]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => term i)).trans
  unfold Q at ha hb
  rw [← sum_div, sum_add_distrib, ha, hb]
  norm_num

private lemma scale (u : ℝ) (p : 0 < u) (e : u^2 = Q a) :
    Q (fun i => a i/u) = 1 := by
  unfold Q at *
  simp only [div_pow, ← sum_div, e]
  exact div_self (e ▸ (pow_pos p 2).ne' : (∑ i, a i^2) ≠ 0)

/-- ana.ineq.cauchy-schwarz.proof-by-normalising -/
theorem normalise : Claim a b := by
  rcases (nn a).eq_or_lt with z|pa
  · simp [Claim, Q, D, PropList, vanish a z.symm]
  rcases (nn b).eq_or_lt with z|pb
  · exact zeroRight a b z.symm
  let u := Real.sqrt (Q a)
  let v := Real.sqrt (Q b)
  have pu : 0 < u := Real.sqrt_pos.2 pa
  have pv : 0 < v := Real.sqrt_pos.2 pb
  have eu : u^2 = Q a := Real.sq_sqrt pa.le
  have ev : v^2 = Q b := Real.sq_sqrt pb.le
  let x := fun i => a i/u
  let y := fun i => b i/v
  have hx : Q x = 1 := scale a u pu eu
  have hy : Q y = 1 := scale b v pv ev
  have dot : D x y = D a b / (u*v) := by simp [D, x, y, div_mul_div_comm, sum_div]
  have bound := unitBound x y hx hy
  rw [dot, abs_div, abs_of_pos (mul_pos pu pv), div_le_one (mul_pos pu pv)] at bound
  have sqbound := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs, mul_pow, eu, ev] at sqbound
  refine ⟨sqbound, ?_, converse a b⟩
  intro eq
  have mag : |D a b| = u*v := by
    apply (pow_left_inj₀ (abs_nonneg _) (mul_pos pu pv).le (by decide : 2 ≠ (0:ℕ))).mp
    rw [sq_abs, mul_pow, eu, ev, eq]
  obtain ⟨s, hs, sign⟩ : ∃ s : ℝ, s^2 = 1 ∧ s*D a b = u*v := by
    rcases le_total 0 (D a b) with h|h
    · exact ⟨1, by norm_num, by simpa [abs_of_nonneg h] using mag⟩
    · exact ⟨-1, by norm_num, by simpa [abs_of_nonpos h] using mag⟩
  have one : s * D x y = 1 := by rw [dot, ← mul_div_assoc, sign, div_self (mul_pos pu pv).ne']
  have zero : Q (fun i => x i - s*y i) = 0 := by
    rw [expand, hx, hy, hs]; linarith
  have mult (i) : a i = (u*s/v)*b i := by
    have h : a i/u = s*(b i/v) := sub_eq_zero.mp (vanish _ zero i)
    rw [div_eq_iff pu.ne'] at h
    rw [h]; ring
  intro i j
  rw [mult i, mult j]; ring

end
end Arche.Lessons.Inequalities.CauchySchwarz
