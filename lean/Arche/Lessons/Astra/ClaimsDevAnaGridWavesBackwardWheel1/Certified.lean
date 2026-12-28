import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Even
import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Check
import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Bisect

namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Certified
open Real Ball Check

private lemma coef_ok {N : ℕ} (hn : 0 < N) (j : ℕ) :
    (coef N j).Holds (Even.c N j) := by
  unfold coef Even.c
  apply Holds.divNat _ hn
  apply sum_ok
  intro l _
  simp only [cosine, memo_eq]
  exact ((angle_ok hn l).add pi_ok.neg).mag.mul
    ((angle_ok hn _).cos (angle_le (Nat.mod_lt _ hn).le hn))

private lemma periodic {D : ℕ} (hD : 0 < D) (j k : ℕ) :
    (angle D (j*k%D)).cosB.Holds (cos (j*(2*π*k/D))) ∧
    (angle D (j*k%D)).sinB.Holds (sin (j*(2*π*k/D))) := by
  have eq : (j : ℝ)*(2*π*k/D) = 2*π*↑(j*k%D)/D + ↑(j*k/D) * (2*π) := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (j*k) D)
    push_cast at he
    field_simp
    linear_combination -1 * he
  rw [eq, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  have h := angle_ok hD (j*k%D)
  have h' := angle_le (Nat.mod_lt (j*k) hD).le hD
  exact ⟨h.cos h', h.sin h'⟩

private lemma val_ok (n k : ℕ) {D : ℕ} (hD : 0 < D) :
    (val n k D).Holds (Even.series n (2*π*k/D)) := by
  unfold val Even.series
  apply Holds.add (coef_ok (by omega) _)
  apply Holds.mul (by simpa only [Int.cast_ofNat] using int_ok 2)
  apply sum_ok
  intro i _
  simp only [cosine, memo_eq]
  exact (coef_ok (by omega) _).mul (periodic hD (i+1) k).1

private lemma slope_ok (n k : ℕ) {D : ℕ} (hD : 0 < D) :
    (slopeB n k D).Holds (Even.slope n (2*π*k/D)) := by
  unfold slopeB Even.slope
  rw [sub_eq_add_neg]
  apply Holds.add (by simpa only [Int.cast_one] using int_ok 1)
  apply Holds.neg
  apply Holds.mul (by simpa only [Int.cast_ofNat] using int_ok 2)
  apply sum_ok
  intro i _
  simp only [sine, memo_eq]
  exact ((coef_ok (by omega) _).mul (nat_ok _)).mul (periodic hD (i+1) k).2

private lemma rem_ok (n : ℕ) : (remB n).Holds (Even.remBound n) := by
  unfold remB Even.remBound
  apply sum_ok
  intro i _
  rw [sq]
  exact (coef_ok (by omega) _).mag.mul ((nat_ok _).mul (nat_ok _))

private lemma err_ok (n k : ℕ) {D : ℕ} (hD : 0 < D) :
    (err n k D).Holds |Even.series n (2*π*k/D) - (π - 2*π*k/D)| :=
  ((val_ok n k hD).add (pi_ok.add (angle_ok hD k).neg).neg).mag

private lemma localBound (n : ℕ) (x y r : ℝ) (h : |x-y| ≤ r) :
    |Even.series n x - (π-x)| ≤
      |Even.series n y - (π-y)| + |Even.slope n y| * r + Even.remBound n * (r*r) := by
  let g (t : ℝ) := Even.series n t - (π-t)
  let m := Even.slope n y
  have hp : 0 ≤ Even.remBound n := by
    unfold Even.remBound
    exact Finset.sum_nonneg fun i _ => by positivity
  have hs : |m * (x-y)| ≤ |m| * r := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hr : |g x - g y - m * (x-y)| ≤ Even.remBound n * (r*r) := by
    refine (Even.taylor n x y).trans (mul_le_mul_of_nonneg_left ?_ hp)
    rw [← sq_abs, sq]
    exact mul_self_le_mul_self (abs_nonneg _) h
  have ha := abs_add_le (g y + m * (x-y)) (g x - g y - m * (x-y))
  rw [show g y + m * (x-y) + (g x - g y - m * (x-y)) = g x by ring] at ha
  exact ha.trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hs)) hr)

private lemma pass (n : ℕ) (u : ℤ) (p d : ℕ) (hd : 0 < d) (_ : p < d)
    (h : ok n u p d = true) (x : ℝ)
    (hx : |x - 2*π*(↑(2*p+1:ℕ):ℝ)/↑(4*d:ℕ)| ≤ π/↑(2*d:ℕ)) :
    |Even.series n x - (π-x)| < (u : ℝ)/S := by
  have hD : 0 < 4*d := by omega
  have r := pi_ok.divNat (show 0 < 2*d by omega)
  have e := err_ok n (2*p+1) hD
  have s := (slope_ok n (2*p+1) hD).mag
  exact lt_of_le_of_lt (localBound n _ _ _ hx)
    (((e.add (s.mul r)).add ((rem_ok n).mul (r.mul r))).lt (of_decide_eq_true h))

theorem certified (n depth : ℕ) (l u : ℤ)
    (low : l < (err n 1 2).m - (err n 1 2).r)
    (hi : Bisect.test (ok n u) depth 0 1 = true) :
    ∃ v, IsGreatest (Set.range (fun x => |Even.f x - Slope.wave n Even.f x|)) v ∧
      (l : ℝ)/S < v ∧ v < (u:ℝ)/S := by
  let E (x : ℝ) := |Even.series n x - (π-x)|
  have hc : Continuous E := by unfold E Even.series; fun_prop
  obtain ⟨y, hy, max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr pi_pos.le) hc.continuousOn
  refine ⟨E y, ⟨⟨y, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact (abs_sub_comm _ _).trans (congrArg abs (Even.error_eq n y hy))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz, h⟩ := Even.reduce n x
    change |Even.f x - Slope.wave n Even.f x| ≤ E y
    rw [abs_sub_comm, h]
    exact max hz
  · have hh := (err_ok n 1 (show 0 < 2 by decide)).gt low
    have hm : 2*π*↑(1 : ℕ)/↑(2 : ℕ) ∈ Set.Icc (0 : ℝ) π := by
      constructor <;> push_cast <;> linarith [pi_pos]
    exact hh.trans_le (max hm)
  · exact Bisect.cover (P := fun x => E x < (u : ℝ)/S) (pass n u) hi y hy

end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Certified
