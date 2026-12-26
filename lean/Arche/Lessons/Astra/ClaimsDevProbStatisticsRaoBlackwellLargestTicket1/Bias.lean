import Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Maximum

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Bias

open Maximum

private lemma linear {N : ℕ} {f g h : ℝ → ℝ} {a b c : ℝ}
    (eq : ∀ t, f t = a * g t + b * h t + c) :
    avg N 4 f = a * avg N 4 g + b * avg N 4 h + c * avg N 4 (fun _ => 1) := by
  unfold avg
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [eq]
  ring

theorem risk {N : ℕ} (hn : 4 ≤ N) :
    avg N 4 (fun x => 6*x/5 - 1) = N - ((N:ℝ)+1)/25 ∧
    avg N 4 (fun x => 6*x/5 - 1) < N ∧
    avg N 4 (fun x => (6*x/5 - 1 - N)^2) =
      avg N 4 (fun x => (5*x/4 - 1 - N)^2) + ((N:ℝ)+1)*(44-5*N)/3000 := by
  obtain ⟨one,mean,var⟩ := four hn
  have e : avg N 4 (fun x => 6*x/5 - 1) = N - ((N:ℝ)+1)/25 := by
    rw [linear (f := fun x => 6*x/5-1) (g := fun x => 5*x/4-1) (h := fun _ => 1)
      (a := 24/25) (b := 0) (c := -1/25) (by intro t; ring),mean,one]
    ring
  refine ⟨e,by rw [e]; exact sub_lt_self _ (by positivity),?_⟩
  rw [linear (f := fun x => (6*x/5-1-N)^2) (g := fun x => (5*x/4-1-N)^2) (h := fun x => 5*x/4-1)
    (a := 576/625) (b := -48*((N:ℝ)+1)/625) (c := ((N:ℝ)+1)*(49*N+1)/625)
    (by intro t; ring),var,mean,one]
  ring

theorem threshold {N : ℕ} (hn : 4 ≤ N) :
    (avg N 4 (fun x => (6*x/5-1-N)^2) < avg N 4 (fun x => (5*x/4-1-N)^2) ↔ 9 ≤ N) ∧
    (avg N 4 (fun x => (5*x/4-1-N)^2) < avg N 4 (fun x => (6*x/5-1-N)^2) ↔ N ≤ 8) := by
  rw [(risk hn).2.2]
  by_cases h : 9 ≤ N
  · have h' : (9:ℝ) ≤ N := by exact_mod_cast h
    have neg : ((N:ℝ)+1)*(44-5*N)/3000 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by norm_num)
    exact ⟨iff_of_true (by linarith) h,iff_of_false (by linarith) (by omega)⟩
  · have h' : (N:ℝ) ≤ 8 := by exact_mod_cast (show N ≤ 8 by omega)
    have pos : 0 < ((N:ℝ)+1)*(44-5*N)/3000 :=
      div_pos (mul_pos (by positivity) (by linarith)) (by norm_num)
    exact ⟨iff_of_false (by linarith) h,iff_of_true (by linarith) (by omega)⟩

theorem forty :
    avg 40 4 (fun x => (6*x/5-1-40)^2) = 59.368 ∧
    avg 40 4 (fun x => (5*x/4-1-40)^2) = 61.5 := by
  have eq := (risk (N := 40) (by decide)).2.2
  have var := (four (N := 40) (by decide)).2.2
  norm_num at eq var
  rw [eq,var]
  norm_num

theorem certificate :
    (∀ N : ℕ, 4 ≤ N →
    (avg N 4 (fun x => (6*x/5-1-N)^2) < avg N 4 (fun x => (5*x/4-1-N)^2) ↔ 9 ≤ N) ∧
    (avg N 4 (fun x => (5*x/4-1-N)^2) < avg N 4 (fun x => (6*x/5-1-N)^2) ↔ N ≤ 8)) ∧
    (
    avg 40 4 (fun x => (6*x/5-1-40)^2) = 59.368 ∧
    avg 40 4 (fun x => (5*x/4-1-40)^2) = 61.5) :=
  ⟨fun _ => threshold, forty⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket1.Bias
