import Mathlib

open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.BohrMollerup

noncomputable def P (x : ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, (x + (i:ℝ))
noncomputable def G (x : ℝ) (n : ℕ) := (n.factorial:ℝ) * (n:ℝ)^x / P x (n+1)

lemma pp {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < P x n :=
  Finset.prod_pos fun i _ => by positivity

variable {f : ℝ → ℝ} (hp : ∀ x > 0, 0 < f x) (ho : f 1 = 1)
  (hr : ∀ x > 0, f (x+1) = x*f x) (hc : ConvexOn ℝ (Ioi 0) (log ∘ f))

include hr in
lemma iterate {x : ℝ} (hx : 0 < x) (n : ℕ) : f (x+n) = P x n * f x := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, hr _ (by positivity), ih]
    simp only [P, Finset.prod_range_succ]
    ring

include hr ho in
lemma integers (n : ℕ) : f (n+1) = n.factorial := by
  induction n with
  | zero => simpa
  | succ n ih => rw [Nat.cast_succ, hr _ (by positivity), ih, Nat.factorial_succ]; push_cast; rfl

include hp ho hr hc in
lemma bounds {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) (n : ℕ) (hn : 0 < n) :
    G x n ≤ f x ∧ f x * (n / ((n:ℝ)+x)) ≤ G x n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (n:ℝ)+1 := by positivity
  have fact := integers ho hr n
  have logstep : log (f (n+1)) = log (f n) + log n := by
    rw [hr _ hn', log_mul hn'.ne' (hp _ hn').ne', add_comm]
  have low := (convexOn_iff_slope_mono_adjacent.mp hc).2
    (x := (n:ℝ)) (y := (n:ℝ)+1) (z := (n:ℝ)+1+x)
    hn' (by simp; positivity) (by linarith) (by linarith)
  simp only [Function.comp_apply, add_sub_cancel_left, div_one] at low
  rw [le_div_iff₀ hx] at low
  have high := hc.2 (x := (n:ℝ)) (y := (n:ℝ)+1) hn' hn1 (sub_nonneg.mpr hu)
    hx.le (sub_add_cancel 1 x)
  simp only [Function.comp_apply, smul_eq_mul] at high
  rw [show (1-x)*n+x*(n+1) = x+n by ring] at high
  have lower : f (n+1)*(n:ℝ)^x ≤ f (n+1+x) := by
    apply (log_le_log_iff (mul_pos (hp _ hn1) (rpow_pos_of_pos hn' _))
      (hp _ (by positivity))).mp
    rw [log_mul (hp _ hn1).ne' (by positivity), log_rpow hn']
    rw [logstep] at low ⊢
    linarith
  have upper : f (x+n) ≤ f n*(n:ℝ)^x := by
    apply (log_le_log_iff (hp _ (by positivity))
      (mul_pos (hp _ hn') (rpow_pos_of_pos hn' _))).mp
    rw [log_mul (hp _ hn').ne' (by positivity), log_rpow hn']
    rw [logstep] at high
    linarith
  rw [fact, add_comm _ x, ← Nat.cast_succ, iterate hr hx] at lower
  rw [iterate hr hx] at upper
  unfold G
  constructor
  · rw [div_le_iff₀ (pp hx _), mul_comm (f x)]
    exact lower
  · rw [← fact, hr _ hn', le_div_iff₀ (pp hx _),
      show P x (n+1) = P x n * (x+n) by simp [P, Finset.prod_range_succ]]
    have h := mul_le_mul_of_nonneg_left upper hn'.le
    rw [add_comm x (n:ℝ)]
    field_simp
    linarith

lemma shift {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    G (x+1) n = G x n * (x * (n / ((n:ℝ)+(x+1)))) := by
  have id : P (x+1) n * x = P x (n+1) := by
    unfold P
    rw [Finset.prod_range_succ' (fun i => x+(i:ℝ))]
    simp [add_assoc, add_comm (1:ℝ)]
  have h : P (x+1) (n+1) = P (x+1) n * ((n:ℝ)+(x+1)) := by
    simp [P, Finset.prod_range_succ, add_comm (n:ℝ)]
  have p := pp (show 0 < x+1 by positivity) n
  unfold G
  rw [h, ← id, rpow_add_one (by positivity : (n:ℝ) ≠ 0)]
  field_simp

include hp ho hr hc in
lemma limit {x : ℝ} (hx : 0 < x) : Tendsto (G x) atTop (𝓝 (f x)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt x
  induction m generalizing x with
  | zero => simp at hm; linarith
  | succ m ih =>
    by_cases hu : x ≤ 1
    · have h := (tendsto_natCast_div_add_atTop x).const_mul (f x)
      rw [mul_one] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
        ((eventually_gt_atTop 0).mono fun n hn => (bounds hp ho hr hc hx hu n hn).2)
        ((eventually_gt_atTop 0).mono fun n hn => (bounds hp ho hr hc hx hu n hn).1)
    · rw [Nat.cast_succ] at hm
      have hy : 0 < x-1 := by linarith
      have h := (ih hy (by linarith)).mul
        ((tendsto_natCast_div_add_atTop (x-1+1)).const_mul (x-1))
      rw [mul_one, mul_comm (f _), ← hr _ hy, sub_add_cancel] at h
      exact h.congr' ((eventually_gt_atTop 0).mono fun n hn => by
        simpa using (shift hy n hn).symm)

/-- ana.gamma.bohr-mollerup.proof, uniqueness and the Euler limit. -/
theorem uniqueness (hp : ∀ x > 0, 0 < f x) (ho : f 1 = 1)
    (hr : ∀ x > 0, f (x+1) = x*f x) (hc : ConvexOn ℝ (Ioi 0) (log ∘ f)) :
    EqOn f Gamma (Ioi 0) ∧ ∀ x > 0, Tendsto (G x) atTop (𝓝 (Gamma x)) := by
  have hg : ∀ x > 0, Tendsto (G x) atTop (𝓝 (Gamma x)) :=
    fun _ hx => limit (fun _ h => Gamma_pos_of_pos h) Gamma_one
      (fun _ h => Gamma_add_one h.ne') convexOn_log_Gamma hx
  exact ⟨fun x hx => tendsto_nhds_unique (limit hp ho hr hc hx) (hg x hx), hg⟩

end Arche.Lessons.GammaFunction.BohrMollerup
