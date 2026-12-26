import Arche.Lessons.Astra.AnaStepsComputation1.Shared

namespace Arche.Lessons.Astra.AnaStepsComputation1.Necessity

open Shared Finset Filter

variable {m : ℕ} {a b : ℕ → ℝ}

lemma scaled (a x : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    lhs m a (fun j => x j / c) k = lhs m a x k / c := by
  simp only [lhs,smul_eq_mul,← mul_div_assoc, Finset.sum_div]

/-- Divide an unbounded recurrence by the square root of its running maximum.
The starts then vanish but some value on each sufficiently long grid exceeds one. -/
theorem stability (hc : converges m a b) : stable m a := by
  intro x hx
  by_contra! unbounded
  have peak (N : ℕ) : ∃ i ≤ N, ∀ j ≤ N, ‖x j‖ ≤ ‖x i‖ := by
    obtain ⟨i,hi,h⟩ := (range (N+1)).exists_max_image (fun j => ‖x j‖)
      ⟨0,by simp⟩
    exact ⟨i,by simpa using hi,fun j hj => h j (by simpa using hj)⟩
  choose i hi hmax using peak
  let c (N) := ‖x (i N)‖
  have large (C : ℝ) : ∀ᶠ N in atTop, C < c N := by
    obtain ⟨j,hj⟩ := unbounded C
    filter_upwards [eventually_ge_atTop j] with N hN
    exact hj.trans_le (hmax N j hN)
  let z (N j : ℕ) := x j / Real.sqrt (c N)
  have init (ε : ℝ) (he : 0 < ε) : ∀ᶠ N in atTop, ∀ j < m, ‖(0:ℝ) - z N j‖ ≤ ε := by
    filter_upwards [large ((c m/ε)^2)] with N hN j hj
    have hc0 : 0 ≤ c m := norm_nonneg _
    have hl := (Real.lt_sqrt (div_nonneg hc0 he.le)).mpr hN
    have hn : 0 < Real.sqrt (c N) := (div_nonneg hc0 he.le).trans_lt hl
    rw [zero_sub,norm_neg,show z N j = x j / Real.sqrt (c N) from rfl,norm_div,Real.norm_of_nonneg hn.le,
      div_le_iff₀ hn,mul_comm]
    exact (hmax m j hj.le).trans ((div_lt_iff₀ he).mp hl).le
  have all := hc ℝ 1 one_pos (fun _ _ => 0) (fun _ => 0) z continuousOn_const
    ⟨0,le_rfl,by simp⟩ (fun t _ => (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt)
    (fun N k _ => by simp [z,scaled,hx,rhs]) init 1 one_pos
  obtain ⟨N,hn,hN⟩ := (all.and (large 1)).exists
  have h := hn (i N) (hi N)
  have hp := Real.sqrt_pos.mpr (zero_lt_one.trans hN)
  rw [zero_sub,norm_neg,show z N (i N) = x (i N) / Real.sqrt (c N) from rfl,
    norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp,one_mul] at h
  exact (Real.sqrt_lt_self_iff.mpr hN).not_ge h

lemma constant (hm : 0 < m) (ha : a m = 1) (hc : converges m a b) :
    ∑ j ∈ range (m+1), a j = 0 := by
  let x := Shared.solve m a (fun _ => 1) (fun _ => 0)
  have he (k) : lhs m a x k = 0 := equation _ _ _ _ ha k
  have all := hc ℝ 1 one_pos (fun _ _ => 0) (fun _ => 1) (fun _ => x) continuousOn_const
    ⟨0,le_rfl,by simp⟩ (fun t _ => (hasDerivAt_const t (1:ℝ)).hasDerivWithinAt)
    (fun _ k _ => by simp [he,rhs]) (by
      intro ε hε
      exact Eventually.of_forall fun _ j hj => by simp [x,initial _ _ _ _ hj,hε.le])
  have eq (k : ℕ) : x k = 1 := by
    by_cases hk : k = 0
    · subst k
      exact initial _ _ _ _ hm
    by_contra h
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
    obtain ⟨N,hN,hle⟩ := ((all _ (half_pos hp)).and (eventually_ge_atTop k)).exists
    exact (half_lt_self hp).not_ge (hN k hle)
  simpa [lhs,eq] using he 0

lemma slope (hs : ∑ j ∈ range (m+1), a j = 0) (c : ℝ) (k : ℕ) :
    lhs m a (fun j => c * j) k = c * ∑ j ∈ range (m+1), a j * (j:ℝ) := by
  have eq (j : ℕ) : a j * (c * ((k+j:ℕ):ℝ)) =
      (c*k)*a j + c*(a j*(j:ℝ)) := by push_cast; ring
  simp only [lhs,smul_eq_mul,eq,sum_add_distrib,← mul_sum,hs,mul_zero,zero_add]

/-- The linear sequence cannot be a homogeneous solution. -/
lemma simple (hs : ∑ j ∈ range (m+1), a j = 0) (st : stable m a) :
    ∑ j ∈ range (m+1), a j * (j:ℝ) ≠ 0 := by
  intro hz
  obtain ⟨B,hB⟩ := st (fun j => (1:ℝ)*j) (fun k => by rw [slope hs,hz,mul_zero])
  obtain ⟨k,hk⟩ := exists_nat_gt B
  exact hk.not_ge (by simpa using hB k)

/-- For unit forcing, a bounded homogeneous difference determines the limit
of x_N/N, which convergence independently fixes to one. -/
lemma linear (ha : a m = 1) (hc : converges m a b) (hs : ∑ j ∈ range (m+1), a j = 0)
    (st : stable m a) :
    ∑ j ∈ range (m+1), a j * (j:ℝ) = ∑ j ∈ range m, b j := by
  let α := ∑ j ∈ range (m+1), a j * (j:ℝ)
  let β := ∑ j ∈ range m, b j
  have hn : α ≠ 0 := simple hs st
  let c := β/α
  let x := Shared.solve m a (fun j => j) (fun _ => β)
  have he (k) : lhs m a x k = β := equation _ _ _ _ ha k
  have hc' (k) : lhs m a (fun j => c*j) k = β := by
    rw [slope hs]
    exact div_mul_cancel₀ _ hn
  obtain ⟨B,hB⟩ := st (fun j => x j - c*j) (by
    intro k
    rw [show lhs m a (fun j => x j - c*j) k =
        lhs m a x k - lhs m a (fun j => c*j) k by simp only [lhs,smul_sub,sum_sub_distrib],
      he,hc',sub_self])
  have all := hc ℝ 1 one_pos (fun _ _ => 1) (fun t => t) (fun N j => x j / N)
    continuousOn_const ⟨0,le_rfl,by simp⟩ (fun t _ => (hasDerivAt_id' t).hasDerivWithinAt)
    (by intro N k _; rw [scaled,he]; simp [rhs,β,div_eq_mul_inv,mul_comm])
    (by
      intro ε hε
      refine Eventually.of_forall fun N j hj => ?_
      have hx : x j = j := initial _ _ _ _ hj
      simpa [hx,time,div_eq_mul_inv] using hε.le)
  have eq : 1 = c := by
    by_contra ne
    let ε := ‖1-c‖/2
    have ep : 0 < ε := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    obtain ⟨N,hN,hpos,hbig⟩ := ((all ε ep).and
      ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (B/ε))))).exists
    have hp : (0:ℝ) < N := by exact_mod_cast hpos
    have endpt := hN N le_rfl
    rw [time,show (N:ℝ)*(1/N) = 1 by field_simp] at endpt
    have near : ‖x N / N - c‖ < ε := by
      rw [show x N / N - c = (x N - c*N)/N by field_simp,
        norm_div,Real.norm_of_nonneg hp.le,div_lt_iff₀ hp,mul_comm ε]
      exact (hB N).trans_lt ((div_lt_iff₀ ep).mp hbig)
    have triangle := dist_triangle (1:ℝ) (x N / N) c
    simp only [dist_eq_norm] at triangle
    unfold ε at near endpt
    linarith
  exact (one_mul α).symm.trans ((congrArg (· * α) eq).trans (div_mul_cancel₀ _ hn))

theorem necessary {m : ℕ} (hm : 0 < m) (a b : ℕ → ℝ) (ha : a m = 1)
    (hc : converges m a b) : stable m a ∧ consistent m a b := by
  have st := stability hc
  have hs := constant hm ha hc
  exact ⟨st,hs,linear ha hc hs st⟩

end Arche.Lessons.Astra.AnaStepsComputation1.Necessity
