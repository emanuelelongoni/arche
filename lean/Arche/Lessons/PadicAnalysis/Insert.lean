import Arche.Lessons.PadicAnalysis.Sums

/-! Numbers inserted in identities of formal power series. All products are multiplied out, and the
theorem on double series allows to sum by the total exponent. -/

open Filter Topology Finset PowerSeries
namespace Arche.Lessons.PadicAnalysis.Insert
open Shared Sums

variable {K : Type*} [NormedField K]

/-- A series may begin with `i` zeros. -/
lemma sums_shift {y : ℕ → K} {l : K} (h : Sums y l) (i : ℕ) :
    Sums (fun n => if i ≤ n then y (n-i) else 0) l := by
  unfold Sums at h ⊢
  rw [← tendsto_add_atTop_iff_nat i]
  refine h.congr fun n => ?_
  rw [add_comm n i, sum_range_add, sum_eq_zero fun j hj => ite_eq_right (by simpa using hj), zero_add]
  exact sum_congr rfl fun j _ => by simp

variable [IsUltrametricDist K]

/-- If `|g n| ≤ C θ^n`, then the coefficient of `X^N` in `g^k` has at most the size `C^k θ^N`. -/
lemma coeff_pow_le {g : K⟦X⟧} {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (h : ∀ n, ‖coeff n g‖ ≤ C * θ^n) (k N : ℕ) : ‖coeff N (g^k)‖ ≤ C^k * θ^N := by
  induction k generalizing N with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs with e
    · simp [e]
    · simpa using pow_nonneg hθ N
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q hq => ?_
    rw [norm_mul, ← mem_antidiagonal.mp hq]
    calc _ ≤ (C^k * θ^q.1) * (C * θ^q.2) := by
          gcongr
          · exact ih _
          · exact h _
      _ = _ := by ring

variable [CompleteSpace K]

/-- The product of two series. -/
lemma sums_mul {f g : K⟦X⟧} {x a b : K} (ha : Sums (fun n => coeff n f * x^n) a)
    (hb : Sums (fun n => coeff n g * x^n) b) : Sums (fun n => coeff n (f*g) * x^n) (a*b) := by
  let A (n : ℕ) := coeff n f * x^n
  let B (n : ℕ) := coeff n g * x^n
  obtain ⟨C, hC⟩ := (tendsto_zero_iff_norm_tendsto_zero.mp ha.tendsto).bddAbove_range
  obtain ⟨D, hD⟩ := (tendsto_zero_iff_norm_tendsto_zero.mp hb.tendsto).bddAbove_range
  have hA (n : ℕ) : ‖A n‖ ≤ max C D + 1 := by
    linarith [hC ⟨n, rfl⟩, le_max_left C D]
  have hB (n : ℕ) : ‖B n‖ ≤ max C D + 1 := by
    linarith [hD ⟨n, rfl⟩, le_max_right C D]
  have pos : 0 < max C D + 1 := by
    have : 0 ≤ D := (norm_nonneg _).trans (hD ⟨0, rfl⟩)
    linarith [le_max_right C D]
  have large {y : ℕ → K} (hy : Tendsto y atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
      {n | δ < ‖y n‖}.Finite := by
    rw [← Nat.cofinite_eq_atTop, Metric.tendsto_nhds] at hy
    exact (hy δ hδ).subset fun n hn => by simpa using (le_of_lt hn : δ ≤ ‖y n‖)
  have few : FewLarge fun i n => if i ≤ n then A i * B (n-i) else 0 := by
    intro ε he
    have hδ : 0 < ε / (max C D + 1) := div_pos he pos
    refine (((large ha.tendsto hδ).prod (large hb.tendsto hδ)).image
      fun q => (q.1, q.1 + q.2)).subset ?_
    rintro ⟨i, n⟩ hq
    simp only [Set.mem_ofPred_eq] at hq
    split_ifs at hq with le
    · rw [norm_mul] at hq
      refine ⟨(i, n-i), ⟨?_, ?_⟩, by simp [le]⟩
      · exact (div_lt_iff₀ pos).mpr (hq.trans_le (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)))
      · refine (div_lt_iff₀ pos).mpr (hq.trans_le ?_)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)
    · rw [norm_zero] at hq
      exact (hq.not_gt he).elim
  obtain ⟨r, c, s, hr, hc, hs, ht⟩ := double _ few
  have row (i : ℕ) : r i = A i * b := (hr i).unique
    (((sums_shift hb i).mul_left (A i)).congr fun n => by split_ifs <;> simp [B])
  have col (n : ℕ) : c n = coeff n (f*g) * x^n := by
    rw [(hc n).unique (sums_finite (n+1) fun i hi => ite_eq_right (by omega)), coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g), sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [ite_eq_left le]
    simp only [A, B]
    rw [← Nat.add_sub_cancel' le, pow_add, Nat.add_sub_cancel' le]
    ring
  have : s = a * b := hs.unique ((ha.mul_right b).congr fun i => (row i).symm)
  exact this ▸ ht.congr col

lemma sums_pow {g : K⟦X⟧} {x y : K} (h : Sums (fun n => coeff n g * x^n) y) (k : ℕ) :
    Sums (fun n => coeff n (g^k) * x^n) (y^k) := by
  induction k with
  | zero =>
    have := sums_finite (x := fun n => coeff n (g^0) * x^n) 1 fun n hn => by
      rw [pow_zero, coeff_one, ite_eq_right (by omega), zero_mul]
    simpa using this
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact sums_mul ih h

/-- Insert `y = g(x)` in `f`. If the terms that belong to the total exponent `N` are bounded by
`B N`, and `B N` tends to zero, then `f(g(x))` is the value at `x` of the formal series `f ∘ g`. -/
theorem insert {f g : K⟦X⟧} (g0 : constantCoeff g = 0) {x y : K}
    (h : Sums (fun n => coeff n g * x^n) y) {B : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (bound : ∀ k N, k ≤ N → ‖coeff k f * (coeff N (g^k) * x^N)‖ ≤ B N) :
    ∃ s, Sums (fun k => coeff k f * y^k) s ∧ Sums (fun N => coeff N (f.subst g) * x^N) s := by
  -- a product of `k` terms has at least the total exponent `k`
  have van (k N : ℕ) (hN : N < k) : coeff N (g^k) = 0 :=
    X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr g0) k) N hN
  have few : FewLarge fun k N => coeff k f * (coeff N (g^k) * x^N) := by
    refine fewLarge hB (fun k N => ?_) fun k N hN => by rw [van k N hN, zero_mul, mul_zero]
    by_cases le : k ≤ N
    · exact bound k N le
    · rw [van k N (not_le.mp le), zero_mul, mul_zero, norm_zero]
      exact (norm_nonneg _).trans (bound N N le_rfl)
  obtain ⟨r, c, s, hr, hc, hs, ht⟩ := double _ few
  refine ⟨s, hs.congr fun k => (hr k).unique ((sums_pow h k).mul_left _), ht.congr fun N => ?_⟩
  rw [(hc N).unique (sums_finite (N+1) fun k hk => by rw [van k N (by omega), zero_mul, mul_zero]),
    coeff_subst' (HasSubst.of_constantCoeff_zero' g0),
    finsum_eq_sum_of_support_subset (s := range (N+1)) _ ?_, sum_mul]
  · exact sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_assoc]
  · intro k hk
    by_contra hk'
    rw [coe_range, Set.mem_Iio] at hk'
    exact hk (by simp only [van k N (by omega), smul_zero])

/-- The formal identity `log (F G) = log F + log G`. Both sides have the derivative `F'/F + G'/G`. -/
lemma formal_log_mul {A : Type*} [Field A] [Algebra ℚ A] {F G : A⟦X⟧} (hF : constantCoeff F = 1)
    (hG : constantCoeff G = 1) : logOf (F * G) = logOf F + logOf G := by
  have : HasUniqueDiv A := .of_module_rat A
  have key {H : A⟦X⟧} (hH : constantCoeff H = 1) : d⁄dX (logOf H) * H = d⁄dX H := by
    have s : HasSubst (H - 1) := HasSubst.of_constantCoeff_zero' (by simp [hH])
    have e := congrArg (PowerSeries.subst (H - 1)) (derivative_log_mul_one_add_X (A := A))
    rw [subst_mul s, subst_add s, subst_X s, ← coe_substAlgHom s, map_one, coe_substAlgHom s,
      add_sub_cancel] at e
    rw [logOf_eq, derivative_subst s, map_sub, derivative_one, sub_zero, mul_right_comm, e, one_mul]
  have hFG : constantCoeff (F * G) = 1 := by rw [map_mul, hF, hG, one_mul]
  refine derivative.ext ?_ ?_
  · have ne : F * G ≠ 0 := fun h => by simp [h] at hFG
    refine mul_right_cancel₀ ne ?_
    rw [key hFG, map_add, Derivation.leibniz, ← key hF, ← key hG, smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_add, constantCoeff_logOf hF, constantCoeff_logOf hG, constantCoeff_logOf hFG, add_zero]

end Arche.Lessons.PadicAnalysis.Insert
