import Mathlib
import Arche.Lessons.FourierSeries.Differences
import Arche.Lessons.Approximation.Equidistribution
open Filter Topology Polynomial
noncomputable section
namespace Arche.Lessons.Equidistribution.Shared
open Arche.Lessons.FourierSeries.Weyl Arche.Lessons.FourierSeries.Differences

/-- The values `p(1), p(2), …`; index `k` stands for the integer `k+1`. -/
def values (p : ℝ[X]) (k : ℕ) : ℝ := p.eval ((k:ℝ)+1)

/-- Equidistribution depends only on the fractional parts. -/
lemma congrFract {x y : ℕ → ℝ} (h : ∀ k, Int.fract (x k) = Int.fract (y k)) (hx : A x) : A y := by
  intro a b ha hab hb
  have := hx a b ha hab hb
  unfold share at *
  simpa only [h] using this

/-- A constant does not matter, by Weyl's criterion. -/
lemma addConst {x : ℕ → ℝ} (c : ℝ) (hx : A x) : A (fun k => x k + c) := by
  apply (test _).mpr
  intro n hn
  have t := ((test _).mp hx n hn).mul_const (wave n c)
  rw [zero_mul] at t
  apply t.congr
  intro N
  simp only [avg, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change wave n (x k) * wave n c = wave n (x k + c)
  rw [form, form, form, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The rotation, from nt.approx.equidistribution. -/
lemma rotation {a : ℝ} (ha : Irrational a) : A (fun k : ℕ => ((k:ℝ)+1)*a) := by
  intro s t hs hst ht
  apply (Arche.Lessons.Approximation.Equidistribution.equidistribution ha hs hst ht).congr
  intro N
  unfold share hit
  rw [Finset.sum_boole]
  simp only [Set.mem_Ico]

/-- Averages over all integers from the averages over each residue class. -/
lemma classesAvg {u : ℕ → ℂ} (hu : ∀ k, ‖u k‖ ≤ 1) {q : ℕ} (hq : 0 < q)
    (h : ∀ r < q, Tendsto (avg (fun m => u (q*m+r))) atTop (𝓝 0)) :
    Tendsto (avg u) atTop (𝓝 0) := by
  have split (M : ℕ) : ∑ k ∈ Finset.range (q*M), u k =
      ∑ r ∈ Finset.range q, ∑ m ∈ Finset.range M, u (q*m+r) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
      simp only [Finset.sum_range_succ]
  have lim : Tendsto (fun N : ℕ => (∑ r ∈ Finset.range q, ‖avg (fun m => u (q*m+r)) (N/q)‖)
      + (q:ℝ)/N) atTop (𝓝 0) := by
    have t1 : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range q, ‖avg (fun m => u (q*m+r)) (N/q)‖)
        atTop (𝓝 (∑ r ∈ Finset.range q, 0)) := by
      apply tendsto_finsetSum
      intro r hr
      have := (h r (Finset.mem_range.mp hr)).norm
      rw [norm_zero] at this
      exact this.comp (Nat.tendsto_div_const_atTop hq.ne')
    simpa using t1.add (tendsto_const_div_atTop_nhds_zero_nat (q:ℝ))
  apply squeeze_zero_norm' _ lim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e : ∑ k ∈ Finset.range N, u k = (∑ r ∈ Finset.range q, ∑ m ∈ Finset.range (N/q), u (q*m+r))
      + ∑ k ∈ Finset.range (N%q), u (q*(N/q)+k) := by
    rw [← split, ← Finset.sum_range_add, Nat.div_add_mod]
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne', e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro r _
    rw [avg, norm_div, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos (N/q) with h0 | h0
    · simp [h0]
    have h0' : (0:ℝ) < (N/q:ℕ) := by exact_mod_cast h0
    rw [div_mul_eq_mul_div, le_div_iff₀ h0']
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact_mod_cast Nat.div_le_self N q
  · refine (bounded (u := fun k => u (q*(N/q)+k)) (fun k => hu _) _).trans ?_
    exact_mod_cast (Nat.mod_lt N hq).le

/-- If each residue class is equidistributed, so is the whole sequence. -/
lemma classes {x : ℕ → ℝ} {q : ℕ} (hq : 0 < q) (h : ∀ r < q, A (fun m => x (q*m+r))) : A x := by
  apply (test x).mpr
  intro n hn
  exact classesAvg (u := fun k => wave n (x k)) (fun k => (unit _ _).le) hq
    (fun r hr => (test _).mp (h r hr) n hn)

/-- The residue classes remove the rational coefficients above the last irrational one. -/
theorem general (H : ∀ p : ℝ[X], 0 < p.natDegree → Irrational p.leadingCoeff → A (values p))
    (p : ℝ[X]) (hp : ∃ j, 0 < j ∧ Irrational (p.coeff j)) : A (values p) := by
  classical
  -- the largest index with an irrational coefficient
  let s := p.support.filter fun j => 0 < j ∧ Irrational (p.coeff j)
  have hs : s.Nonempty := by
    obtain ⟨j,h0,hj⟩ := hp
    exact ⟨j, Finset.mem_filter.mpr ⟨mem_support_iff.mpr hj.ne_zero, h0, hj⟩⟩
  let j := s.max' hs
  obtain ⟨-, j0, hj⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  change 0 < j at j0
  change Irrational (p.coeff j) at hj
  have rat (i : ℕ) (hi : j < i) : ∃ r : ℚ, (r:ℝ) = p.coeff i := by
    by_contra h
    have : i ∈ s := Finset.mem_filter.mpr ⟨mem_support_iff.mpr (fun h0 => h ⟨0, by simp [h0]⟩),
      by omega, h⟩
    exact absurd (s.le_max' i this) (by change ¬ i ≤ j; omega)
  -- a common denominator
  obtain ⟨q,hq,den⟩ : ∃ q : ℕ, 0 < q ∧ ∀ i, j < i → ∃ z : ℤ, (q:ℝ) * p.coeff i = z := by
    let d (i : ℕ) : ℕ := if h : ∃ r : ℚ, (r:ℝ) = p.coeff i then h.choose.den else 1
    have dp (i) : 0 < d i := by
      unfold d; split_ifs with h
      · exact h.choose.den_pos
      · exact one_pos
    refine ⟨∏ i ∈ p.support, d i, Finset.prod_pos fun i _ => dp i, fun i hi => ?_⟩
    by_cases hm : i ∈ p.support
    · have h := rat i hi
      have hd : d i = h.choose.den := dite_eq_left h
      obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem d hm
      refine ⟨c * h.choose.num, ?_⟩
      rw [hc, hd]
      have e : (h.choose.den : ℝ) * p.coeff i = h.choose.num := by
        refine (congrArg ((h.choose.den : ℝ) * ·) h.choose_spec.symm).trans ?_
        exact_mod_cast Rat.den_mul_eq_num _
      push_cast
      linear_combination (c:ℝ) * e
    · exact ⟨0, by simp [notMem_support_iff.mp hm]⟩
  apply classes hq
  intro r _
  let l : ℝ[X] := C (q:ℝ) * X + C ((r:ℝ)+1-q)
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have dl : l.natDegree = 1 := natDegree_linear hq'
  have ll : l.leadingCoeff = q := leadingCoeff_linear hq'
  let low : ℝ[X] := ∑ i ∈ Finset.range (j+1), C (p.coeff i) * X^i
  have clow (i : ℕ) : low.coeff i = if i < j+1 then p.coeff i else 0 := by
    simp [low, coeff_C_mul, coeff_X_pow]
  have dlow : low.natDegree = j := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [clow, ite_eq_right (by omega)]
    · rw [clow, ite_eq_left (by omega)]; exact hj.ne_zero
  let high (x : ℝ) : ℝ := ∑ i ∈ Finset.Ico (j+1) (p.natDegree+1+(j+1)), p.coeff i * x^i
  have dec (x : ℝ) : p.eval x = low.eval x + high x := by
    rw [eval_eq_sum_range' (show p.natDegree < p.natDegree+1+(j+1) by omega) x]
    simp only [low, high, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [Finset.sum_range_add_sum_Ico _ (by omega)]
  let g : ℝ[X] := low.comp l + C (high ((r:ℝ)+1))
  have dc : (low.comp l).natDegree = j := by rw [natDegree_comp, dlow, dl, mul_one]
  have dg : g.natDegree = j := by rw [natDegree_add_C, dc]
  have lg : g.leadingCoeff = p.coeff j * q^j := by
    have : g.leadingCoeff = (low.comp l).leadingCoeff := by
      rw [leadingCoeff, dg, leadingCoeff, dc, coeff_add, coeff_C_of_ne_zero j0.ne', add_zero]
    rw [this, leadingCoeff_comp (by omega), ll, leadingCoeff, dlow, clow, ite_eq_left (by omega)]
  have ig : A (values g) := H g (by omega) (by
    rw [lg]
    exact_mod_cast hj.mul_natCast (pow_ne_zero j hq.ne'))
  apply congrFract _ ig
  intro m
  -- the difference is an integer, because q divides n^i - r^i
  have div (i : ℕ) : ∃ w : ℤ, ((q:ℝ)*m+r+1)^i - ((r:ℝ)+1)^i = q*w := by
    obtain ⟨w,hw⟩ := (show (q:ℤ) ∣ (q*m+r+1) - (r+1) from ⟨m, by ring⟩).trans
      (sub_dvd_pow_sub_pow ((q:ℤ)*m+r+1) (r+1) i)
    exact ⟨w, by exact_mod_cast hw⟩
  have int : ∃ z : ℤ, high ((q:ℝ)*m+r+1) - high ((r:ℝ)+1) = z := by
    simp only [high, ← Finset.sum_sub_distrib]
    have : ∀ i ∈ Finset.Ico (j+1) (p.natDegree+1+(j+1)), ∃ z : ℤ,
        p.coeff i * ((q:ℝ)*m+r+1)^i - p.coeff i * ((r:ℝ)+1)^i = z := by
      intro i hi
      obtain ⟨w,hw⟩ := div i
      obtain ⟨z,hz⟩ := den i (by have := (Finset.mem_Ico.mp hi).1; omega)
      exact ⟨z*w, by push_cast; rw [← hz]; linear_combination p.coeff i * hw⟩
    choose! z hz using this
    exact ⟨∑ i ∈ Finset.Ico (j+1) (p.natDegree+1+(j+1)), z i, by
      push_cast; exact Finset.sum_congr rfl hz⟩
  obtain ⟨z,hz⟩ := int
  have e1 : l.eval ((m:ℝ)+1) = (q:ℝ)*m+r+1 := by simp [l]; ring
  have e2 : values p (q*m+r) = values g m + z := by
    simp only [values, g, eval_add, eval_comp, eval_C, e1]
    rw [dec, ← hz]
    push_cast
    ring_nf
  rw [e2, Int.fract_add_intCast]

end Arche.Lessons.Equidistribution.Shared
