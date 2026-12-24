import Mathlib
import Arche.Lessons.FourierSeries.Weyl
open MeasureTheory Filter Topology ComplexConjugate
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierSeries.Differences
open Arche.Lessons.FourierSeries.Weyl
open Arche.Lessons.FourierSeries.Smooth Finset
variable {u : ℕ → ℂ}
def corr (u : ℕ → ℂ) (h j k : ℕ) := u (k+h) * conj (u (k+j))
def block (u : ℕ → ℂ) (H k : ℕ) := ∑ h ∈ range H, u (k+h)

lemma bounded (hu : ∀ k, ‖u k‖ ≤ 1) (N : ℕ) : ‖∑ k ∈ range N, u k‖ ≤ N := by
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := range N) (fun k _ => hu k)

lemma boundary (hu : ∀ k, ‖u k‖ ≤ 1) (h N : ℕ) :
    ‖avg u N - avg (fun k => u (k+h)) N‖ ≤ 2*h / (N : ℝ) := by
  simp only [avg, ← sub_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := (sum_range_add u N h).symm.trans ((congrArg (fun m => ∑ i ∈ range m, u i)
    (Nat.add_comm N h)).trans (sum_range_add u h N))
  simp_rw [Nat.add_comm h] at he
  rw [show (∑ k ∈ range N, u k) - ∑ k ∈ range N, u (k+h) =
      (∑ k ∈ range h, u k) - ∑ k ∈ range h, u (N+k) by linear_combination (norm := abel) he]
  exact (norm_sub_le _ _).trans (by linarith [bounded hu h, bounded (u := fun k => u (N+k)) (fun k => hu _) h])

lemma corrBound (hu : ∀ k, ‖u k‖ ≤ 1) (h j k : ℕ) : ‖corr u h j k‖ ≤ 1 := by
  simp only [corr,norm_mul,RCLike.norm_conj]
  exact (mul_le_mul (hu _) (hu _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

def Cancel (u : ℕ → ℂ) := ∀ h : ℕ, 0 < h → Tendsto (avg (corr u h 0)) atTop (𝓝 0)

lemma off (hu : ∀ k, ‖u k‖ ≤ 1) (hc : Cancel u) {h j : ℕ} (hne : h ≠ j) :
    Tendsto (avg (corr u h j)) atTop (𝓝 0) := by
  have forward (i l : ℕ) (hl : l < i) : Tendsto (avg (corr u i l)) atTop (𝓝 0) := by
    let v := corr u (i-l) 0
    have t : Tendsto (fun N => avg v N - avg (fun k => v (k+l)) N) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        (fun _ => norm_nonneg _) (boundary (corrBound hu _ _) l)
    have hv : (fun k => v (k+l)) = corr u i l := by
      ext1 k
      simp [v,corr,show k+l+(i-l) = k+i by omega]
    simpa [hv,v] using (hc (i-l) (by omega)).sub t
  rcases hne.lt_or_gt with h'|h'
  · have t := (forward j h h').conj
    unfold avg
    simpa [avg,corr,map_sum,mul_comm] using t
  exact forward h j h'

def major (u : ℕ → ℂ) (h j N : ℕ) : ℝ :=
  if h = j then 1 else ‖avg (corr u h j) N‖

lemma large (hu : ∀ k, ‖u k‖ ≤ 1) (hc : Cancel u) {H : ℕ} (hH : 0 < H) :
    ∀ᶠ N in atTop, ∑ h ∈ range H, ∑ j ∈ range H, major u h j N < 2*(H : ℝ) := by
  have lim : Tendsto (fun N => ∑ h ∈ range H, ∑ j ∈ range H, major u h j N)
      atTop (𝓝 (∑ h ∈ range H, ∑ j ∈ range H, if h = j then (1 : ℝ) else 0)) := by
    apply tendsto_finsetSum
    intro h _
    apply tendsto_finsetSum
    intro j _
    unfold major
    by_cases he : h = j
    · simp [he]
    simpa [he] using (off hu hc he).norm
  refine lim.eventually (gt_mem_nhds ?_)
  simp
  rw [filter_true_of_mem (fun i hi => mem_range.mp hi), card_range]
  linarith [show (0 : ℝ) < H by exact_mod_cast hH]

lemma cauchy (v : ℕ → ℂ) {N : ℕ} (hn : 0 < N) :
    ‖avg v N‖^2 ≤ (∑ k ∈ range N, ‖v k‖^2) / N := by
  have cs := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) (fun k => ‖v k‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at cs
  rw [avg,norm_div,Complex.norm_natCast,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range N) v) 2).trans cs
  convert mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) N) using 1
  ring

lemma expand (u : ℕ → ℂ) (H N : ℕ) :
    (∑ k ∈ range N, ‖block u H k‖^2) / N =
    ∑ h ∈ range H, ∑ j ∈ range H, (avg (corr u h j) N).re := by
  simp only [avg,Complex.div_natCast_re,Complex.re_sum,← sum_div]
  congr 1
  rw [sum_comm (s := range H) (t := range H)]
  simp_rw [sum_comm (s := range H) (t := range N)]
  apply sum_congr rfl
  intro k _
  simp only [← Complex.re_sum,corr,← sum_mul,← mul_sum,← map_sum,block,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma blockBound (hu : ∀ k, ‖u k‖ ≤ 1) (hc : Cancel u) {H : ℕ} (hH : 0 < H) :
    ∀ᶠ N in atTop, ‖avg (block u H) N‖^2 < 2*(H : ℝ) := by
  filter_upwards [large hu hc hH, eventually_gt_atTop 0] with N hN hn
  apply lt_of_le_of_lt (cauchy _ hn)
  rw [expand]
  apply lt_of_le_of_lt _ hN
  refine sum_le_sum fun h _ => sum_le_sum fun j _ => ?_
  apply (Complex.re_le_norm _).trans
  unfold major
  split
  · rw [avg,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
    exact bounded (corrBound hu h j) N
  exact le_rfl

lemma close (hu : ∀ k, ‖u k‖ ≤ 1) (H N : ℕ) :
    (H : ℝ) * ‖avg u N‖ ≤ H * (2*(H : ℝ)/N) + ‖avg (block u H) N‖ := by
  have he : (H : ℂ) * avg u N - avg (block u H) N =
      ∑ h ∈ range H, (avg u N - avg (fun k => u (k+h)) N) := by
    simp only [avg,block,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_div]
    rw [sum_comm]
  rw [← Complex.norm_natCast H, ← norm_mul]
  apply (norm_le_norm_sub_add _ (avg (block u H) N)).trans
  rw [he,Complex.norm_natCast]
  gcongr
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := range H) (fun h hh => (boundary hu h N).trans
    (show 2*(h : ℝ)/N ≤ 2*(H : ℝ)/N by have := mem_range.mp hh; gcongr))

/-- ana.fourier.differences.proof (a). Average H translates, square and separate the diagonal. -/
theorem cancel (hu : ∀ k, ‖u k‖ ≤ 1) (hc : Cancel u) : Tendsto (avg u) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨H,h⟩ := exists_nat_gt (8 / ε^2)
  have hH : (0 : ℝ) < H := lt_trans (by positivity) h
  have t : Tendsto (fun N : ℕ => 2*(H : ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (gt_mem_nhds (half_pos he)), blockBound hu hc (by exact_mod_cast hH : 0 < H)]
    with N hn hb
  have small : ‖avg (block u H) N‖ < (H : ℝ)*ε/2 := by
    by_contra! hbad
    have := pow_le_pow_left₀ (by positivity) hbad 2
    nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp h) hH]
  rw [dist_zero_right]
  apply lt_of_mul_lt_mul_left _ hH.le
  nlinarith [close hu H N,mul_lt_mul_of_pos_left hn hH]

def wave (n : ℤ) (x : ℝ) : ℂ := e n x
lemma form (n : ℤ) (x : ℝ) : wave n x = Complex.exp (w*n*x) := by
  rw [wave,e,AddCircle.fourier_coe_apply,Complex.ofReal_one,div_one]; rfl

lemma unit (n : ℤ) (x : ℝ) : ‖wave n x‖ = 1 := Circle.norm_coe _

lemma ratio (n : ℤ) (x y : ℝ) : wave n x * conj (wave n y) = wave n (x-y) := by
  rw [wave,wave,wave,e,← AddCircle.fourier_neg]
  simp only [AddCircle.fourier_coe_apply,← Complex.exp_add, Complex.ofReal_sub, Int.cast_neg]
  congr 1
  ring

lemma nontrivial {n : ℤ} (hn : n ≠ 0) {α : ℝ} (ha : Irrational α) : wave n α ≠ 1 := by
  rw [form,Ne,Complex.exp_eq_one_iff]
  rintro ⟨m,hm⟩
  apply (ha.intCast_mul hn).ne_int m
  apply Complex.ofReal_injective
  push_cast
  apply mul_left_cancel₀ wn
  rw [← mul_assoc,hm,mul_comm]
  rfl

lemma geometric (c z : ℂ) (hz : z ≠ 1) (hu : ‖z‖ = 1) :
    Tendsto (avg (fun k => c * z^k)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := ‖c‖ * (2/‖z-1‖)) tendsto_natCast_atTop_atTop)
    (fun _ => norm_nonneg _) ?_
  intro N
  dsimp only [avg]
  rw [← mul_sum, geom_sum_eq hz, norm_div, Complex.norm_natCast, norm_mul, norm_div]
  gcongr
  exact (norm_sub_le _ _).trans (by simp [hu]; norm_num)

lemma test (x : ℕ → ℝ) : A x ↔ Criter x := (weyl x).1.trans (weyl x).2

/-- ana.fourier.differences.proof (b). Apply the correlation criterion to each wave. -/
theorem differences (x : ℕ → ℝ) (h : ∀ l : ℕ, 0 < l → A (fun k => x (k+l)-x k)) : A x := by
  apply (test x).mpr
  intro n hn
  apply cancel (u := fun k => wave n (x k)) (fun k => (unit _ _).le)
  intro l hl
  unfold corr
  simp only [add_zero,ratio]
  exact (test _).mp (h l hl) n hn

/-- ana.fourier.differences.proof (c). The quadratic phase has geometric correlations. -/
theorem quadratic {α : ℝ} (ha : Irrational α) : A (fun k : ℕ => ((k : ℝ)+1)^2 * α) := by
  apply (test _).mpr
  intro n hn
  let u (k : ℕ) := wave n (((k : ℝ)+1)^2 * α)
  apply cancel (u := u) (fun k => (unit _ _).le)
  intro l hl
  let z := wave (2*n*l) α
  have hz : z ≠ 1 := nontrivial (mul_ne_zero (mul_ne_zero (by decide) hn)
    (by exact_mod_cast hl.ne')) ha
  have eq : corr u l 0 = fun k => wave n ((l : ℝ)^2*α) * z * z^k := by
    funext k
    simp only [corr,u,add_zero,ratio]
    simp only [z,form,← Complex.exp_natCast_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [eq]
  exact geometric _ _ hz (unit _ _)

/-- ana.fourier.differences.proof. Correlation cancellation and its two applications. -/
theorem vanDerCorput :
    (∀ v : ℕ → ℂ, (∀ k, ‖v k‖ ≤ 1) → Cancel v → Tendsto (avg v) atTop (𝓝 0)) ∧
    (∀ x : ℕ → ℝ, (∀ l : ℕ, 0 < l → A (fun k => x (k+l)-x k)) → A x) ∧
    (∀ α : ℝ, Irrational α → A (fun k : ℕ => ((k : ℝ)+1)^2 * α)) :=
  ⟨fun _ => cancel, differences, fun _ => quadratic⟩
