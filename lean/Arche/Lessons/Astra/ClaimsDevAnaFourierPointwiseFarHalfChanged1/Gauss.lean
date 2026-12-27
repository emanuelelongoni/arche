import Arche.Lessons.FourierSeries.Pointwise
import Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Fresnel

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Gauss

open Arche.Lessons.FourierSeries Smooth Complex Filter Set Finset
open scoped Real Topology
noncomputable section

def chirp (N : ℕ) (x : ℝ) := Complex.exp (w * (x:ℂ)^2 / N)
def G (N : ℕ) := ∑ j ∈ range N, chirp N j
def period (N : ℕ) (x : ℝ) := ∑ j ∈ range N, chirp N (x + j)
def l : ℝ := -1/2

variable {N : ℕ} (h : 0 < N)

lemma period_diff (N : ℕ) : Differentiable ℝ (period N) := by
  unfold period chirp
  change Differentiable ℝ (fun x : ℝ => ∑ j ∈ range N, Complex.exp (w * (ofRealCLM (x+j))^2 / N))
  fun_prop

include h in
lemma endpoints : period N l = period N (l+1) := by
  have ne : (N:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have e : chirp N (l+N) = chirp N (l+0) := by
    unfold chirp
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨(N:ℤ)-1,?_⟩
    unfold l w
    push_cast
    field_simp
    ring
  have a := (Finset.sum_range_succ (fun j : ℕ => chirp N (l+j)) N).symm.trans
    (Finset.sum_range_succ' (fun j : ℕ => chirp N (l+j)) N)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero,e,← add_assoc,
    show ∀ j : ℕ, l + (j:ℝ) + 1 = l + 1 + j by intro j; ring] at a
  exact add_right_cancel a

def f (h : 0 < N) : F :=
  ⟨AddCircle.liftIco 1 l (period N),AddCircle.liftIco_continuous (endpoints h)
    (period_diff N).continuous.continuousOn⟩

lemma coe_f (h : 0 < N) (x : ℝ) (hx : x ∈ Set.Icc l (l+1)) : f h (x:T) = period N x := by
  rcases hx.2.eq_or_lt with rfl|lt
  · rw [AddCircle.coe_add,AddCircle.coe_period,add_zero,← endpoints h]
    exact AddCircle.liftIco_coe_apply (f := period N) (show l ∈ Set.Ico l (l+1) from ⟨le_rfl,by linarith⟩)
  exact AddCircle.liftIco_coe_apply (f := period N) (show x ∈ Set.Ico l (l+1) from ⟨hx.1,lt⟩)

/-- Centre the defining period on zero, so that the pointwise theorem applies at a smooth point.
The translated endpoints still match because the extra phase is an integer. -/
lemma at_zero (h : 0 < N) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc (-(M:ℤ)) M, a (f h) n) atTop (𝓝 (G N)) := by
  have eq : (fun x : ℝ => f h (x:T)) =ᶠ[𝓝 0] period N := by
    filter_upwards [Icc_mem_nhds (show l < 0 by unfold l; norm_num)
      (show (0:ℝ) < l+1 by unfold l;norm_num)] with x hx using coe_f h x hx
  have lim := Pointwise.pointwise (f h) 0 ((period_diff N 0).congr_of_eventuallyEq eq)
  rw [eq.eq_of_nhds] at lim
  simpa [G,period,e] using lim

def weighted (N : ℕ) (n : ℤ) (y : ℝ) := Complex.exp (-w*n*y) * chirp N y
lemma continuous_weight (N : ℕ) (n : ℤ) : Continuous (weighted N n) := by
  unfold weighted chirp; fun_prop

lemma merged (h : 0 < N) (n : ℤ) :
    a (f h) n = ∫ y in l..l+N, weighted N n y := by
  rw [a, AddCircle.fourierCoeff_eq_intervalIntegral _ _ l, div_one,one_smul]
  let b := fun j : ℕ => l+(j:ℝ)
  have c := continuous_weight N n
  calc
    _ = ∫ x in l..l+1, ∑ j ∈ range N, weighted N n (x + j) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [coe_f h x hx,AddCircle.fourier_coe_apply,Complex.ofReal_one,div_one,period,
        smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold weighted
      congr 1
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨n*j,?_⟩
      unfold w
      push_cast
      ring
    _ = ∑ j ∈ range N, ∫ y in b j..b (j+1), weighted N n y := by
      rw [intervalIntegral.integral_finsetSum (f := fun j : ℕ => fun x : ℝ => weighted N n (x+j))
        (fun j _ => (show Continuous (fun x : ℝ => weighted N n (x+j)) by fun_prop).intervalIntegrable _ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_comp_add_right]
      simp [b,add_assoc, add_comm (1:ℝ)]
    _ = _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => c.intervalIntegrable _ _)]
      simp [b]

def wave (x : ℝ) : ℂ := Complex.exp (w * (x : ℂ)^2)
def phase (N : ℕ) (n : ℤ) := Complex.exp (-w*N*(n:ℂ)^2/4)
def u (N : ℕ) (n : ℤ) : ℝ := (l - N*n/2)/Real.sqrt N
def H (x : ℝ) := ∫ t in (0:ℝ)..x, wave t
def B (N : ℕ) (n : ℤ) := phase N n * H (u N n)

lemma phase_step (N : ℕ) (n : ℤ) : phase N (n-2) = phase N n := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨N*(n-1),?_⟩
  unfold w
  push_cast
  ring

lemma phase_even (N : ℕ) (k : ℤ) : phase N (2*k) = 1 := by
  unfold phase w
  rw [← Complex.exp_int_mul_two_pi_mul_I (-N*k^2)]
  congr 1
  push_cast
  ring

lemma phase_odd (N : ℕ) (k : ℤ) : phase N (2*k+1) = Complex.I ^ (-(N:ℤ)) := by
  rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_intCast_mul]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-N*(k^2+k),?_⟩
  unfold w
  push_cast
  ring

lemma square (h : 0 < N) (n : ℤ) (x : ℝ) :
    weighted N n x = phase N n * wave ((x - N*n/2) / Real.sqrt N) := by
  have ne : (N:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have sq : (Real.sqrt N : ℂ)^2 = N := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  unfold weighted phase wave chirp
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  rw [div_pow _ (Real.sqrt N:ℂ),sq]
  field_simp
  ring

lemma split (x y : ℝ) : (∫ t in x..y, wave t) = H y - H x := by
  have c : Continuous wave := by unfold wave; fun_prop
  unfold H
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 x) (c.intervalIntegrable x y))

lemma coefficient (h : 0 < N) (n : ℤ) :
    a (f h) n = (Real.sqrt N:ℂ) * (B N (n-2) - B N n) := by
  rw [merged h]
  simp_rw [square h n]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => wave (x / Real.sqrt N)) ((N:ℝ)*n/2),
    intervalIntegral.integral_comp_div wave (by positivity : Real.sqrt N ≠ 0), Complex.real_smul,
    split, show (l + N - N*n/2)/Real.sqrt N = u N (n-2) by unfold u; push_cast; ring]
  unfold B
  rw [phase_step]
  unfold u
  ring

lemma telescope (b : ℤ → ℂ) (M : ℕ) :
    (∑ n ∈ Finset.Icc (-(M:ℤ)) M, (b (n-2) - b n)) =
      b (-M-2) + b (-M-1) - b (M-1) - b M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc (-(↑(m+1) : ℤ)) (m+1 : ℕ) =
      insert (-(m : ℤ)-1) (insert ((m : ℤ)+1) (Finset.Icc (-m : ℤ) m)) by
        ext; simp; omega, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
    push_cast
    ring_nf

/-- Even and odd frequencies each tile the line by adjacent integration intervals. -/
lemma bands (h : 0 < N) (k : ℕ) :
    (∑ n ∈ Finset.Icc (-((2*k:ℕ):ℤ)) (2*k:ℕ), a (f h) n) =
      (Real.sqrt N : ℂ) *
      ((H (u N (-(2*k)-2)) - H (u N (2*k))) +
      Complex.I ^ (-(N:ℤ)) * (H (u N (-(2*k)-1)) - H (u N (2*k-1)))) := by
  simp_rw [coefficient h]
  rw [← Finset.mul_sum, telescope]
  push_cast
  unfold B
  rw [show -(2*(k:ℤ))-2 = 2*(-k-1) by ring, show -(2*(k:ℤ))-1 = 2*(-k-1)+1 by ring,
    show 2*(k:ℤ)-1 = 2*((k:ℤ)-1)+1 by ring, phase_even, phase_odd, phase_odd, phase_even]
  ring

def Limit (C : ℂ) := Tendsto (fun p : ℝ × ℝ => ∫ x in -p.1..p.2, wave x) atTop (𝓝 C)

lemma band_limit (h : 0 < N) {C : ℂ} (hc : Limit C) (b d : ℤ) :
    Tendsto (fun k : ℕ => H (u N (-(2*k)+b)) - H (u N (2*k+d))) atTop (𝓝 C) := by
  have s : 0 < Real.sqrt N := by positivity
  have grow : Tendsto (fun k : ℕ => (N:ℝ) * k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have left : Tendsto (fun k : ℕ => -u N (2*k+d)) atTop atTop := by
    refine ((tendsto_atTop_add_const_left _ (-l + N*d/2) grow).atTop_div_const s).congr ?_
    intro k
    unfold u
    push_cast
    ring
  have right : Tendsto (fun k : ℕ => u N (-(2*k)+b)) atTop atTop := by
    refine ((tendsto_atTop_add_const_left _ (l - N*b/2) grow).atTop_div_const s).congr ?_
    intro k
    unfold u
    push_cast
    ring
  have both := left.prodMk right
  rw [prod_atTop_atTop_eq] at both
  unfold Limit at hc
  refine (hc.comp both).congr ?_
  intro k
  simp only [Function.comp_apply, neg_neg, split]

lemma relation (h : 0 < N) {C : ℂ} (hc : Limit C) :
    G N = (Real.sqrt N : ℂ) * (1 + Complex.I ^ (-(N:ℤ))) * C := by
  have grow : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro k; simp; omega) tendsto_id
  have e := (at_zero h).comp grow
  have a := band_limit h hc (-2) 0
  have b := band_limit h hc (-1) (-1)
  have r := (a.add (b.const_mul (Complex.I ^ (-(N:ℤ))))).const_mul (Real.sqrt N : ℂ)
  rw [show (Real.sqrt N : ℂ) * (1 + Complex.I ^ (-(N:ℤ))) * C =
    (Real.sqrt N : ℂ) * (C + Complex.I ^ (-(N:ℤ))*C) by ring]
  apply tendsto_nhds_unique e
  refine r.congr ?_
  intro k
  simpa only [Function.comp_apply,sub_eq_add_neg,add_zero] using (bands h k).symm

lemma value {C : ℂ} (hc : Limit C) : C = (1+Complex.I)/2 := by
  have e := relation (N := 1) one_pos hc
  have ei : (Complex.I : ℂ)⁻¹ = -Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg,Complex.I_mul_I,neg_neg]
  simp only [G,Finset.sum_range_one,chirp,Nat.cast_zero,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_div,Complex.exp_zero,Nat.cast_one,Real.sqrt_one,Complex.ofReal_one,
    zpow_neg,zpow_one,ei,one_mul] at e
  have zz := Complex.I_sq
  linear_combination -(1 + Complex.I)/2 * e + C/2 * zz

lemma finish (existsC : ∃ C, Limit C) :
    Limit ((1+Complex.I)/2) ∧
    ∀ N : ℕ, 0 < N → (∑ j ∈ range N, Complex.exp (2 * π * Complex.I * (j:ℂ)^2 / N)) =
      (Real.sqrt N : ℂ) * (1+Complex.I) * (1 + Complex.I ^ (-(N:ℤ))) / 2 := by
  obtain ⟨C,hc⟩ := existsC
  rw [value hc] at hc
  refine ⟨hc,fun N h => ?_⟩
  have e := relation h hc
  simp only [Complex.ofReal_natCast,G,chirp,w] at e
  apply e.trans
  ring

theorem certificate :
    Tendsto (fun p : ℝ × ℝ => ∫ x in -p.1..p.2,
      Complex.exp (2 * π * Complex.I * (x:ℂ)^2)) atTop (𝓝 ((1+Complex.I)/2)) ∧
    ∀ N : ℕ, 0 < N → (∑ j ∈ range N, Complex.exp (2 * π * Complex.I * (j:ℂ)^2 / N)) =
      (Real.sqrt N : ℂ) * (1+Complex.I) * (1 + Complex.I ^ (-(N:ℤ))) / 2 :=
  finish Fresnel.converges

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Gauss
