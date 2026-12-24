import Mathlib
import Arche.Lessons.Packing.Density

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Arche.Lessons.Packing.Blichfeldt
open Density
variable {n : ℕ}

def cloud (r : ℝ) := max 0 (1-r^2/2)

lemma squares (s : Finset (Space n)) (hs : Packing (s : Set (Space n))) (x : Space n) :
    2*((s.card : ℝ)-1) ≤ ∑ p ∈ s, ‖x-p‖^2 := by
  classical
  let y := fun p => x-p
  have identity :
      ∑ p ∈ s, ∑ q ∈ s, ‖y p-y q‖^2 =
        2*s.card*(∑ p ∈ s, ‖y p‖^2) - 2*‖∑ p ∈ s, y p‖^2 := by
    simp only [norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← inner_sum, ← sum_inner,
      real_inner_self_eq_norm_sq]
    ring
  have lower : (∑ _p ∈ s, ((∑ _q ∈ s, (4:ℝ)) - 4)) ≤
      ∑ p ∈ s, ∑ q ∈ s, ‖y p-y q‖^2 := by
    apply Finset.sum_le_sum
    intro p hp
    rw [← Finset.add_sum_erase _ _ hp, add_sub_cancel_left,
      ← Finset.add_sum_erase _ (fun q => ‖y p-y q‖^2) hp]
    simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
    rw [show y p-y q = q-p by unfold y; abel, ← dist_eq_norm]
    nlinarith [hs hq hp hne]
  rw [identity] at lower
  simp only [Finset.sum_const,nsmul_eq_mul] at lower
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  have pos : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr h
  change _ ≤ ∑ p ∈ s, ‖y p‖^2
  apply le_of_mul_le_mul_left _ pos
  nlinarith [sq_nonneg ‖∑ p ∈ s, y p‖]

lemma pointwise (s : Finset (Space n)) (hs : Packing (s : Set (Space n))) (x : Space n) :
    ∑ p ∈ s, cloud ‖x-p‖ ≤ 1 := by
  classical
  let t := s.filter (fun p => ‖x-p‖ < Real.sqrt 2)
  have ht : t ⊆ s := Finset.filter_subset _ _
  have bound := squares t (fun _ hp _ hq => hs (ht hp) (ht hq)) x
  rw [← Finset.sum_subset (f := fun p => cloud ‖x-p‖) ht (by
    intro p hp hn
    have h : Real.sqrt 2 ≤ ‖x-p‖ := le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    exact max_eq_left (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]))]
  have eq : ∑ p ∈ t, cloud ‖x-p‖ = ∑ p ∈ t, (1-‖x-p‖^2/2) := by
    apply Finset.sum_congr rfl
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact max_eq_right (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), norm_nonneg (x-p)])
  rw [eq, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

lemma radial (k : ℕ) :
    (∫ r in Ioi (0:ℝ), r^k * cloud r) =
      (Real.sqrt 2)^(k+1) * 2 / (((k:ℝ)+1)*(k+3)) := by
  let a := Real.sqrt 2
  have ha : a^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ a := Real.sqrt_nonneg _
  have eq : EqOn (fun r : ℝ => r^k * cloud r)
      ((Iic a).indicator (fun r => r^k - r^(k+2)/2)) (Ioi 0) := by
    intro r hr
    change 0 < r at hr
    dsimp only
    by_cases h : r ≤ a
    · rw [indicator_of_mem (mem_Iic.mpr h)]
      unfold cloud
      rw [max_eq_right (by nlinarith), pow_add]; ring
    · rw [indicator_of_notMem (mt mem_Iic.mp h), cloud, max_eq_left (by nlinarith), mul_zero]

  rw [setIntegral_congr_fun measurableSet_Ioi eq, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_div, integral_pow, integral_pow]
  rw [show k+2+1 = k+1+2 by omega, pow_add a (k+1), ha]
  simp only [Nat.cast_add,Nat.cast_ofNat,zero_pow (Nat.succ_ne_zero _),sub_zero]
  change _ = a^(k+1) * 2 / _
  field_simp
  ring

def mass (n : ℕ) := (Real.sqrt 2)^n * 2 / ((n:ℝ)+2)

lemma total [NeZero n] (p : Space n) :
    (∫ x, cloud ‖x-p‖) = V n * mass n := by
  rw [integral_sub_right_eq_self (fun x : Space n => cloud ‖x‖),
    integral_fun_norm_addHaar volume cloud]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    rw [Nat.succ_sub_one, radial]
    unfold mass V
    push_cast
    field_simp
    ring

set_option maxHeartbeats 800000 in
lemma count [NeZero n] {P : Set (Space n)} (h : Packing P) {R : ℝ} (hr : 0 < R) :
    ((cut P R).ncard : ℝ) * mass n ≤ (R+2)^n := by
  let s := (finite_cut h R).toFinset
  let B := closedBall (0 : Space n) (R+2)
  have hc := isCompact_closedBall (0 : Space n) (R+2)
  have mem (p) : p ∈ s ↔ p ∈ cut P R := Finite.mem_toFinset _
  have hp : Packing (s : Set (Space n)) :=
    fun p h₁ q h₂ => h ((mem p).mp h₁).1 ((mem q).mp h₂).1
  have cont (p : Space n) : Continuous (fun x => cloud ‖x-p‖) :=
    continuous_const.max (continuous_const.sub
      ((((continuous_id'.sub continuous_const).norm).pow 2).div_const 2))
  have int (p : Space n) : IntegrableOn (fun x => cloud ‖x-p‖) B volume :=
    (cont p).continuousOn.integrableOn_compact hc

  have one (p) (hp : p ∈ s) : (∫ x in B, cloud ‖x-p‖) = V n * mass n := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, total]
    intro x hx
    have hh : R+2 < dist x 0 := lt_of_not_ge (fun hh => hx (mem_closedBall.mpr hh))
    have hd : 2 < ‖x-p‖ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle x p 0, mem_closedBall.mp ((mem p).mp hp).2]
    exact max_eq_left (by nlinarith)
  have bound : (∫ x in B, ∑ p ∈ s, cloud ‖x-p‖) ≤ ∫ _x in B, (1:ℝ) := by
    apply setIntegral_mono_on _ _ hc.measurableSet (fun x _ => pointwise s hp x)
    · apply ContinuousOn.integrableOn_compact hc
      exact (continuous_finsetSum s (fun p _ => cont p)).continuousOn
    · exact continuousOn_const.integrableOn_compact hc
  rw [integral_finsetSum s (fun p _ => int p), Finset.sum_congr rfl one,
    Finset.sum_const, nsmul_eq_mul, setIntegral_const, smul_eq_mul, mul_one,
    vol _ (by positivity)] at bound
  rw [ncard_eq_toFinset_card _ (finite_cut h R)]
  apply le_of_mul_le_mul_right _ (V_pos (n := n))
  rw [mul_right_comm]
  simpa only [mul_assoc] using bound

/-- geo.packing.blichfeldt.proof. Integrate the clouds centred in each finite cut. -/
theorem blichfeldt {P : Set (Space n)} (h : Packing P) :
    upperDensity P ≤ ((n:ℝ)+2)/2 * (2:ℝ)^(-(n:ℝ)/2) := by
  have hc : IsCoboundedUnder (· ≤ ·) atTop (ratio P) :=
    isCoboundedUnder_le_of_eventually_le _ (x := 0) (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      unfold ratio
      positivity)
  by_cases hn : n = 0
  · subst n
    norm_num
    apply limsup_le_of_le hc
    filter_upwards with R
    simpa [ratio] using (show (((cut P R).ncard : ℝ)) ≤ 1 by
      exact_mod_cast (Set.ncard_le_one_iff_subsingleton.mpr
        (fun _ _ _ _ => Subsingleton.elim _ _)))
  let : NeZero n := ⟨hn⟩
  have hm : 0 < mass n := by unfold mass; positivity
  have lim : Tendsto (fun R : ℝ => (1 + 2/R)^n / mass n) atTop (𝓝 (1/mass n)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_id)).pow n).div_const (mass n)
  have eq : ((n:ℝ)+2)/2 * (2:ℝ)^(-(n:ℝ)/2) = 1/mass n := by
    rw [neg_div, Real.rpow_neg (by norm_num), mass, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast (by norm_num), show 1/2*(n:ℝ) = n/2 by ring]
    field_simp
  rw [eq, ← lim.limsup_eq]
  refine limsup_le_limsup ?_ hc lim.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [ratio, show 1+2/R = (R+2)/R by field_simp, div_pow]
  have hi := count h hR
  field_simp
  exact hi

/-- geo.packing.blichfeldt.proof, step 2. At any point only finitely many clouds contribute. -/
theorem allClouds {P : Set (Space n)} (h : Packing P) (x : Space n) :
    (∑' p : Space n, P.indicator (fun y => cloud ‖x-y‖) p) ≤ 1 := by
  let s := (finite_cut h (dist x 0 + 2)).toFinset
  have mem (p) : p ∈ s ↔ p ∈ cut P (dist x 0 + 2) := Finite.mem_toFinset _
  have hs : Packing (s : Set (Space n)) :=
    fun p hp q hq => h ((mem p).mp hp).1 ((mem q).mp hq).1
  rw [tsum_eq_sum (s := s)]
  · convert pointwise s hs x using 1
    exact Finset.sum_congr rfl fun p hp => indicator_of_mem ((mem p).mp hp).1 _
  intro p hp
  by_cases hn : p ∈ P
  · rw [indicator_of_mem hn]
    have hd : 2 < dist x p := by
      by_contra! hle
      exact hp ((mem p).mpr ⟨hn,mem_closedBall.mpr (by
        linarith [dist_triangle p x 0,dist_comm p x])⟩)
    rw [dist_eq_norm] at hd
    exact max_eq_left (by nlinarith)
  · exact indicator_of_notMem hn _

end Arche.Lessons.Packing.Blichfeldt
