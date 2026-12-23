import Mathlib
import Arche.Lessons.LimitTheorems.PoissonCoupling

open Real Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.PoissonGenerating
open Arche.Lessons.LimitTheorems.PoissonCoupling

def mass (ps : List ℝ) (k : ℕ) := B ps (fun j => if j = k then 1 else 0)

lemma unit (ps : List ℝ) (hp : ∀ p ∈ ps, p ∈ Set.Icc (0:ℝ) 1) : Test (mass ps) := by
  intro k
  unfold mass
  suffices ∀ f, Test f → B ps f ∈ Set.Icc (0:ℝ) 1 from
    this _ (by intro j; by_cases h : j = k <;> simp [h])
  induction ps with
  | nil => exact fun f h => h 0
  | cons p ps ih =>
    obtain ⟨hl,hu⟩ := hp p (by simp)
    specialize ih (fun r h => hp r (by simp [h]))
    intro f h
    obtain ⟨l,u⟩ := ih f h
    obtain ⟨l',u'⟩ := ih (fun j => f (1+j)) (fun j => h _)
    rw [B]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hu) l) (mul_nonneg hl l'),
      by nlinarith [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hu)]⟩

lemma product (ps : List ℝ) (z : ℝ) :
    HasSum (fun k => mass ps k * z^k) (ps.map (fun p => 1+p*(z-1))).prod := by
  induction ps with
  | nil =>
    convert (hasSum_ite_eq (0:ℕ) (1:ℝ)) using 1
    · funext k
      by_cases h : k = 0 <;> simp [mass,B,h,eq_comm]
    · simp
  | cons p ps ih =>
    have shift : HasSum (fun k => B ps (fun j => if 1+j = k then 1 else 0) * z^k)
        (z * (ps.map (fun p => 1+p*(z-1))).prod) := by
      rw [← hasSum_nat_add_iff' 1]
      have zero (l : List ℝ) : B l (fun _ => 0) = 0 := by
        induction l <;> simp_all only [B, mul_zero, add_zero]
      simp only [Finset.sum_range_one, Nat.add_eq_zero_iff, one_ne_zero, false_and,
        ite_false, zero, zero_mul, sub_zero]
      convert ih.mul_left z using 1
      funext k
      simp only [Nat.add_comm 1, Nat.add_right_cancel_iff, pow_succ, mass]
      ring
    convert (ih.mul_left (1-p)).add (shift.mul_left p) using 1
    · funext k
      simp only [mass,B]
      ring
    · simp only [List.map_cons,List.prod_cons]
      ring

lemma logErr {x : ℝ} (h : |x| ≤ 1/2) : |log (1+x)-x| ≤ x^2 := by
  have hc := Complex.norm_log_one_add_sub_self_le
    (z := x) (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith)
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log
    (by linarith [(abs_le.mp h).1] : 0 ≤ 1+x), ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at hc
  apply hc.trans
  rw [← div_eq_mul_inv, div_le_iff₀ (by norm_num : (0:ℝ)<2),
    div_le_iff₀ (by linarith : 0 < 1-|x|)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]

lemma approx (ps : List ℝ) (hp : ∀ p ∈ ps, p ∈ Set.Icc (0:ℝ) 1)
    (hm : peak ps ≤ 1/2) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    0 < (ps.map (fun p => 1+p*(z-1))).prod ∧
    |log (ps.map (fun p => 1+p*(z-1))).prod - ps.sum*(z-1)| ≤
      (ps.map (fun p => p^2)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [peak, max_le_iff] at hm
    obtain ⟨hl,hu⟩ := ih (fun r h => hp r (by simp [h])) hm.2
    have hb := (hp p (by simp)).1
    have hx : |p*(z-1)| ≤ p := by
      rw [abs_mul, abs_of_nonneg hb]
      exact mul_le_of_le_one_right hb (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hpos : 0 < 1+p*(z-1) := by linarith [(abs_le.mp hx).1,hm.1]
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨mul_pos hpos hl, ?_⟩
    rw [log_mul hpos.ne' hl.ne', add_mul, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ((logErr (hx.trans hm.1)).trans
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)) hu)


def G (c : ℕ → ℝ) (z : ℝ) := ∑' k, c k * z^k

lemma dom {c : ℕ → ℝ} (hc : Test c) {z r : ℝ} (hz : 0 ≤ z) (hr : z ≤ r) (k : ℕ) :
    ‖c k * z^k‖ ≤ r^k := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hc k).1,
    abs_of_nonneg (pow_nonneg hz _)]
  exact (mul_le_of_le_one_left (pow_nonneg hz _) (hc k).2).trans (pow_le_pow_left₀ hz hr k)

lemma atZero {c : ℕ → ℝ} (hc : Test c) : Tendsto (G c) (𝓝[>] 0) (𝓝 (c 0)) := by
  have he : G c 0 = c 0 := by
    unfold G
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  rw [← he]
  exact tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (fun k => (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.pow k)))) (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with z hz hr
        exact dom hc (le_of_lt hz) (le_of_lt hr))

lemma splitG {c : ℕ → ℝ} (hc : Test c) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    G c z = c 0 + G (fun k => c (k+1)) z * z := by
  have hs := Summable.of_norm_bounded
    (summable_geometric_of_lt_one hz.1.le hz.2) (dom hc hz.1.le le_rfl)
  unfold G
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_zero, mul_one, ← tsum_mul_right]
  simp only [pow_succ, mul_assoc]

lemma unique {c d : ℕ → ℝ} (hc : Test c) (hd : Test d)
    (he : ∀ z ∈ Set.Ioo (0:ℝ) 1, G c z = G d z) (k : ℕ) : c k = d k := by
  have hz : c 0 = d 0 := tendsto_nhds_unique_of_eventuallyEq (atZero hc) (atZero hd)
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z h using he z h)
  induction k generalizing c d with
  | zero => exact hz
  | succ k ih =>
    apply ih (c := fun i => c (i+1)) (d := fun i => d (i+1)) (fun _ => hc _) (fun _ => hd _)
    · intro z h
      specialize he z h
      rw [splitG hc h, splitG hd h, hz] at he
      exact mul_right_cancel₀ h.1.ne' (add_left_cancel he)
    · exact tendsto_nhds_unique_of_eventuallyEq
        (atZero (c := fun i => c (i+1)) (fun _ => hc _))
        (atZero (c := fun i => d (i+1)) (fun _ => hd _)) (by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z h
          specialize he z h
          rw [splitG hc h, splitG hd h, hz] at he
          exact mul_right_cancel₀ h.1.ne' (add_left_cancel he))

variable (rows : ℕ → List ℝ) (hp : ∀ n, ∀ p ∈ rows n, p ∈ Set.Icc (0:ℝ) 1)
    (hm : Tendsto (fun n => peak (rows n)) atTop (𝓝 0)) {r : ℝ}
    (hs : Tendsto (fun n => (rows n).sum) atTop (𝓝 r))

include hp hm hs in
lemma pgf {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => G (mass (rows n)) z) atTop (𝓝 (exp (r*(z-1)))) := by
  let P := fun n => ((rows n).map (fun p => 1+p*(z-1))).prod
  have ev : ∀ᶠ n in atTop, 0 < P n ∧ |log (P n) - (rows n).sum*(z-1)| ≤
      peak (rows n)*(rows n).sum := by
    filter_upwards [hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
    obtain ⟨hl,hu⟩ := approx _ (hp n) hn.le (z := z) ⟨hz.1.le,hz.2⟩
    exact ⟨hl,hu.trans (small _ (hp n))⟩
  have h0 : Tendsto (fun n => log (P n) - (rows n).sum*(z-1)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => peak (rows n)*(rows n).sum)
      atTop (𝓝 0) by simpa using hm.mul hs)
    simpa only [Real.norm_eq_abs] using ev.mono (fun _ h => h.2)
  have hl : Tendsto (fun n => log (P n)) atTop (𝓝 (r*(z-1))) := by
    simpa using h0.add (hs.mul_const (z-1))
  apply ((Real.continuous_exp.tendsto _).comp hl).congr'
  filter_upwards [ev] with n hn
  change exp (log (P n)) = _
  rw [exp_log hn.1]
  exact (product (rows n) z).tsum_eq.symm

include hp hm hs in
/-- prob.limits.poisson.proof-by-generating-functions. Identify every subsequential limit. -/
theorem poisson (k : ℕ) : Tendsto (fun n => mass (rows n) k) atTop (𝓝 (q r k)) := by
  have hr : 0 ≤ r := ge_of_tendsto hs (Eventually.of_forall fun n =>
    List.sum_nonneg fun p h => (hp n p h).1)
  have ht : Test (q r) := fun j => ⟨nn hr j,
    ((normQ r).summable.le_tsum j (fun i _ => nn hr i)).trans_eq (normQ r).tsum_eq⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hn
  let X := fun n (j : ℕ) => (⟨mass (rows (ns n)) j, unit _ (hp _) j⟩ : Set.Icc (0:ℝ) 1)
  obtain ⟨c,_,φ,hφ,hc⟩ := isCompact_univ.tendsto_subseq (x := X) (fun _ => Set.mem_univ _)
  let d := fun j => (c j : ℝ)
  have hd : Test d := fun j => (c j).property
  have lim (j : ℕ) : Tendsto (fun n => mass (rows (ns (φ n))) j) atTop (𝓝 (d j)) :=
    (continuous_subtypeVal.tendsto _).comp (tendsto_pi_nhds.mp hc j)
  refine ⟨φ, ?_⟩
  suffices d k = q r k by rw [← this]; exact lim k
  apply unique hd ht
  intro z hz
  have hg : Tendsto (fun n => G (mass (rows (ns (φ n)))) z) atTop (𝓝 (G d z)) :=
    tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hz.1.le hz.2)
      (fun j => (lim j).mul_const (z^j)) (Eventually.of_forall fun n =>
        dom (unit _ (hp _)) hz.1.le le_rfl)
  rw [tendsto_nhds_unique hg ((pgf rows hp hm hs hz).comp (hn.comp hφ.tendsto_atTop))]
  have he := (NormedSpace.expSeries_div_hasSum_exp (r*z)).mul_left (exp (-r))
  unfold G
  convert he.tsum_eq.symm using 1
  · rw [← exp_eq_exp_ℝ, ← exp_add]; congr 1; ring
  · congr 1
    funext i
    unfold q
    rw [mul_pow]
    ring

open MeasureTheory ProbabilityTheory
variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- prob.limits.poisson.proof-by-generating-functions. Independent trials represented by their success events. -/
theorem trials (sizes : ℕ → ℕ) (E : (n : ℕ) → Fin (sizes n) → Set Ω)
    (hm : ∀ n i, MeasurableSet (E n i)) (hi : ∀ n, iIndepSet (E n) μ)
    (hmx : Tendsto (fun n => peak ((List.finRange (sizes n)).map
      (fun i => μ.real (E n i)))) atTop (𝓝 0)) {r : ℝ}
    (hs : Tendsto (fun n => ∑ i, μ.real (E n i)) atTop (𝓝 r)) (k : ℕ) :
    Tendsto (fun n => μ.real {ω | countOn (E n) (List.finRange (sizes n)) ω = k})
      atTop (𝓝 (q r k)) := by
  let rows := fun n => (List.finRange (sizes n)).map (fun i => μ.real (E n i))
  have hp (n) : ∀ p ∈ rows n, p ∈ Set.Icc (0:ℝ) 1 := by
    intro p h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have ht : Tendsto (fun n => (rows n).sum) atTop (𝓝 r) := by
    simpa only [rows,← List.ofFn_eq_map,List.sum_ofFn] using hs
  apply (poisson rows hp hmx ht k).congr
  intro n
  have e := countLaw (hm n) (hi n) _ (List.nodup_finRange (sizes n)) {k}
  have he : ({k} : Set ℕ).indicator (fun _ => (1:ℝ)) = fun j => if j = k then 1 else 0 := by
    funext j
    by_cases h : j = k <;> simp [h]
  rw [he] at e
  exact e.symm



end Arche.Lessons.LimitTheorems.PoissonGenerating
