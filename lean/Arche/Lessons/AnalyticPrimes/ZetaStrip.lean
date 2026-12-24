import Mathlib

namespace Arche.Lessons.AnalyticPrimes.ZetaStrip
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section

def K (s : ℂ) (x : ℝ) := ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
def J (s : ℂ) := ∫ x in Ioi (1 : ℝ), K s x

private lemma bound {s : ℂ} {a x : ℝ} (ha : a ≤ s.re) (hx : 1 ≤ x) :
    ‖K s x‖ ≤ x ^ (-a - 1) := by
  rw [K, norm_mul, Complex.norm_of_nonneg (Int.fract_nonneg _),
    norm_cpow_eq_rpow_re_of_pos (by linarith), sub_re, neg_re, one_re]
  exact (mul_le_of_le_one_left (by positivity) (Int.fract_lt_one _).le).trans
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith))

/-- nt.analytic.zeta-strip.proof. Absolute convergence of the fractional-part integral. -/
theorem converges {s : ℂ} (hs : 0 < s.re) : IntegrableOn (K s) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (show -s.re - 1 < -1 by linarith)
    zero_lt_one).mono' (by unfold K; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using bound le_rfl (le_of_lt hx)

private def F (s : ℂ) (n : ℕ) :=
  (Ici ((n : ℝ) + 1)).indicator (fun x => (x : ℂ) ^ (-s - 1))

private lemma count (s : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ∑' n, F s n x = (x : ℂ) ^ (-s) - K s x := by
  have E (n : ℕ) : x ∈ Ici ((n : ℝ) + 1) ↔ n < ⌊x⌋₊ := by
    rw [mem_Ici, ← Nat.cast_succ, ← Nat.le_floor_iff (by linarith), Nat.succ_le_iff]
  rw [tsum_eq_sum (f := fun n => F s n x) (s := Finset.range ⌊x⌋₊) (fun n hn =>
    indicator_of_notMem (mt (E n).mp (mt Finset.mem_range.mpr hn)) _)]
  rw [Finset.sum_congr (f := fun n => F s n x) rfl (g := fun _ => (x : ℂ) ^ (-s - 1))
    (fun n hn => indicator_of_mem ((E n).mpr (Finset.mem_range.mp hn)) _),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e : ((Int.fract x : ℝ) : ℂ) = x - (⌊x⌋₊ : ℂ) := by
    unfold Int.fract
    rw [← Int.natCast_floor_eq_floor (by linarith)]
    push_cast
    rfl
  have h : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  rw [K, e, cpow_sub _ _ h, cpow_one]
  field_simp
  ring

private lemma cut {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) (n : ℕ) :
    (∫ x in Ici (1 : ℝ), (Ici ((n : ℝ)+1)).indicator f x) =
    ∫ x in Ioi ((n : ℝ)+1), f x := by
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ici.mpr
    (by simp)), integral_Ici_eq_integral_Ioi]

private lemma exchange {s : ℂ} (hs : 1 < s.re) :
    ∑' n, (∫ x in Ici (1 : ℝ), F s n x) = ∫ x in Ici (1 : ℝ), ∑' n, F s n x := by
  have ha : (-s - 1).re < -1 := by simp; linarith
  apply integral_tsum_of_summable_integral_norm
  · intro n
    exact ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_Ioi_cpow_of_lt ha zero_lt_one)).indicator measurableSet_Ici
  have H := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith))
  refine (H.div_const s.re).congr fun n => ?_
  simp only [F, norm_indicator_eq_indicator_norm]
  rw [cut]
  have pos : 0 < (n : ℝ) + 1 := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ => x ^ (-s.re - 1))
    (fun x hx => by
      rw [norm_cpow_eq_rpow_re_of_pos (pos.trans hx), sub_re, neg_re, one_re]),
    integral_Ioi_rpow_of_lt (by linarith) pos, sub_add_cancel, neg_div_neg_eq]
  simp

/-- nt.analytic.zeta-strip.proof. Sum the integrals starting at each positive integer. -/
theorem formula {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * J s := by
  have nz := ne_zero_of_one_lt_re hs
  have E (n : ℕ) : 1 / ((n : ℂ) + 1) ^ s = s * ∫ x in Ici (1 : ℝ), F s n x := by
    unfold F
    rw [cut, integral_Ioi_cpow_of_lt (by simp; linarith) (by positivity),
      sub_add_cancel, cpow_neg, ofReal_add, ofReal_natCast, ofReal_one]
    field_simp
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  simp_rw [E]
  rw [tsum_mul_left, exchange hs, setIntegral_congr_fun measurableSet_Ici
    (g := fun x : ℝ => (x : ℂ) ^ (-s) - K s x) (fun _ hx => count s hx),
    integral_Ici_eq_integral_Ioi, integral_sub
      (integrableOn_Ioi_cpow_of_lt (by rw [neg_re]; linarith) zero_lt_one)
      (converges (by linarith : 0 < s.re)),
    integral_Ioi_cpow_of_lt (by rw [neg_re]; linarith) zero_lt_one,
    ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, mul_sub, mul_one_div]
  rfl

private def truncJ (N : ℝ) (s : ℂ) := ∫ x in Ioc 1 N, K s x

-- On one unit interval the fractional part is linear, including the left endpoint.
private lemma piece (n : ℕ) (hn : 1 ≤ (n : ℝ)) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w => ∫ x in Ioc (n : ℝ) (n+1), K w x) s := by
  let L := fun (w : ℂ) (x : ℝ) => ((x : ℂ) - n) * (x : ℂ)^(-w - 1)
  have e (w : ℂ) (x : ℝ) (hx : x ∈ Ico (n : ℝ) (n+1)) : K w x = L w x := by
    have H : ⌊x⌋ = (n : ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact hx)
    simp [K, Int.fract, H, L]
  have E (w : ℂ) : (∫ x in Ioc (n : ℝ) (n+1), K w x) =
      ∫ x in Ico (n : ℝ) (n+1), L w x := by
    rw [← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico (e w)
  simp_rw [E]
  let D := fun (w : ℂ) (x : ℝ) => L w x * log (x : ℂ) * (-1)
  have U : {w : ℂ | 0 < w.re} ∈ 𝓝 s := (isOpen_lt continuous_const continuous_re).mem_nhds hs
  have b (w : ℂ) (hw : 0 < w.re) (x : ℝ) (hx : x ∈ Ico (n : ℝ) (n+1)) : ‖L w x‖ ≤ 1 := by
    rw [← e w x hx]
    exact (bound hw.le (hn.trans hx.1)).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (hn.trans hx.1) (by linarith))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ico (n : ℝ) (n+1))) (F := L) (F' := D)
    (bound := fun _ => Real.log (n+1))
    U (Eventually.of_forall fun w => by unfold L; fun_prop)
    ?_ (by unfold D L; fun_prop) ?_
    (integrableOn_const (by simp)) ?_).2.differentiableAt
  · refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' (by unfold L; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx using b s hs x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    intro w hw
    have xp := zero_lt_one.trans_le (hn.trans hx.1)
    unfold D
    rw [norm_mul, norm_neg, norm_one, mul_one, norm_mul,
      ← ofReal_log xp.le, Complex.norm_of_nonneg (Real.log_nonneg (hn.trans hx.1))]
    exact (mul_le_of_le_one_left (Real.log_nonneg (hn.trans hx.1)) (b w hw x hx)).trans
      (Real.log_le_log xp hx.2.le)
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    intro w _
    have xp := zero_lt_one.trans_le (hn.trans hx.1)
    have d := ((((hasDerivAt_id' w).neg.sub_const 1).const_cpow
      (c := (x : ℂ)) (.inl (ofReal_ne_zero.mpr xp.ne'))).const_mul ((x : ℂ) - n))
    simpa only [D, L, Pi.neg_apply, mul_assoc] using d

private lemma finitePieces (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (truncJ n) s := by
  induction n with
  | zero => unfold truncJ; simp [differentiableAt_const]
  | succ n ih =>
    by_cases h : n = 0
    · unfold truncJ; simp [h, differentiableAt_const]
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    apply (ih.add (piece n hn hs)).congr_of_eventuallyEq
    have U : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [U.mem_nhds hs] with w hw
    have H := converges (show 0 < w.re from hw)
    simp only [truncJ, Nat.cast_succ, Pi.add_apply]
    rw [← Ioc_union_Ioc_eq_Ioc hn (by linarith : (n : ℝ) ≤ n+1),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (H.mono_set Ioc_subset_Ioi_self) (H.mono_set fun _ hx => hn.trans_lt hx.1)]

private lemma uniform {a : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn truncJ J atTop {s | a < s.re} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have t := (tendsto_rpow_neg_atTop ha).div_const a
  rw [zero_div] at t
  filter_upwards [eventually_ge_atTop (1 : ℝ), t.eventually (gt_mem_nhds he)] with N hN hε
  intro s hs
  have H := converges (ha.trans hs)
  have e := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (H.mono_set (show Ioc 1 N ⊆ Ioi 1 from Ioc_subset_Ioi_self)) (H.mono_set (Ioi_subset_Ioi hN))
  rw [Ioc_union_Ioi_eq_Ioi hN] at e
  rw [dist_eq, J, truncJ, e, add_sub_cancel_left]
  have hN' := zero_lt_one.trans_le hN
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    (integrableOn_Ioi_rpow_of_lt (show -a - 1 < -1 by linarith) hN') ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact bound (le_of_lt hs) (hN.trans (le_of_lt hx))
  · rw [integral_Ioi_rpow_of_lt (by linarith) hN', sub_add_cancel, neg_div_neg_eq]
    exact hε

/-- nt.analytic.zeta-strip.proof. Uniform truncation gives holomorphy on the strip. -/
theorem holo {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ J s := by
  obtain ⟨a, ha, h⟩ := exists_between hs
  have U : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const continuous_re
  have t : TendstoUniformlyOn (fun n : ℕ => truncJ n) J atTop {w | a < w.re} :=
    fun u hu => tendsto_natCast_atTop_atTop.eventually (uniform ha u hu)
  exact (t.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun N w hw => (finitePieces N (ha.trans hw)).differentiableWithinAt)
    U).differentiableAt (U.mem_nhds h)

def continuation (s : ℂ) := s / (s - 1) - s * J s

/-- nt.analytic.zeta-strip.proof. The regular part extends across one. -/
theorem extension :
    DifferentiableOn ℂ continuation {s | 0 < s.re ∧ s ≠ 1} ∧
    ∃ r : ℂ → ℂ, DifferentiableAt ℂ r 1 ∧
      ∀ s ≠ 1, continuation s - 1 / (s - 1) = r s := by
  constructor
  · intro s hs
    have d : DifferentiableAt ℂ (fun w : ℂ => w) s := differentiableAt_id
    have q : DifferentiableAt ℂ (fun w : ℂ => w / (w-1)) s :=
      d.div (d.sub_const 1) (show s - 1 ≠ 0 from sub_ne_zero.mpr hs.2)
    exact (q.sub (d.mul (holo hs.1))).differentiableWithinAt
  refine ⟨fun s => 1 - s * J s, ?_, fun s hs => ?_⟩
  · have d : DifferentiableAt ℂ (fun w : ℂ => w) 1 := differentiableAt_id
    exact (differentiableAt_const _).sub (d.mul (holo (by simp)))
  unfold continuation
  have := sub_ne_zero.mpr hs
  field_simp
  ring

/-- nt.analytic.zeta-strip.proof. Continuation by the fractional-part integral. -/
theorem certificate :
    (∀ s : ℂ, 1 < s.re → riemannZeta s = continuation s) ∧
    (∀ s : ℂ, 0 < s.re → IntegrableOn (K s) (Ioi 1) ∧ DifferentiableAt ℂ J s) ∧
    DifferentiableOn ℂ continuation {s | 0 < s.re ∧ s ≠ 1} ∧
    ∃ r : ℂ → ℂ, DifferentiableAt ℂ r 1 ∧
      ∀ s ≠ 1, continuation s - 1 / (s - 1) = r s :=
  ⟨fun _ h => formula h, fun _ h => ⟨converges h, holo h⟩, extension⟩

end
end Arche.Lessons.AnalyticPrimes.ZetaStrip
