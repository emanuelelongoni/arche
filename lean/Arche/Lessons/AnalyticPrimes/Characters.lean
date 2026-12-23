import Mathlib

namespace Arche.Lessons.AnalyticPrimes.Characters
open Complex Filter EulerProduct MeasureTheory Set
open scoped Topology LSeries.notation
noncomputable section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
/-- nt.analytic.characters.proof (a). Apply the completely multiplicative product argument. -/
theorem product {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗χ s ∧
    HasProd (fun p : Nat.Primes => (1 - χ p * (p : ℂ)^(-s))⁻¹) (LSeries ↗χ s) ∧
    LSeries ↗χ s ≠ 0 := by
  let f := dirichletSummandHom χ (ne_zero_of_one_lt_re hs)
  have summ : Summable (fun n => ‖f n‖) := by
    refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n
    change ‖χ n * (n : ℂ)^(-s)‖ ≤ ‖(n : ℂ)^(-s)‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one n)
  have eq (n : ℕ) : LSeries.term ↗χ s n = f n := by
    rw [LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs), div_eq_mul_inv]
    simp [f, dirichletSummandHom, cpow_neg]
  rw [← tsum_dirichletSummand χ hs]
  refine ⟨?_, ?_, ?_⟩
  · change Summable (LSeries.term ↗χ s)
    exact summ.of_norm.congr fun n => (eq n).symm
  · convert! eulerProduct_completely_multiplicative_hasProd (f := f) summ
  · exact (exp_tsum_primes_log_eq_tsum (f := f) summ) ▸ exp_ne_zero _

def factors (q : ℕ) (s : ℂ) := ∏ p ∈ q.primeFactors, (1 - (p : ℂ)^(-s))

lemma smooth (q : ℕ) : Differentiable ℂ (factors q) := by
  intro s
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  fun_prop (disch := simp [hn])

/-- nt.analytic.characters.proof (c). Remove the bad factors and compute the residue. -/
theorem principal (q : ℕ) [NeZero q] :
    (∀ s : ℂ, 1 < s.re → LSeries ↗(1 : DirichletCharacter ℂ q) s =
      riemannZeta s * factors q s) ∧
    DifferentiableOn ℂ (fun s => riemannZeta s * factors q s) {s | 0 < s.re ∧ s ≠ 1} ∧
    Tendsto (fun s => (s-1) * (riemannZeta s * factors q s)) (𝓝[≠] 1) (𝓝 (factors q 1)) ∧
    factors q 1 ≠ 0 := by
  refine ⟨?_, fun s hs => ((differentiableAt_riemannZeta hs.2).mul
    (smooth q s)).differentiableWithinAt, ?_, ?_⟩
  · intro s hs
    let ψ : DirichletCharacter ℂ q := 1
    have H := (product ψ hs).2.1
    have Z := riemannZeta_eulerProduct_hasProd hs
    rw [← H.tprod_eq, ← Z.tprod_eq, factors, prod_eq_tprod_mulIndicator]
    change (∏' p : {p : ℕ | p.Prime}, (1 - ψ p.val * (p.val : ℂ)^(-s))⁻¹) =
      (∏' p : {p : ℕ | p.Prime}, (1 - (p.val : ℂ)^(-s))⁻¹) * _
    rw [tprod_subtype _ fun p : ℕ => (1 - ψ p * (p : ℂ)^(-s))⁻¹,
      tprod_subtype _ fun p : ℕ => (1 - (p : ℂ)^(-s))⁻¹, ← Multipliable.tprod_mul]
    · apply tprod_congr; intro p; simp only [Set.mulIndicator_apply, Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_primeFactors]
      by_cases hp : p.Prime
      · by_cases hd : p ∣ q
        · have u : ¬ IsUnit (p : ZMod q) := by rwa [ZMod.isUnit_prime_iff_not_dvd hp, not_not]
          simp [hp, hd, NeZero.ne q, MulChar.map_nonunit ψ u]
          symm
          apply inv_mul_cancel₀
          apply sub_ne_zero.mpr
          intro e
          have Hn := congrArg norm e
          rw [norm_one, norm_natCast_cpow_of_pos hp.pos, neg_re, Real.rpow_neg (by positivity)] at Hn
          exact (Real.one_lt_rpow (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt) (zero_lt_one.trans hs)).ne
            (by simpa using congrArg Inv.inv Hn)
        · have u := (ZMod.isUnit_prime_iff_not_dvd (n := q) hp).mpr hd
          simp [hp, hd, ψ, MulChar.one_apply u]
      · simp [hp]
    · exact multipliable_subtype_iff_mulIndicator.mp Z.multipliable
    · exact multipliable_subtype_iff_mulIndicator.mp Multipliable.of_finite
  · simpa only [mul_assoc, one_mul] using riemannZeta_residue_one.mul
      ((smooth q 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have h := (Nat.prime_of_mem_primeFactors hp).ne_one
    apply sub_ne_zero.mpr
    simp [cpow_neg, eq_comm, h]

def S (N : ℕ) := ∑ n ∈ Finset.range N, χ ((n : ZMod q) + 1)

lemma bounded (hχ : χ ≠ 1) (N : ℕ) : ‖S χ N‖ ≤ q := by
  have full : S χ q = 0 := by
    let e : Fin q ≃ ZMod q :=
      ⟨fun n => n.val, fun n => ⟨n.val, n.val_lt⟩,
        fun n => Fin.ext (ZMod.val_natCast_of_lt n.isLt), ZMod.natCast_zmod_val⟩
    rw [S, ← Fin.sum_univ_eq_sum_range, ← χ.sum_eq_zero_of_ne_one hχ]
    exact (e.trans (Equiv.addRight 1)).sum_comp χ
  have period : Function.Periodic (S χ) q := by
    intro n
    rw [add_comm, S, Finset.sum_range_add, ← S, full, zero_add]
    simp [S]
  rw [← period.map_mod_nat N]
  refine (norm_sum_le _ _).trans ?_
  have h := Nat.mod_lt N (NeZero.pos q)
  exact (Finset.sum_le_card_nsmul _ _ 1 (fun n _ => χ.norm_le_one _)).trans
    (by simpa using h.le)


def K (N : ℕ) (s : ℂ) (x : ℝ) :=
  S χ (min N ⌊x⌋₊) * (x : ℂ)^(-s-1)
def J (s : ℂ) (x : ℝ) := S χ ⌊x⌋₊ * (x : ℂ)^(-s-1)
def partialSums (N : ℕ) (s : ℂ) :=
  ∑ n ∈ Finset.range N, χ ((n : ZMod q)+1) * ((n : ℂ)+1)^(-s)

omit [NeZero q] in
private lemma cutoff (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∫ x in Ioi (1 : ℝ), K χ N s x) = partialSums χ N s / s := by
  let g := fun n : ℕ => fun x : ℝ => χ ((n : ZMod q)+1) * (x : ℂ)^(-s-1)
  let f := fun n : ℕ => (Ioi ((n : ℝ)+1)).indicator (g n)
  have he (n : ℕ) : IntegrableOn (f n) (Ioi 1) :=
    ((integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-s-1).re < -1)
      zero_lt_one).const_mul _).indicator measurableSet_Ioi
  have E (n : ℕ) : (∫ x in Ioi (1 : ℝ), f n x) =
      χ ((n : ZMod q)+1) * ((n : ℂ)+1)^(-s) / s := by
    unfold f g
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi
      (by simp)), integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith)
      (by positivity), sub_add_cancel, ofReal_add, ofReal_natCast, ofReal_one]
    ring
  have A : (∫ x in Ioi (1 : ℝ), K χ N s x) =
      ∫ x in Ioi (1 : ℝ), ∑ n ∈ Finset.range N, f n x := by
    apply setIntegral_congr_ae measurableSet_Ioi
    have H (n : ℕ) : ∀ᵐ x : ℝ ∂volume, x ≠ (n : ℝ)+1 :=
      by simp [ae_iff]
    filter_upwards [ae_all_iff.mpr H] with x hx hx'
    have M (n : ℕ) : x ∈ Ioi ((n : ℝ)+1) ↔ n < ⌊x⌋₊ := by
      rw [mem_Ioi, lt_iff_le_and_ne, and_iff_left (hx n).symm, ← Nat.cast_succ, ← Nat.le_floor_iff (by have : 1 < x := hx'; linarith), Nat.succ_le_iff]
    unfold K S
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl (g := fun n => f n x) ?_) (Finset.sum_subset (Finset.range_mono (min_le_left _ _)) ?_)
    · intro n hn
      exact (indicator_of_mem ((M n).mpr ((Finset.mem_range.mp hn).trans_le (min_le_right _ _))) (g n)).symm
    · intro n hn hnot
      exact indicator_of_notMem (fun h => hnot (Finset.mem_range.mpr (lt_min (Finset.mem_range.mp hn) ((M n).mp h)))) (g n)
  rw [A, integral_finsetSum _ (fun n _ => he n), partialSums, Finset.sum_div]
  exact Finset.sum_congr rfl fun n _ => E n

def I (s : ℂ) := ∫ x in Ioi (1 : ℝ), J χ s x

private lemma uniform (hχ : χ ≠ 1) {a : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun N s => partialSums χ N s / s) (I χ) atTop {s | a < s.re} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have t := (((tendsto_rpow_neg_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div_const a).const_mul (2 * (q : ℝ))
  rw [zero_div, mul_zero] at t
  filter_upwards [eventually_ge_atTop (1 : ℕ), t.eventually (gt_mem_nhds he)] with N hN hε
  intro s hs
  have H : a < s.re := hs
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have bound (u : ℝ → ℕ) (hu : Measurable u) :
      IntegrableOn (fun x : ℝ => S χ (u x) * (x : ℂ)^(-s-1)) (Ioi 1) := by
    have m : Measurable (S χ) := measurable_of_countable _
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -a-1 < -1)
      zero_lt_one).const_mul (q : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 1 < x := hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by linarith), sub_re, neg_re, one_re]
    exact mul_le_mul (bounded χ hχ _) (Real.rpow_le_rpow_of_exponent_le hx'.le
      (by linarith)) (by positivity) (by positivity)
  have hj : IntegrableOn (J χ s) (Ioi 1) := bound (fun x => ⌊x⌋₊) (by fun_prop)
  have hk : IntegrableOn (K χ N s) (Ioi 1) := bound (fun x => min N ⌊x⌋₊) (by fun_prop)
  have splitInt (f : ℝ → ℂ) (hf : IntegrableOn f (Ioi 1)) :=
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set (show Ioc 1 (N : ℝ) ⊆ Ioi 1 from Ioc_subset_Ioi_self))
      (hf.mono_set (Ioi_subset_Ioi hn))
  have e := setIntegral_congr_fun (μ := volume) (f := K χ N s) (g := J χ s)
    (measurableSet_Ioc (a := 1) (b := (N : ℝ))) (fun x hx => by
      have h : ⌊x⌋₊ ≤ N := by simpa using Nat.floor_mono hx.2
      simp [K, J, min_eq_right h])
  have ej := splitInt _ hj
  have ek := splitInt _ hk
  rw [Ioc_union_Ioi_eq_Ioi hn] at ej ek
  rw [dist_eq, I, ← cutoff χ N (ha.trans H), ej, ek, e, add_sub_add_left_eq_sub,
    ← integral_sub (hj.mono_set (Ioi_subset_Ioi hn)) (hk.mono_set (Ioi_subset_Ioi hn))]
  have pos := zero_lt_one.trans_le hn
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -a-1 < -1) pos).const_mul
      (2 * (q : ℝ))) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have X := hn.trans (le_of_lt hx)
    simp only [J, K, ← sub_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le X),
      sub_re, neg_re, one_re]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le X (by linarith))
      (Real.rpow_nonneg (by linarith) _) (by positivity)
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bounded χ hχ _) (bounded χ hχ _))
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) pos,
      sub_add_cancel, neg_div_neg_eq]
    exact hε

/-- nt.analytic.characters.proof (b). Ordered sums converge to the holomorphic Abel integral. -/
theorem nonprincipal (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N => partialSums χ N s) atTop (𝓝 (s * I χ s)) ∧
    DifferentiableAt ℂ (fun z => z * I χ z) s := by
  obtain ⟨a, ha, h⟩ := exists_between hs
  have U : IsOpen {w : ℂ | a < w.re} := isOpen_lt continuous_const continuous_re
  have t := uniform χ hχ ha
  have nz (w : ℂ) (hw : a < w.re) : w ≠ 0 := by
    rintro rfl
    simp at hw
    linarith
  constructor
  · simpa only [mul_div_cancel₀ _ (nz s h)] using (t.tendsto_at h).const_mul s
  have d (N : ℕ) : DifferentiableOn ℂ (fun w => partialSums χ N w / w) {w | a < w.re} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    refine DifferentiableAt.div ?_ differentiableAt_id (nz w hw)
    unfold partialSums
    apply DifferentiableAt.fun_sum
    intro n _
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    fun_prop (disch := simp [hn])
  exact differentiableAt_id.mul ((t.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall d) U).differentiableAt (U.mem_nhds h))


/-- nt.analytic.characters.proof. The Euler product, principal continuation and
ordered convergence of every nonprincipal series. -/
theorem characters :
    (∀ s : ℂ, 1 < s.re → LSeriesSummable ↗χ s ∧
      HasProd (fun p : Nat.Primes => (1 - χ p * (p : ℂ)^(-s))⁻¹) (LSeries ↗χ s) ∧
      LSeries ↗χ s ≠ 0) ∧
    ((∀ s : ℂ, 1 < s.re → LSeries ↗(1 : DirichletCharacter ℂ q) s =
      riemannZeta s * factors q s) ∧
      DifferentiableOn ℂ (fun s => riemannZeta s * factors q s) {s | 0 < s.re ∧ s ≠ 1} ∧
      Tendsto (fun s => (s-1) * (riemannZeta s * factors q s)) (𝓝[≠] 1) (𝓝 (factors q 1)) ∧
      factors q 1 ≠ 0) ∧
    (χ ≠ 1 → ∀ s : ℂ, 0 < s.re →
      Tendsto (fun N => partialSums χ N s) atTop (𝓝 (s * I χ s)) ∧
      DifferentiableAt ℂ (fun z => z * I χ z) s) :=
  ⟨fun _ h => product χ h, principal q, fun h _ hs => nonprincipal χ h hs⟩

end
end Arche.Lessons.AnalyticPrimes.Characters
