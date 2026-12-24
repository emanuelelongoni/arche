import Mathlib
import Arche.Lessons.SeveralComplex.Cauchy
import Arche.Lessons.SeveralComplex.DiscZeros
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

namespace Arche.Lessons.SeveralComplex.ZeroSums
noncomputable section
open Set Metric Filter Topology Polynomial Function
open scoped Real
open Arche.Lessons.SeveralComplex.Cauchy
open Arche.Lessons.SeveralComplex.DiscZeros

/-! ### Step 1 -/

section circle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The choice of ρ and δ. -/
structure Disc (F : E × ℂ → ℂ) (ρ δ : ℝ) (m : ℕ) : Prop where
  rho : 0 < ρ
  del : 0 < δ
  order : analyticOrderAt (fun w => F (0, w)) 0 = m
  axis : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ ρ → F (0, w) ≠ 0
  circle : ∀ z : E, ‖z‖ < δ → ∀ w : ℂ, ‖w‖ = ρ → F (z, w) ≠ 0
  an : ∀ z : E, ‖z‖ < δ → ∀ w : ℂ, ‖w‖ ≤ ρ → AnalyticAt ℂ F (z, w)

/-- Choose an isolating disc and keep its entire boundary free of zeros. -/
theorem isolatingCircle {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (0, 0)) {m : ℕ}
    (ho : analyticOrderAt (fun w : ℂ => f (0,w)) 0 = m) : ∃ ρ δ : ℝ, Disc f ρ δ m := by
  have ha : AnalyticAt ℂ (fun w : ℂ => f (0,w)) 0 :=
    hf.comp (f := fun w : ℂ => ((0 : E), w)) (analyticAt_const.prod analyticAt_id)
  have hn := ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    rw [← analyticOrderAt_eq_top, ho]
    simp)
  have he : ∀ᶠ w : ℂ in 𝓝 0, w ≠ 0 → f (0,w) ≠ 0 := eventually_nhdsWithin_iff.mp hn
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hf.eventually_analyticAt
  obtain ⟨ρ, hρ, hsmall⟩ := nhds_basis_closedBall.mem_iff.mp
    (he.and (eventually_mem_set.mpr (ball_mem_nhds (0 : ℂ) hr)))
  have split (w : ℂ) (hw : ‖w‖ ≤ ρ) : (w ≠ 0 → f (0,w) ≠ 0) ∧ ‖w‖ < r := by
    simpa [mem_ball, dist_zero_right] using hsmall (show w ∈ closedBall 0 ρ by
      simpa [mem_closedBall] using hw)
  have regular (z : E) (hz : ‖z‖ < r) (w : ℂ) (hw : ‖w‖ ≤ ρ) : AnalyticAt ℂ f (z,w) := by
    apply hball
    simpa [mem_closedBall, Prod.dist_eq, max_le_iff] using And.intro hz.le (split w hw).2.le
  let U := interior {p | f p ≠ 0}
  have sub : ({0} : Set E) ×ˢ sphere (0 : ℂ) ρ ⊆ U := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    change z = 0 at hz
    subst z
    have eq : ‖w‖ = ρ := by simpa [mem_sphere] using hw
    have hne := (split w eq.le).1 (norm_pos_iff.mp (eq.symm ▸ hρ : 0 < ‖w‖))
    exact mem_interior_iff_mem_nhds.mpr
      ((regular 0 (by simpa using hr) w eq.le).continuousAt.eventually_ne hne)
  obtain ⟨V,W,hV,_,h0,hW,hVW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (show IsOpen U from isOpen_interior) sub
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨ρ, min δ r, hρ, lt_min hδ hr, ho, fun w hw h => (split w h).1 (norm_pos_iff.mp hw),
    ?_, fun z hz => regular z (lt_min_iff.mp hz).2⟩
  intro z hz w hw
  exact interior_subset (hVW (show (z,w) ∈ V ×ˢ W from
    ⟨hd (by simpa [mem_ball] using (lt_min_iff.mp hz).1),
     hW (by simpa [mem_sphere] using hw)⟩))
end circle

variable {n m : ℕ} {F : Point n × ℂ → ℂ} {ρ δ : ℝ}

/-- The function of w for fixed z'. -/
abbrev at' (F : Point n × ℂ → ℂ) (z : Point n) : ℂ → ℂ := fun w => F (z, w)

lemma slice_an {z : Point n} {w : ℂ} (h : AnalyticAt ℂ F (z, w)) : AnalyticAt ℂ (at' F z) w :=
  AnalyticAt.comp (g := F) (f := fun w : ℂ => (z, w)) h (analyticAt_const.prod analyticAt_id)

lemma Disc.good (d : Disc F ρ δ m) {z : Point n} (hz : ‖z‖ < δ) : Good (at' F z) ρ :=
  ⟨d.rho, fun w hw => slice_an (d.an z hz w (by simpa using hw)),
    fun w hw => d.circle z hz w (by simpa using hw)⟩

lemma slice_deriv {z : Point n} {w : ℂ} (h : AnalyticAt ℂ F (z, w)) :
    deriv (at' F z) w = fderiv ℂ F (z, w) (0, 1) :=
  (h.differentiableAt.hasFDerivAt.comp_hasDerivAt w
    ((hasDerivAt_const w z).prodMk (hasDerivAt_id w))).deriv

/-- The integral over |w| = ρ of wᵏ(∂f/∂w)/f, divided by 2πi. -/
def integral (F : Point n × ℂ → ℂ) (ρ : ℝ) (k : ℕ) (z : Point n) : ℂ := 1 / (2 * π * Complex.I) *
  ∮ w in C(0, ρ), w ^ k * (fderiv ℂ F (z, w) (0, 1) / F (z, w))

/-- The integrand is holomorphic in z', so the integral is, too. -/
theorem Disc.integral_an (d : Disc F ρ δ m) (k : ℕ) :
    AnalyticOnNhd ℂ (integral F ρ k) (ball 0 δ) := by
  intro z hz
  refine analyticAt_const.mul (TauCeti.analyticAt_circleIntegral
    (f := fun p : Point n × ℂ => p.2 ^ k * (fderiv ℂ F p (0, 1) / F p)) fun w hw => ?_)
  have hw : ‖w‖ = ρ := by simpa [abs_of_pos d.rho] using hw
  have hz : ‖z‖ < δ := by simpa using hz
  have a := d.an z hz w hw.le
  have a' : AnalyticAt ℂ (fun p => fderiv ℂ F p (0, 1)) (z, w) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : Point n), (1 : ℂ))).analyticAt _).comp a.fderiv
  exact (analyticAt_snd.pow k).mul (a'.div a (d.circle z hz w hw))

lemma Disc.integral_eq (d : Disc F ρ δ m) (k : ℕ) {z : Point n} (hz : ‖z‖ < δ) :
    integral F ρ k z = 1 / (2 * π * Complex.I) *
      ∮ w in C(0, ρ), w ^ k * (deriv (at' F z) w / at' F z w) := by
  rw [integral]
  congr 1
  refine circleIntegral.integral_congr d.rho.le fun w hw => ?_
  have hw : ‖w‖ = ρ := by simpa using hw
  simp only [slice_deriv (d.an z hz w hw.le)]

/-- At z' = 0 all zeros are 0. -/
lemma Disc.at_zero (d : Disc F ρ δ m) : list (at' F 0) ρ = Multiset.replicate m 0 := by
  have g := d.good (z := 0) (by simpa using d.del)
  have o0 : analyticOrderNatAt (at' F 0) 0 = m := by rw [analyticOrderNatAt, d.order]; rfl
  have sub (a) (ha : a ∈ zeroSet (at' F 0) ρ) : a = 0 := by
    by_contra h
    exact d.axis a (norm_pos_iff.mpr h) (by simpa using (g.mem.mp ha).1) (g.mem.mp ha).2
  classical
  refine Multiset.eq_replicate.mpr ⟨?_, fun b hb => ?_⟩
  · rw [← o0, ← g.count (mem_closedBall_self d.rho.le), eq_comm, Multiset.count_eq_card]
    intro b hb
    rw [← P_roots] at hb
    exact (sub b (root ((mem_roots P_monic.ne_zero).mp hb))).symm
  · rw [← P_roots] at hb
    exact sub b (root ((mem_roots P_monic.ne_zero).mp hb))

/-- ana.several-complex.preparation.proof, step 1: for all z' there are m zeros. Their number is
the integral with k = 0 by ana.complex.argument, so it is continuous, and it is an integer. -/
theorem Disc.card (d : Disc F ρ δ m) {z : Point n} (hz : ‖z‖ < δ) :
    Multiset.card (list (at' F z) ρ) = m := by
  have c : ContinuousOn (fun z => Multiset.card (list (at' F z) ρ)) (ball 0 δ) := by
    rw [Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    refine (Complex.continuous_re.comp_continuousOn (d.integral_an 0).continuousOn).congr
      fun z hz => ?_
    have hz : ‖z‖ < δ := by simpa using hz
    have e : integral F ρ 0 z = (Multiset.card (list (at' F z) ρ) : ℕ) := by
      rw [d.integral_eq 0 hz, (d.good hz).card]
      simp only [pow_zero, one_mul]
    simp [e]
  have := (convex_ball (0 : Point n) δ).isPreconnected.constant c (x := z) (y := 0)
    (by simpa using hz) (mem_ball_self d.del)
  rw [this, d.at_zero, Multiset.card_replicate]

/-! ### Step 2 -/

/-- The sums sₖ are integrals by ana.complex.residue, so they depend holomorphically on z'. -/
theorem Disc.sums (d : Disc F ρ δ m) (k : ℕ) :
    AnalyticOnNhd ℂ (fun z => ((list (at' F z) ρ).map (· ^ k)).sum) (ball 0 δ) := by
  refine (d.integral_an k).congr isOpen_ball fun z hz => ?_
  have hz : ‖z‖ < δ := by simpa using hz
  rw [d.integral_eq k hz]
  exact ((d.good hz).powers k).symm

lemma Disc.symmetric (d : Disc F ρ δ m) (k : ℕ) :
    AnalyticOnNhd ℂ (fun z => (list (at' F z) ρ).esymm k) (ball 0 δ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simpa [Multiset.esymm] using analyticOnNhd_const
    have k0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have e : (fun z => (list (at' F z) ρ).esymm k) = fun z => (k : ℂ)⁻¹ * ((-1) ^ (k + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k, (-1) ^ a.1 *
          (list (at' F z) ρ).esymm a.1 * ((list (at' F z) ρ).map (· ^ a.2)).sum) := by
      funext z
      rw [← newton, ← mul_assoc, inv_mul_cancel₀ k0, one_mul]
    rw [e]
    intro z hz
    refine analyticAt_const.mul (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a ha => ?_))
    exact (analyticAt_const.mul (ih a.1 (Finset.mem_filter.mp ha).2 z hz)).mul (d.sums a.2 z hz)

/-- The coefficient a_{j+1} of P. -/
def coefficient (F : Point n × ℂ → ℂ) (ρ : ℝ) (m : ℕ) (j : Fin m) (z : Point n) : ℂ :=
  (P (at' F z) ρ).coeff (m - 1 - j)

theorem Disc.coefficient_an (d : Disc F ρ δ m) (j : Fin m) :
    AnalyticOnNhd ℂ (coefficient F ρ m j) (ball 0 δ) := by
  have h : AnalyticOnNhd ℂ (fun z => (-1) ^ (m - (m - 1 - j)) *
      (list (at' F z) ρ).esymm (m - (m - 1 - j))) (ball 0 δ) := fun z hz =>
    analyticAt_const.mul (d.symmetric _ z hz)
  refine h.congr isOpen_ball fun z hz => ?_
  have c := d.card (z := z) (by simpa using hz)
  simp only [coefficient]
  rw [P_coeff (by omega), c]

theorem Disc.coefficient_zero (d : Disc F ρ δ m) (j : Fin m) : coefficient F ρ m j 0 = 0 := by
  have : P (at' F 0) ρ = X ^ m := by simp [P, d.at_zero]
  rw [coefficient, this, coeff_X_pow, ite_eq_right (by omega)]

/-- wᵐ + a₁wᵐ⁻¹ + ⋯ + aₘ. -/
def weier (a : Fin m → ℂ) : ℂ[X] := X ^ m + ∑ j : Fin m, C (a j) * X ^ (m - 1 - (j : ℕ))

lemma weier_eval (a : Fin m → ℂ) (w : ℂ) :
    (weier a).eval w = w ^ m + ∑ j : Fin m, a j * w ^ (m - 1 - (j : ℕ)) := by
  simp [weier, eval_finsetSum]

lemma weier_low (a : Fin m → ℂ) :
    (∑ j : Fin m, C (a j) * X ^ (m - 1 - (j : ℕ))).degree < ((m : ℕ) : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun j _ => ?_)
  exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr (by omega))

lemma weier_monic (a : Fin m → ℂ) : (weier a).Monic := monic_X_pow_add (weier_low a)

lemma weier_degree (a : Fin m → ℂ) : (weier a).natDegree = m := by
  apply natDegree_eq_of_degree_eq_some
  rw [weier, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact weier_low a),
    degree_X_pow]

lemma weier_coeff (a : Fin m → ℂ) (j : Fin m) : (weier a).coeff (m - 1 - j) = a j := by
  rw [weier, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, finsetSum_coeff,
    Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro h; exact hi (Fin.ext (by omega))
  · simp

/-- A polynomial with leading term wᵐ has this form. -/
lemma weier_of {Q : ℂ[X]} (mQ : Q.Monic) (dQ : Q.natDegree = m) :
    Q = weier fun j : Fin m => Q.coeff (m - 1 - j) := by
  conv_lhs => rw [mQ.as_sum, dQ]
  rw [weier, ← Finset.sum_range_reflect, Fin.sum_univ_eq_sum_range
    (fun i => C (Q.coeff (m - 1 - i)) * X ^ (m - 1 - i)) m]

lemma Disc.P_eval (d : Disc F ρ δ m) {z : Point n} (hz : ‖z‖ < δ) (w : ℂ) :
    (P (at' F z) ρ).eval w =
      w ^ m + ∑ j : Fin m, coefficient F ρ m j z * w ^ (m - 1 - (j : ℕ)) := by
  conv_lhs => rw [weier_of P_monic (P_degree.trans (d.card hz))]
  exact weier_eval _ w

lemma Disc.P_an (d : Disc F ρ δ m) {z : Point n} (hz : ‖z‖ < δ) (w : ℂ) :
    AnalyticAt ℂ (fun p : Point n × ℂ => (P (at' F p.1) ρ).eval p.2) (z, w) := by
  have h : AnalyticAt ℂ (fun p : Point n × ℂ =>
      p.2 ^ m + ∑ j : Fin m, coefficient F ρ m j p.1 * p.2 ^ (m - 1 - (j : ℕ))) (z, w) := by
    refine (analyticAt_snd.pow m).add (Finset.analyticAt_fun_sum _ fun j _ => ?_)
    exact (AnalyticAt.comp (g := coefficient F ρ m j) (f := Prod.fst)
      (d.coefficient_an j z (by simpa using hz)) analyticAt_fst).mul (analyticAt_snd.pow _)
  refine h.congr ?_
  have o : IsOpen {p : Point n × ℂ | ‖p.1‖ < δ} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  filter_upwards [o.mem_nhds hz] with p hp
  exact (d.P_eval hp p.2).symm

end
end Arche.Lessons.SeveralComplex.ZeroSums
