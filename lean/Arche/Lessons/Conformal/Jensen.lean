import Mathlib
import Arche.Lessons.Conformal.Star
import Arche.Lessons.ComplexAnalysis.CauchyFormula

open Filter Set Metric Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.Conformal.Jensen

variable {U S : Set ℂ} {f : ℂ → ℂ} {R : ℝ}

/-- `A` lists the zeros of `f` in `S`, each as often as its order says. -/
def Listed (f : ℂ → ℂ) (S : Set ℂ) (A : Multiset ℂ) : Prop :=
  (∀ a ∈ A, a ∈ S) ∧ ∀ z ∈ S, (A.count z : ℕ∞) = analyticOrderAt f z

lemma Listed.zero {A : Multiset ℂ} (h : Listed f S A) {a : ℂ} (ha : a ∈ A) : f a = 0 := by
  by_contra ne
  have e := h.2 a (h.1 a ha)
  rw [analyticOrderAt_eq_zero.mpr (.inr ne)] at e
  exact Multiset.count_ne_zero.mpr ha (by exact_mod_cast e)

/-- Finitely many zeros in a disc, if the centre is not a zero. -/
lemma finiteZeros {r : ℝ} (hr : 0 ≤ r) (an : AnalyticOnNhd ℂ f (closedBall 0 r))
    (h0 : f 0 ≠ 0) : {z | z ∈ closedBall (0 : ℂ) r ∧ f z = 0}.Finite := by
  by_contra h
  obtain ⟨a, ha, acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    (isCompact_closedBall 0 r) fun _ hz => hz.1
  refine h0 (an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_closedBall 0 r).isPreconnected ha ?_ (mem_closedBall_self hr))
  exact (accPt_iff_frequently_nhdsNE.mp acc).mono fun _ hz => hz.2

/-- The zeros in a subset of a disc can be listed. -/
lemma listing {r : ℝ} (hr : 0 ≤ r) (an : AnalyticOnNhd ℂ f (closedBall 0 r))
    (h0 : f 0 ≠ 0) (sub : S ⊆ closedBall 0 r) : ∃ A, Listed f S A := by
  classical
  have fin : {z | z ∈ S ∧ f z = 0}.Finite :=
    (finiteZeros hr an h0).subset fun z hz => ⟨sub hz.1, hz.2⟩
  have top (z : ℂ) (hz : z ∈ S) : analyticOrderAt f z ≠ ⊤ := by
    refine an.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 r).isPreconnected
      (mem_closedBall_self hr) (sub hz) ?_
    rw [analyticOrderAt_eq_zero.mpr (.inr h0)]
    exact ENat.zero_ne_top
  refine ⟨∑ z ∈ fin.toFinset, analyticOrderNatAt f z • {z}, ?_, ?_⟩
  · intro a ha
    obtain ⟨z, hz, h⟩ := Multiset.mem_sum.mp ha
    obtain rfl := Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul h)
    exact (fin.mem_toFinset.mp hz).1
  · intro z hz
    rw [← Nat.cast_analyticOrderNatAt (top z hz), Multiset.count_sum']
    simp only [Multiset.count_nsmul, Multiset.count_singleton, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · have ne : f z ≠ 0 := fun e => h (fin.mem_toFinset.mpr ⟨hz, e⟩)
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr ne)]
      rfl

/-- Divide out listed zeros, one after the other. -/
lemma divide (o : IsOpen U) (A : Multiset ℂ) (sub : ∀ a ∈ A, a ∈ U)
    (d : DifferentiableOn ℂ f U) (le : ∀ z ∈ U, (A.count z : ℕ∞) ≤ analyticOrderAt f z) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
      (∀ z ∈ U, f z = (A.map fun a => z - a).prod * h z) ∧
      ∀ z ∈ U, analyticOrderAt f z = A.count z + analyticOrderAt h z := by
  classical
  induction A using Multiset.induction_on generalizing f with
  | empty => exact ⟨f, d, by simp, by simp⟩
  | cons a A ih =>
    have ha : a ∈ U := sub a (Multiset.mem_cons_self a A)
    have fa : f a = 0 := by
      by_contra ne
      have := le a ha
      rw [analyticOrderAt_eq_zero.mpr (.inr ne), Multiset.count_cons_self] at this
      simp at this
    let g := dslope f a
    have dg : DifferentiableOn ℂ g U := (Complex.differentiableOn_dslope (o.mem_nhds ha)).mpr d
    have split (z : ℂ) : f z = (z - a) * g z := by
      have := sub_smul_dslope f a z
      rw [fa, sub_zero, smul_eq_mul] at this
      exact this.symm
    have ord (z : ℂ) (hz : z ∈ U) :
        analyticOrderAt f z = (if z = a then 1 else 0) + analyticOrderAt g z := by
      have al : AnalyticAt ℂ (fun w : ℂ => w - a) z := by fun_prop
      have m := analyticOrderAt_mul al (dg.analyticAt (o.mem_nhds hz))
      rw [show (fun w => w - a) * g = f from funext fun w => (split w).symm] at m
      rw [m]
      congr 1
      split_ifs with h
      · subst h
        exact (AnalyticAt.analyticOrderAt_eq_natCast (n := 1) al).mpr
          ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w => by simp⟩
      · exact analyticOrderAt_eq_zero.mpr (.inr (sub_ne_zero.mpr h))
    have cnt (z : ℂ) : (((a ::ₘ A).count z : ℕ) : ℕ∞) = (if z = a then 1 else 0) + A.count z := by
      rw [Multiset.count_cons, Nat.cast_add, add_comm]
      split_ifs <;> simp
    obtain ⟨h, dh, eh, oh⟩ := ih (fun b hb => sub b (Multiset.mem_cons_of_mem hb)) dg (by
      intro z hz
      have := le z hz
      rw [cnt, ord z hz] at this
      refine (ENat.add_le_add_iff_left ?_).mp this
      split_ifs <;> simp)
    refine ⟨h, dh, fun z hz => ?_, fun z hz => ?_⟩
    · rw [split, eh z hz, Multiset.map_cons, Multiset.prod_cons, mul_assoc]
    · rw [ord z hz, oh z hz, cnt, add_assoc]

/-- A slightly larger disc on which a function without zeros in the closed disc has none. -/
lemma larger (hR : 0 < R) (o : IsOpen U) (sub : closedBall 0 R ⊆ U)
    (d : DifferentiableOn ℂ f U) (nz : ∀ z ∈ closedBall (0 : ℂ) R, f z ≠ 0) :
    ∃ T > R, ball 0 T ⊆ U ∧ ∀ z ∈ ball (0 : ℂ) T, f z ≠ 0 := by
  have oV : IsOpen (U ∩ f ⁻¹' {0}ᶜ) :=
    d.continuousOn.isOpen_inter_preimage o isClosed_singleton.isOpen_compl
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) R).exists_thickening_subset_open oV
    fun z hz => ⟨sub hz, nz z hz⟩
  rw [thickening_closedBall hδ hR.le] at h
  exact ⟨δ+R, by linarith, fun z hz => (h hz).1, fun z hz => (h hz).2⟩

/-- ana.conformal.jensen.proof, Step 1: the formula holds if there are no zeros. -/
lemma without (hR : 0 < R) (o : IsOpen U) (sub : closedBall 0 R ⊆ U)
    (d : DifferentiableOn ℂ f U) (nz : ∀ z ∈ closedBall (0 : ℂ) R, f z ≠ 0) :
    (2*Real.pi)⁻¹ * ∫ t in (0:ℝ)..2*Real.pi, Real.log ‖f (circleMap 0 R t)‖ =
      Real.log ‖f 0‖ := by
  obtain ⟨T, hT, sT, nT⟩ := larger hR o sub d nz
  have inside : closedBall (0 : ℂ) R ⊆ ball 0 T := closedBall_subset_ball hT
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) T := mem_ball_self (hR.trans hT)
  obtain ⟨g, _, dg, _, eg⟩ := (Star.star isOpen_ball h0
    ((convex_ball (0 : ℂ) T).starConvex h0) (d.mono sT)).2 nT
  have re (z : ℂ) (hz : z ∈ ball (0 : ℂ) T) : Real.log ‖f z‖ = (g z).re := by
    rw [(eg z hz).1, Complex.norm_exp, Real.log_exp]
  have on (t : ℝ) : circleMap 0 R t ∈ ball (0 : ℂ) T := inside (circleMap_mem_closedBall 0 hR.le t)
  have mean := (ComplexAnalysis.CauchyFormula.cauchyFormula isOpen_ball dg hR inside).2.2
  have cont : Continuous fun t => g (circleMap 0 R t) :=
    dg.continuousOn.comp_continuous (continuous_circleMap 0 R) on
  have real := Complex.reCLM.intervalIntegral_comp_comm 
    (cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2*Real.pi))
  simp only [Complex.reCLM_apply] at real
  simp only [fun t => re _ (on t)]
  rw [re 0 h0, real, mean, ← Complex.re_ofReal_mul]
  push_cast
  rfl

/-- The product of the factors `(R² - ā z) / R`. -/
def top (R : ℝ) (A : Multiset ℂ) (z : ℂ) : ℂ :=
  (A.map fun a => ((R : ℂ)^2 - conj a * z) / R).prod

lemma topDiff (A : Multiset ℂ) : Differentiable ℂ (top R A) := by
  induction A using Multiset.induction_on with
  | empty =>
    rw [show top R 0 = fun _ => 1 from funext fun z => by simp [top]]
    exact differentiable_const 1
  | cons a A ih =>
    have e : top R (a ::ₘ A) = fun z => ((R : ℂ)^2 - conj a * z) / R * top R A z := by
      ext z; simp [top]
    rw [e]
    exact Differentiable.mul (by fun_prop) ih

/-- `R² - ā z = 0` only for `|z| = R² / |a| > R`. -/
lemma topNe (hR : 0 < R) {A : Multiset ℂ} (sub : ∀ a ∈ A, ‖a‖ < R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    top R A z ≠ 0 := by
  rw [top, Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  rintro ⟨a, ha, e⟩
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [div_eq_zero_iff, or_iff_left hR', sub_eq_zero] at e
  have n := congrArg norm e
  rw [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at n
  nlinarith [sub a ha, norm_nonneg a, norm_nonneg z]

/-- For `|z| = R` we have `|R² - ā z| = R |z - a|`. -/
lemma circle (hR : 0 < R) (A : Multiset ℂ) {z : ℂ} (hz : ‖z‖ = R) :
    ‖top R A z‖ = ‖(A.map fun a => z - a).prod‖ := by
  induction A using Multiset.induction_on with
  | empty => simp [top]
  | cons a A ih =>
    have e : ‖((R : ℂ)^2 - conj a * z) / R‖ = ‖z - a‖ := by
      have s : (R : ℂ)^2 = z * conj z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; push_cast; rfl
      rw [s, show z * conj z - conj a * z = z * conj (z - a) by rw [map_sub]; ring, norm_div,
        norm_mul, RCLike.norm_conj, hz, Complex.norm_real, Real.norm_of_nonneg hR.le,
        mul_div_cancel_left₀ _ hR.ne']
    simp only [top, Multiset.map_cons, Multiset.prod_cons, norm_mul] at ih ⊢
    rw [ih, e]

/-- At the centre the factors have the product `∏ R`, against `∏ |a|` for `∏ (z - a)`. -/
lemma centre (hR : 0 < R) (A : Multiset ℂ) (ne : ∀ a ∈ A, a ≠ 0) :
    Real.log ‖top R A 0‖ = Real.log ‖(A.map fun a => 0 - a).prod‖ +
      (A.map fun a => Real.log (R / ‖a‖)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [top]
  | cons a A ih =>
    have ih := ih fun b hb => ne b (Multiset.mem_cons_of_mem hb)
    have ha : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr (ne a (Multiset.mem_cons_self a A))
    have t : ‖top R A 0‖ ≠ 0 := by
      have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      rw [norm_ne_zero_iff, top, Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
      rintro ⟨b, -, e⟩
      simp [hR'] at e
    have p : ‖(A.map fun a => 0 - a).prod‖ ≠ 0 := by
      rw [norm_ne_zero_iff, Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
      rintro ⟨b, hb, e⟩
      exact ne b (Multiset.mem_cons_of_mem hb) (by simpa using e)
    have f1 : ‖((R : ℂ)^2 - conj a * 0) / R‖ = R := by
      rw [mul_zero, sub_zero, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      field_simp
    have e : top R (a ::ₘ A) 0 = ((R : ℂ)^2 - conj a * 0) / R * top R A 0 := by simp [top]
    rw [e, norm_mul, f1, Real.log_mul hR.ne' t, ih, Multiset.map_cons, Multiset.prod_cons,
      norm_mul, zero_sub, norm_neg, Real.log_mul ha p, Multiset.map_cons, Multiset.sum_cons,
      Real.log_div hR.ne' ha]
    ring

/-- ana.conformal.jensen.proof, Step 2, which is part (a). -/
theorem formula (hR : 0 < R) (o : IsOpen U) (sub : closedBall 0 R ⊆ U)
    (d : DifferentiableOn ℂ f U) (h0 : f 0 ≠ 0) (edge : ∀ z, ‖z‖ = R → f z ≠ 0)
    {A : Multiset ℂ} (hA : Listed f (ball 0 R) A) :
    (2*Real.pi)⁻¹ * ∫ t in (0:ℝ)..2*Real.pi, Real.log ‖f (circleMap 0 R t)‖ =
      Real.log ‖f 0‖ + (A.map fun a => Real.log (R / ‖a‖)).sum := by
  classical
  have lt (a : ℂ) (ha : a ∈ A) : ‖a‖ < R := by simpa using hA.1 a ha
  have inU (a : ℂ) (ha : a ∈ A) : a ∈ U := sub (ball_subset_closedBall (hA.1 a ha))
  obtain ⟨h, dh, eh, oh⟩ := divide o A inU d (by
    intro z _
    by_cases hz : z ∈ ball (0 : ℂ) R
    · exact (hA.2 z hz).le
    · rw [Multiset.count_eq_zero.mpr fun k => hz (hA.1 z k)]
      exact zero_le)
  have nh (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) : h z ≠ 0 := by
    have zU := sub hz
    rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with k | k
    · have e := oh z zU
      rw [← hA.2 z (by simpa using k)] at e
      have z0 : analyticOrderAt h z = 0 := by
        generalize analyticOrderAt h z = x at e
        induction x using ENat.recTopCoe with
        | top => simp at e
        | coe x =>
          have : A.count z = A.count z + x := by exact_mod_cast e
          exact_mod_cast (show x = 0 by omega)
      exact ((dh.analyticAt (o.mem_nhds zU)).analyticOrderAt_eq_zero).mp z0
    · exact fun e => edge z k (by rw [eh z zU, e, mul_zero])
  -- the function `F`, in which each `z - a` has been replaced
  let F := fun z => top R A z * h z
  have J := without (f := F) hR o sub ((topDiff A).differentiableOn.mul dh)
    fun z hz => mul_ne_zero (topNe hR lt (mem_closedBall_zero_iff.mp hz)) (nh z hz)
  have on (t : ℝ) : ‖F (circleMap 0 R t)‖ = ‖f (circleMap 0 R t)‖ := by
    have hc := circleMap_mem_closedBall (0 : ℂ) hR.le t
    rw [eh _ (sub hc), norm_mul, norm_mul, circle hR A (by simp [abs_of_pos hR])]
  simp only [on] at J
  have c0 := mem_closedBall_self (x := (0 : ℂ)) hR.le
  have f0 := eh 0 (sub c0)
  have ne (a : ℂ) (ha : a ∈ A) : a ≠ 0 := by
    rintro rfl
    exact h0 (hA.zero ha)
  have p0 : ‖(A.map fun a => 0 - a).prod‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact left_ne_zero_of_mul (f0 ▸ h0)
  have hn := norm_ne_zero_iff.mpr (nh 0 c0)
  have t0 := norm_ne_zero_iff.mpr (topNe hR lt (z := 0) (by simpa using hR.le))
  rw [J, f0, norm_mul, norm_mul, Real.log_mul t0 hn, Real.log_mul p0 hn, centre hR A ne]
  ring

end Arche.Lessons.Conformal.Jensen
