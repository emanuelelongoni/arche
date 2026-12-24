import Mathlib
import Arche.Lessons.SeveralComplex.Cauchy

namespace Arche.Lessons.SeveralComplex.Identity
noncomputable section
open Metric Set Filter Topology Function Asymptotics
open Arche.Lessons.SeveralComplex.Cauchy

variable {n : ℕ}

/-- A map to ℂⁿ is holomorphic if its coordinates are. -/
def holomap (U : Set (Point n)) (φ : Point n → Point n) := ∀ i, holomorphic U fun z => φ z i

lemma analytic_map {U : Set (Point n)} (ho : IsOpen U) {φ : Point n → Point n} :
    holomap U φ ↔ AnalyticOnNhd ℂ φ U := by
  simp only [holomap, analytic_iff ho]
  exact ⟨fun h => AnalyticOnNhd.pi h, fun h i z hz =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).comp (h z hz)⟩

/-! ### Orders of vanishing -/

lemma le_pow {i j : ℕ} (h : i ≤ j) :
    (fun y : Point n => ‖y‖ ^ j) =O[𝓝 0] fun y => ‖y‖ ^ i := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [ball_mem_nhds (0 : Point n) one_pos] with y hy
  rw [one_mul, norm_pow, norm_pow, norm_norm]
  exact pow_le_pow_of_le_one (norm_nonneg y) (mem_ball_zero_iff.mp hy).le h

section order
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {G : Point n → F}
  {q : FormalMultilinearSeries ℂ (Point n) F} {a : Point n}

/-- If G(a+h) = O(|h|ᴷ), the homogeneous parts of degree below K are 0. -/
lemma parts_zero (hG : HasFPowerSeriesAt G q a) {K : ℕ}
    (h : (fun y => G (a + y)) =O[𝓝 0] fun y => ‖y‖ ^ K) :
    ∀ j < K, ∀ y, q j (fun _ => y) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj y
    have s : q.partialSum (j + 1) = fun y => q j fun _ => y := by
      funext y
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
        Finset.sum_eq_zero fun k hk => ih k (Finset.mem_range.mp hk)
          ((Finset.mem_range.mp hk).trans hj) y, zero_add]
    have h1 := hG.isBigO_sub_partialSum_pow (j + 1)
    have h3 := (h.trans (le_pow hj)).sub h1
    simp only [sub_sub_cancel, s] at h3
    exact h3.continuousMultilinearMap_apply_eq_zero y

/-- Conversely G(a+h) is the part of degree K up to O(|h|ᴷ⁺¹) if the smaller parts are 0. -/
lemma leading (hG : HasFPowerSeriesAt G q a) {K : ℕ} (h : ∀ j < K, ∀ y, q j (fun _ => y) = 0) :
    (fun y => G (a + y) - q K fun _ => y) =O[𝓝 0] fun y => ‖y‖ ^ (K + 1) := by
  have h1 := hG.isBigO_sub_partialSum_pow (K + 1)
  refine h1.congr_left fun y => ?_
  rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.sum_eq_zero fun k hk => h k (Finset.mem_range.mp hk) y, zero_add]

/-- The parts of a power series are known from the function. -/
lemma parts_unique {q' : FormalMultilinearSeries ℂ (Point n) F} (hG : HasFPowerSeriesAt G q a)
    (hG' : HasFPowerSeriesAt G q' a) (j : ℕ) (y : Point n) :
    q j (fun _ => y) = q' j fun _ => y := by
  have h := hG.sub hG'
  rw [sub_self] at h
  have := parts_zero h (K := j + 1) (isBigO_zero _ _) j (Nat.lt_succ_self j) y
  exact sub_eq_zero.mp this

lemma constant_eq (y : Point n) : ![y] = fun _ : Fin 1 => y := by
  funext i; rw [Subsingleton.elim i 0]; rfl

end order

/-! ### Step 1 -/

variable {Ω : Set (Point n)} {φ : Point n → Point n} {a : Point n}

/-- φᵐ(z) = z + mP(z) + ⋯, where D = φ - id has order K ≥ 2: the error has order K+1. -/
lemma iterates {p : FormalMultilinearSeries ℂ (Point n) (Point n)}
    (hD : HasFPowerSeriesAt (fun z => φ z - z) p a) {K : ℕ} (hK : 2 ≤ K)
    (h0 : ∀ j < K, ∀ y, p j (fun _ => y) = 0) (m : ℕ) :
    (fun y => φ^[m] (a + y) - (a + y) - (m : ℂ) • p K fun _ => y) =O[𝓝 0]
      fun y => ‖y‖ ^ (K + 1) := by
  induction m with
  | zero =>
    refine (isBigO_zero (E' := Point n) (fun y : Point n => ‖y‖ ^ (K + 1)) _).congr_left
      fun y => ?_
    simp
  | succ m ih =>
    let P := fun y : Point n => p K fun _ => y
    let u := fun y => φ^[m] (a + y) - a
    have PK : P =O[𝓝 0] fun y => ‖y‖ ^ K := by
      refine IsBigO.of_bound ‖p K‖ (Eventually.of_forall fun y => ?_)
      simpa using (p K).le_opNorm fun _ => y
    -- u(h) = h + O(|h|²)
    have u2 : (fun y => u y - y) =O[𝓝 0] fun y => ‖y‖ ^ 2 := by
      have h := (ih.trans (le_pow (by omega : 2 ≤ K + 1))).add
        ((PK.trans (le_pow hK)).const_smul_left (m : ℂ))
      refine h.congr_left fun y => ?_
      simp only [u, P, Pi.smul_apply]; abel
    have u1 : u =O[𝓝 0] fun y => ‖y‖ := by
      have h := (u2.trans (by simpa using le_pow (by norm_num : 1 ≤ 2))).add
        (isBigO_refl (fun y : Point n => y) (𝓝 0)).norm_right
      exact h.congr_left fun y => by simp
    have u0 : Tendsto u (𝓝 0) (𝓝 0) :=
      u1.trans_tendsto (by simpa using (continuous_norm (E := Point n)).tendsto 0)
    -- D(a + u(h)) = P(u(h)) + O(|h|ᴷ⁺¹)
    have e1 : (fun y => (φ (a + u y) - (a + u y)) - P (u y)) =O[𝓝 0]
        fun y => ‖y‖ ^ (K + 1) :=
      ((leading hD h0).comp_tendsto u0).trans (u1.norm_left.pow _)
    -- P(u(h)) = P(h) + O(|h|ᴷ⁺¹)
    have e2 : (fun y => P (u y) - P y) =O[𝓝 0] fun y => ‖y‖ ^ (K + 1) := by
      obtain ⟨c, hc, b1⟩ := u1.exists_pos
      have b : (fun y => P (u y) - P y) =O[𝓝 0] fun y => ‖y‖ ^ (K - 1) * ‖y‖ ^ 2 := by
        have t : (fun y => P (u y) - P y) =O[𝓝 0] fun y => ‖y‖ ^ (K - 1) * ‖u y - y‖ := by
          refine IsBigO.of_bound (‖p K‖ * K * (max c 1) ^ (K - 1)) ?_
          filter_upwards [b1.bound] with y hy
          rw [norm_norm] at hy
          have bd := (p K).norm_image_sub_le (fun _ => u y) fun _ => y
          have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
          have cm : ‖(fun _ : Fin K => u y) - fun _ => y‖ = ‖u y - y‖ :=
            pi_norm_const (ι := Fin K) (u y - y)
          rw [cm, pi_norm_const, pi_norm_const, Fintype.card_fin] at bd
          have mx : max ‖u y‖ ‖y‖ ≤ max c 1 * ‖y‖ := by
            rw [max_mul_of_nonneg _ _ (norm_nonneg y), one_mul]
            exact max_le_max_right _ hy
          rw [norm_mul, norm_pow, norm_norm, norm_norm]
          calc _ ≤ _ := bd
            _ ≤ ‖p K‖ * K * (max c 1 * ‖y‖) ^ (K - 1) * ‖u y - y‖ := by gcongr
            _ = _ := by rw [mul_pow]; ring
        exact t.trans ((isBigO_refl _ _).mul u2.norm_left)
      refine b.congr_right fun y => ?_
      rw [← pow_add]; congr 1; omega
    refine ((e1.add e2).add ih).congr_left fun y => ?_
    have au : a + u y = φ^[m] (a + y) := by simp [u]
    rw [au, iterate_succ_apply']
    simp only [P, Nat.cast_succ, add_smul, one_smul]
    abel

/-- A map of Ω to itself that is the identity up to order 2 at a is the identity to all orders:
the parts mP of the iterates are bounded by Cauchy (b). -/
lemma orders (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω) (hφ : holomap Ω φ)
    (mφ : MapsTo φ Ω Ω) {p : FormalMultilinearSeries ℂ (Point n) (Point n)}
    (hD : HasFPowerSeriesAt (fun z => φ z - z) p a)
    (h2 : (fun y => φ (a + y) - (a + y)) =O[𝓝 0] fun y => ‖y‖ ^ 2) (j : ℕ) (y : Point n) :
    p j (fun _ => y) = 0 := by
  induction j using Nat.strong_induction_on generalizing y with
  | _ K ih =>
    rcases lt_or_ge K 2 with hK | hK
    · exact parts_zero hD h2 K hK y
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    obtain ⟨r, hr, sub⟩ := polyNhds ho ha
    have it (m : ℕ) : AnalyticOnNhd ℂ φ^[m] Ω ∧ MapsTo φ^[m] Ω Ω := by
      induction m with
      | zero => exact ⟨analyticOnNhd_id, mapsTo_id Ω⟩
      | succ m im =>
        rw [iterate_succ']
        exact ⟨((analytic_map ho).mp hφ).comp im.1 im.2, mφ.comp im.2⟩
    funext i
    -- the part of degree K of φᵐ is m times that of φ
    have key (m : ℕ) : ‖(m : ℂ) * p K (fun _ => y) i‖ ≤
        ∑ α ∈ Finset.univ.piAntidiag K, ‖∏ i, y i ^ α i‖ * (M * r⁻¹ ^ K) := by
      have hol : holomorphic Ω fun z => φ^[m] z i := (analytic_map ho).mpr (it m).1 i
      obtain ⟨s, hs, hc⟩ := taylor ho hol sub (half_pos hr) (half_lt_self hr)
      obtain ⟨q, hq⟩ := (it m).1 a ha
      have hqi : HasFPowerSeriesAt (fun z => φ^[m] z i) _ a :=
        let ⟨_, hq'⟩ := hq
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
          i).comp_hasFPowerSeriesOnBall hq').hasFPowerSeriesAt
      have eq1 : s K (fun _ => y) = q K (fun _ => y) i :=
        parts_unique hs.hasFPowerSeriesAt hqi K y
      -- compare φᵐ with id + m(φ - id)
      have hI := (ContinuousLinearMap.id ℂ (Point n)).hasFPowerSeriesAt a
      have hG := (hq.sub hI).sub (hD.const_smul (c := (m : ℂ)))
      have oG := (iterates hD hK ih m).sub ((leading hD ih).const_smul_left (m : ℂ))
      have eq2 := parts_zero hG (K := K + 1) (oG.congr_left fun y => by
        simp only [Pi.smul_apply, Pi.sub_apply, ContinuousLinearMap.id_apply, smul_sub]; abel)
        K (Nat.lt_succ_self K) y
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
      have eq3 : q (k + 2) (fun _ => y) = (m : ℂ) • p (k + 2) fun _ => y := by
        have : q (k + 2) (fun _ => y) - 0 - (m : ℂ) • p (k + 2) (fun _ => y) = 0 := eq2
        rwa [sub_zero, sub_eq_zero] at this
      have eq4 : (m : ℂ) * p (k + 2) (fun _ => y) i = s (k + 2) fun _ => y := by
        rw [eq1, eq3]; rfl
      rw [eq4, s.apply_eq_sum_mvCoeff]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
      rw [norm_smul, hc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := coeff_bound hr (hol.1.mono (torus_closed.trans sub))
        (fun z hz => (norm_le_pi_norm _ i).trans (hM _ ((it m).2 (sub hz)))) α
      rwa [(Finset.mem_piAntidiag.mp hα).1] at this
    by_contra ne
    have pos : 0 < ‖p K (fun _ => y) i‖ := norm_pos_iff.mpr ne
    obtain ⟨m, hm⟩ := exists_nat_gt
      ((∑ α ∈ Finset.univ.piAntidiag K, ‖∏ i, y i ^ α i‖ * (M * r⁻¹ ^ K)) /
        ‖p K (fun _ => y) i‖)
    have := key m
    rw [norm_mul, Complex.norm_natCast] at this
    exact absurd ((div_lt_iff₀ pos).mp hm) (not_lt.mpr this)

/-- A holomorphic map whose homogeneous parts at a are all 0 is 0 on a connected set. -/
lemma vanish (ho : IsOpen Ω) (hc : IsConnected Ω) (ha : a ∈ Ω) {D : Point n → Point n}
    (hD : AnalyticOnNhd ℂ D Ω) {p : FormalMultilinearSeries ℂ (Point n) (Point n)}
    (hp : HasFPowerSeriesAt D p a) (h : ∀ j y, p j (fun _ => y) = 0) : EqOn D 0 Ω := by
  have ev : ∀ᶠ z in 𝓝 a, D z = 0 := by
    obtain ⟨r, hr⟩ := hp
    filter_upwards [Metric.eball_mem_nhds a hr.r_pos] with z hz
    have := hr.hasSum_sub hz
    simp only [h] at this
    exact this.unique hasSum_zero
  obtain ⟨W, hW, oW, aW⟩ := _root_.eventually_nhds_iff.mp (ev.and (ho.mem_nhds ha))
  intro z hz
  funext i
  exact zeros ho hc ((analytic_map ho).mpr hD i) oW ⟨a, aW⟩ (fun z hz => (hW z hz).2)
    (fun z hz => congrFun (hW z hz).1 i) hz

/-- ana.several-complex.cartan.proof, step 1 (Cartan). -/
theorem identity (ho : IsOpen Ω) (hc : IsConnected Ω) (hb : Bornology.IsBounded Ω) (ha : a ∈ Ω)
    (hφ : holomap Ω φ) (mφ : MapsTo φ Ω Ω) (fix : φ a = a)
    (d : fderiv ℂ φ a = ContinuousLinearMap.id ℂ (Point n)) : EqOn φ id Ω := by
  have an : AnalyticOnNhd ℂ (fun z => φ z - z) Ω :=
    ((analytic_map ho).mp hφ).sub analyticOnNhd_id
  obtain ⟨p, hp⟩ := an a ha
  have p0 (y) : p 0 (fun _ => y) = 0 := by
    have := hp.coeff_zero fun _ => y
    simpa [fix] using this
  have p1 (y) : p 1 (fun _ => y) = 0 := by
    have h1 := hp.hasFDerivAt.fderiv
    have h2 : fderiv ℂ (fun z => φ z - z) a = 0 := by
      have := (((analytic_map ho).mp hφ a ha).differentiableAt.hasFDerivAt.sub
        (hasFDerivAt_id a)).fderiv
      rw [d, sub_self] at this
      exact this
    have := congrArg (fun L => L y) (h1.symm.trans h2)
    rw [← constant_eq y]
    simpa using this
  have h2 : (fun y => φ (a + y) - (a + y)) =O[𝓝 0] fun y => ‖y‖ ^ 2 := by
    refine (hp.isBigO_sub_partialSum_pow 2).congr_left fun y => ?_
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, p0, p1]
  have v := vanish ho hc ha an hp (orders ho hb ha hφ mφ hp h2)
  exact fun z hz => sub_eq_zero.mp (v hz)

end
end Arche.Lessons.SeveralComplex.Identity
