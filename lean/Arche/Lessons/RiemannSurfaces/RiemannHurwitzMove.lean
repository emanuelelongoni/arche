import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-! A homeomorphism of the plane that moves finitely many given points to other given points. It
is a translation near each of the points and the identity far away. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitzMove
noncomputable section
open Set Filter Metric Topology
open scoped NNReal

variable {ι : Type*}

/-- There is a homeomorphism of the plane that moves the points `a i` to the points `b i`. -/
def Moves (a b : ι → ℂ) : Prop := ∃ φ : ℂ ≃ₜ ℂ, (∀ i, ∀ᶠ z in 𝓝 (a i), φ z = z + (b i - a i)) ∧
  ∀ᶠ z in cocompact ℂ, φ z = z

lemma Moves.trans {a b c : ι → ℂ} (h : Moves a b) (h' : Moves b c) : Moves a c := by
  obtain ⟨φ, h1, h2⟩ := h
  obtain ⟨ψ, h3, h4⟩ := h'
  refine ⟨φ.trans ψ, fun i => ?_, ?_⟩
  · have e : φ (a i) = b i := by rw [(h1 i).self_of_nhds]; ring
    have := φ.continuous.continuousAt (x := a i)
    rw [ContinuousAt, e] at this
    filter_upwards [h1 i, this.eventually (h3 i)] with z hz hz'
    rw [Homeomorph.trans_apply, hz', hz]; ring
  · filter_upwards [h2, h4] with z hz hz'
    rw [Homeomorph.trans_apply, hz, hz']

lemma Moves.symm {a b : ι → ℂ} (h : Moves a b) : Moves b a := by
  obtain ⟨φ, h1, h2⟩ := h
  refine ⟨φ.symm, fun i => ?_, ?_⟩
  · have e : φ (a i) = b i := by rw [(h1 i).self_of_nhds]; ring
    have := φ.symm.continuous.continuousAt (x := b i)
    rw [ContinuousAt, ← e, φ.symm_apply_apply, e] at this
    filter_upwards [this.eventually (h1 i)] with z hz
    rw [φ.apply_symm_apply] at hz
    linear_combination -hz
  · filter_upwards [h2] with z hz
    rw [φ.symm_apply_eq, hz]

/-- A bump of height `1` that is `1` near `c` and `0` outside a disc. -/
def bump (r : ℝ) (c z : ℂ) : ℝ := max 0 (min 1 (2 - ‖z - c‖ / r))

lemma bump_lip {r : ℝ} (hr : 0 < r) (c : ℂ) (z w : ℂ) : |bump r c z - bump r c w| ≤ ‖z - w‖ / r := by
  have h : LipschitzWith (Real.toNNReal r⁻¹) fun z : ℂ => 2 - ‖z - c‖ / r := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le), Real.dist_eq, dist_eq_norm,
      show (2 - ‖z - c‖ / r) - (2 - ‖w - c‖ / r) = r⁻¹ * (‖w - c‖ - ‖z - c‖) by field_simp; ring,
      abs_mul, abs_of_pos (inv_pos.mpr hr)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le)
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
  have := ((h.const_min 1).const_max 0).dist_le_mul z w
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le), Real.dist_eq, dist_eq_norm] at this
  rw [div_eq_inv_mul]
  exact this

lemma bump_one {r : ℝ} (hr : 0 < r) {c z : ℂ} (h : ‖z - c‖ ≤ r) : bump r c z = 1 := by
  have : ‖z - c‖ / r ≤ 1 := (div_le_one hr).mpr h
  rw [bump, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma bump_zero {r : ℝ} (hr : 0 < r) {c z : ℂ} (h : 2 * r ≤ ‖z - c‖) : bump r c z = 0 := by
  have : 2 ≤ ‖z - c‖ / r := (le_div_iff₀ hr).mpr h
  rw [bump, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

/-- Small moves of all points at the same time. -/
lemma small [Finite ι] {a : ι → ℂ} (ha : Function.Injective a) : ∃ ε > 0, ∀ b : ι → ℂ,
    (∀ i, ‖b i - a i‖ < ε) → Moves a b := by
  classical
  have := Fintype.ofFinite ι
  have sep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 3 * r < ‖a i - a j‖ := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    rw [eventually_imp_distrib_left]; intro ne
    have t : Tendsto (fun r : ℝ => 3 * r) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => 3 * r := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact t.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ne (ha h))))
  obtain ⟨r, hr, r0⟩ := (sep.and self_mem_nhdsWithin).exists
  replace r0 : 0 < r := r0
  let N : ℝ := Fintype.card ι + 1
  have N0 : 0 < N := by positivity
  refine ⟨r / (2 * N), by positivity, fun b hb => ?_⟩
  let f : ℂ → ℂ := fun z => z + ∑ i, (bump r (a i) z : ℂ) * (b i - a i)
  have app : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ)
      univ (1 / 2) := by
    intro x _ y _
    have e : f x - f y - ((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) (x - y) =
        ∑ i, ((bump r (a i) x - bump r (a i) y : ℝ) : ℂ) * (b i - a i) := by
      simp only [f, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_refl', id,
        Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    have k : ∀ i ∈ Finset.univ, ‖((bump r (a i) x - bump r (a i) y : ℝ) : ℂ) * (b i - a i)‖ ≤
        ‖x - y‖ / r * (r / (2 * N)) := fun i _ => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (bump_lip r0 _ _ _) (hb i).le (norm_nonneg _) (by positivity)
    refine (norm_sum_le_of_le _ k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h1 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by simp
    rw [h1, show (Fintype.card ι : ℝ) * (‖x - y‖ / r * (r / (2 * N))) =
      (Fintype.card ι / N) * (1 / 2 * ‖x - y‖) by field_simp]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one N0).mpr ?_)
    simp [N]
  have hc : Subsingleton ℂ ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ).symm : ℂ →L[ℂ] ℂ)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ).symm : ℂ →L[ℂ] ℂ)‖₊ = 1 :=
      NNReal.eq (ContinuousLinearMap.norm_id (𝕜 := ℂ) (E := ℂ))
    rw [this, inv_one]
    exact NNReal.half_lt_self one_ne_zero
  refine ⟨app.toHomeomorph f hc, fun i => ?_, ?_⟩
  · filter_upwards [closedBall_mem_nhds (a i) r0] with z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    change z + ∑ j, _ = _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_, bump_one r0 hz]
    · simp
    · rw [bump_zero r0 ?_]
      · simp
      · have h1 := hr i j hj.symm
        have h2 := norm_sub_norm_le (a i - a j) (a i - z)
        rw [sub_sub_sub_cancel_left, norm_sub_rev (a i) z] at h2
        linarith
  · have : ∀ᶠ z in cocompact ℂ, ∀ i, 2 * r ≤ ‖z - a i‖ := by
      rw [eventually_all]
      intro i
      filter_upwards [(isCompact_closedBall (a i) (2 * r)).compl_mem_cocompact] with z hz
      rw [mem_compl_iff, mem_closedBall, dist_eq_norm] at hz
      exact (not_le.mp hz).le
    filter_upwards [this] with z hz
    change z + ∑ j, _ = _
    rw [Finset.sum_eq_zero fun j _ => by rw [bump_zero r0 (hz j)]; simp, add_zero]

/-- The points move along the complex line `a + z (b - a)`; for all but finitely many `z` they stay
different, and the plane without finitely many points is connected. -/
theorem move [Finite ι] {a b : ι → ℂ} (ha : Function.Injective a) (hb : Function.Injective b) : Moves a b := by
  let g : ℂ → ι → ℂ := fun z i => a i + z * (b i - a i)
  let Bad : Set ℂ := {z | ¬ Function.Injective (g z)}
  have fin : Bad.Finite := by
    have : Bad ⊆ ⋃ s : ι × ι, {z | s.1 ≠ s.2 ∧ g z s.1 = g z s.2} := by
      intro z hz
      obtain ⟨i, j, h, ne⟩ : ∃ i j, g z i = g z j ∧ i ≠ j := by
        simpa [Bad, Function.Injective] using hz
      exact mem_iUnion.mpr ⟨(i, j), ne, h⟩
    refine (finite_iUnion fun s => ?_).subset this
    refine Subsingleton.finite ?_
    rintro z ⟨ne, hz⟩ w ⟨-, hw⟩
    have k : (z - w) * ((b s.1 - a s.1) - (b s.2 - a s.2)) = 0 := by
      simp only [g] at hz hw; linear_combination hz - hw
    rcases mul_eq_zero.mp k with h | h
    · exact sub_eq_zero.mp h
    · refine absurd (ha ?_) ne
      simp only [g] at hz
      linear_combination hz - z * h
  have conn : IsPreconnected Badᶜ := (fin.countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have := conn.induction₂ (fun z w => Moves (g z) (g w)) (fun z hz => ?_)
    (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm) (x := 0) (y := 1) ?_ ?_
  · convert this using 1 <;> ext i <;> simp [g]
  · obtain ⟨ε, hε, h⟩ := small (not_not.mp hz : Function.Injective (g z))
    have c (i) : ∀ᶠ w in 𝓝 z, ‖g w i - g z i‖ < ε := by
      have : Continuous fun w => ‖g w i - g z i‖ := by fun_prop
      have t := this.tendsto z
      simp only [sub_self, norm_zero] at t
      exact t.eventually (gt_mem_nhds hε)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_all.mpr c)] with w hw
    exact h _ hw
  · exact not_not.mpr (by convert ha using 1; ext i; simp [g])
  · exact not_not.mpr (by convert hb using 1; ext i; simp [g])

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitzMove
