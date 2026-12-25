import Arche.Developments.FogOnTheMountain.Claim1
import Arche.Lessons.First.W5Linearise.Partials

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.ana.linearise.partials.fog-on-the-mountain`, stated in the
problem "How much may one forget?".

`ℝⁿ` is `Fin n → ℝ`, with the partial derivatives and the corners of a box of the certificate of
`ana.linearise.partials`. The way begins with the edge of the exceptional coordinate.
-/

namespace Arche.Developments.FogOnTheMountain.Claim6

open Filter Topology
open Arche.Lessons.First.W5Linearise

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- What the existence of one slope says: the error along the line is small in comparison with the
step. -/
theorem first_edge {g : ℝ → W} {p : W} (h : HasDerivAt g p 0) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ‖g t - g 0 - t • p‖ ≤ ε * |t| := by
  have := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp h)) he
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.mp this
  exact ⟨δ, d0, fun t ht => by simpa using hδ (y := t) (by simpa using ht)⟩

/-- Part 1, in the plane. -/
theorem plane {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f py : ℝ × ℝ → W}
    (hy : ∀ x y, (x, y) ∈ U → HasPartialY f x y (py (x, y))) {a b : ℝ} (hab : (a, b) ∈ U)
    (cy : ContinuousWithinAt py U (a, b)) {p : W} (hx : HasPartialX f a b p) :
    HasFDerivAt f (lin p (py (a, b))) (a, b) := by
  refine hasFDerivAt_of_edges fun ε he => ?_
  have near : ∀ᶠ v in 𝓝 (a, b), v ∈ U ∧ ‖py v - py (a, b)‖ ≤ ε :=
    (hU.eventually_mem hab).and
      (((cy.continuousAt (hU.mem_nhds hab)).eventually (Metric.ball_mem_nhds _ he)).mono
        fun v hv => (mem_ball_iff_norm.mp hv).le)
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.mp near
  have hx' : HasDerivAt (fun s => f (a + s, b)) p 0 :=
    HasDerivAt.comp_const_add a 0 (by simpa using hasPartialX_iff.mp hx)
  obtain ⟨δ', d0', hδ'⟩ := first_edge hx' he
  refine ⟨min δ δ', lt_min d0 d0', fun h k hh hk => ⟨?_, ?_⟩⟩
  · have at_ (s : ℝ) (hs : |s| ≤ |k|) := @hδ (a + h, b + s) (by
      rw [dist_eq_norm, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
      exact max_lt (hh.trans_le (min_le_left _ _)) (hs.trans_lt (hk.trans_le (min_le_left _ _))))
    have := edge (g := fun s => f (a + h, b + s)) (q := fun s => py (a + h, b + s))
      (w := py (a, b)) (t := k) (ε := ε)
      (fun s hs => (hasPartialY_iff.mp (hy _ _ (at_ s hs).1)).comp_const_add b s)
      (fun s hs => (at_ s hs).2)
    simpa using this
  · simpa using hδ' h (hh.trans_le (min_le_right _ _))

/-- Part 2, in `ℝⁿ`: `j` is the exceptional coordinate. -/
theorem space {n : ℕ} (j : Fin n) {f : (Fin n → ℝ) → W} {p : Fin n → (Fin n → ℝ) → W}
    {a : Fin n → ℝ} (hp : ∀ i ≠ j, ∀ᶠ x in 𝓝 a, Partials.HasPartialAt f i x (p i x))
    (hc : ∀ i ≠ j, ContinuousAt (p i) a) (hj : Partials.HasPartialAt f j a (p j a)) :
    HasFDerivAt f (Partials.lin fun i => p i a) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc0
  have hn : (0 : ℝ) < n + 1 := by positivity
  set ε := c / (n + 1) with hε
  have he : 0 < ε := div_pos hc0 hn
  have near : ∀ᶠ x in 𝓝 a, ∀ i, i ≠ j →
      Partials.HasPartialAt f i x (p i x) ∧ ‖p i x - p i a‖ ≤ ε := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = j
    · exact .of_forall fun _ q => absurd hi q
    · have h1 := (hc i hi).eventually (Metric.ball_mem_nhds _ he)
      filter_upwards [hp i hi, h1] with x h2 h3 _
      exact ⟨h2, (mem_ball_iff_norm.mp h3).le⟩
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.mp near
  have hj' : HasDerivAt (fun t : ℝ => f (a + t • Partials.e j)) (p j a) 0 :=
    Partials.hasPartialAt_iff.mp (by simpa using hj)
  obtain ⟨δ', d0', hδ'⟩ := first_edge hj' he
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) (lt_min (half_pos d0) d0')] with h hh
  rw [mem_ball_zero_iff, lt_min_iff] at hh
  -- the first edge leads to `a'`, and `h'` is the rest of the step
  set a' := a + h j • Partials.e j with ha'
  set h' := h - h j • Partials.e j with hh'
  have h'j : h' j = 0 := by simp [hh']
  have h'i (i : Fin n) (hi : i ≠ j) : h' i = h i := by simp [hh', hi]
  have n1 : ‖h'‖ ≤ ‖h‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr fun i => by
    by_cases hi : i = j
    · rw [hi, h'j, norm_zero]; exact norm_nonneg h
    · rw [h'i i hi]; exact norm_le_pi_norm h i
  have n2 : ‖a' - a‖ ≤ ‖h‖ := by
    rw [ha', add_sub_cancel_left, norm_smul, Partials.norm_e, mul_one]
    exact norm_le_pi_norm h j
  have first : ‖f a' - f a - h j • p j a‖ ≤ ε * |h j| := by
    simpa using hδ' (h j) ((norm_le_pi_norm h j).trans_lt hh.2)
  have step (i : Fin n) : ‖f (Partials.corner a' h' (i + 1)) - f (Partials.corner a' h' i) -
      h' i • p i a‖ ≤ ε * |h' i| := by
    rw [Partials.corner_succ]
    by_cases hi : i = j
    · rw [hi, h'j]; simp
    · have at_ (s : ℝ) (hs : |s| ≤ |h' i|) :
          dist (Partials.corner a' h' i + s • Partials.e i) a < δ := by
        have := Partials.edge_near a' h' i hs
        rw [dist_eq_norm, ← sub_add_sub_cancel _ a' a]
        exact (norm_add_le _ _).trans_lt (by linarith [hh.1])
      exact Partials.edge (q := fun s => p i (Partials.corner a' h' i + s • Partials.e i))
        (fun s hs => (hδ (at_ s hs) i hi).1) (fun s hs => (hδ (at_ s hs) i hi).2)
  have tele : ∑ i : Fin n, (f (Partials.corner a' h' (i + 1)) - f (Partials.corner a' h' i)) =
      f (a + h) - f a' := by
    rw [Fin.sum_univ_eq_sum_range
        (fun k => f (Partials.corner a' h' (k + 1)) - f (Partials.corner a' h' k)) n,
      Finset.sum_range_sub (fun k => f (Partials.corner a' h' k)), Partials.corner_last,
      Partials.corner_zero]
    congr 2
    rw [ha', hh']; abel
  have rest : ‖f (a + h) - f a' - ∑ i, h' i • p i a‖ ≤ ε * ∑ i, |h' i| := by
    rw [← tele, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact norm_sum_le_of_le _ fun i _ => step i
  have split : ∑ i, h i • p i a = h j • p j a + ∑ i, h' i • p i a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i => h' i • p i a) (Finset.mem_univ j), h'j, zero_smul,
      zero_add]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [h'i i (Finset.ne_of_mem_erase hi)]
  have sum : ∑ i, |h' i| ≤ n * ‖h‖ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => |h' i|) ‖h‖
      fun i _ => (norm_le_pi_norm h' i).trans n1
  have e : f (a + h) - f a - Partials.lin (fun i => p i a) h =
      (f (a + h) - f a' - ∑ i, h' i • p i a) + (f a' - f a - h j • p j a) := by
    rw [Partials.lin_apply, split]; abel
  have hhj : |h j| ≤ ‖h‖ := norm_le_pi_norm h j
  calc _ ≤ ε * ∑ i, |h' i| + ε * |h j| := by
        rw [e]; exact (norm_add_le _ _).trans (add_le_add rest first)
    _ ≤ ε * (n * ‖h‖) + ε * ‖h‖ := by gcongr
    _ = c * ‖h‖ := by rw [hε]; field_simp

/-- The claim `m6`, for values in any real normed space. -/
theorem certificate (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    -- in the plane: `∂ᵧf` exists on `U` and is continuous at `(a, b)`, and `∂ₓf(a, b)` exists
    (∀ (U : Set (ℝ × ℝ)) (f py : ℝ × ℝ → W) (a b : ℝ) (p : W), IsOpen U → (a, b) ∈ U →
      (∀ x y, (x, y) ∈ U → HasPartialY f x y (py (x, y))) →
      ContinuousWithinAt py U (a, b) → HasPartialX f a b p →
      ∃ D : ℝ × ℝ →L[ℝ] W, HasFDerivAt f D (a, b) ∧
        ∀ h k : ℝ, D (h, k) = h • p + k • py (a, b)) ∧
    -- in `ℝⁿ`: all partial derivatives except the `j`-th exist near `a` and are continuous at `a`,
    -- and the `j`-th exists at `a`
    (∀ (n : ℕ) (j : Fin n) (f : (Fin n → ℝ) → W) (p : Fin n → (Fin n → ℝ) → W) (a : Fin n → ℝ),
      (∀ i ≠ j, (∀ᶠ x in 𝓝 a, Partials.HasPartialAt f i x (p i x)) ∧ ContinuousAt (p i) a) →
      Partials.HasPartialAt f j a (p j a) →
      ∃ D : (Fin n → ℝ) →L[ℝ] W, HasFDerivAt f D a ∧ ∀ h, D h = ∑ i, h i • p i a) ∧
    -- without the continuity of `∂ᵧf` this fails: the ground around the tent
    ((∀ a b, (∃ p, HasPartialX ground a b p) ∧ ∃ q, HasPartialY ground a b q) ∧
      ¬ ContinuousAt ground (0, 0) ∧ ¬ DifferentiableAt ℝ ground (0, 0)) :=
  ⟨fun _ _ _ _ _ _ hU hab hy cy hx => ⟨_, plane hU hy hab cy hx, lin_apply _ _⟩,
    fun _ j _ _ _ hp hj =>
      ⟨_, space j (fun i hi => (hp i hi).1) (fun i hi => (hp i hi).2) hj, Partials.lin_apply _⟩,
    Claim1.partials_exist, Claim1.not_continuousAt,
    fun h => Claim1.not_continuousAt h.continuousAt⟩

end Arche.Developments.FogOnTheMountain.Claim6
