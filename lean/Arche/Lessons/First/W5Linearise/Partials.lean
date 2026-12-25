import Arche.Lessons.Derivatives.MeanValue

/-!
# Continuous partial derivatives suffice

`ℝⁿ` is `Fin n → ℝ` with the maximum norm. The proof goes from `a` to `a + h` along the edges of
a box, with the mean value inequality (`ana.deriv.mean-inequality`) on each edge. Mathlib's
theorems on continuous partial derivatives are not used.
-/

open Set Filter Topology

namespace Arche.Lessons.First.W5Linearise.Partials

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The standard basis vector `eᵢ`. -/
abbrev e (i : Fin n) : Fin n → ℝ := Pi.single i 1

/-- The partial derivative `∂ᵢf(x)` exists and is `w`: the limit of `(f(x + t eᵢ) - f(x)) / t`. -/
def HasPartialAt (f : (Fin n → ℝ) → W) (i : Fin n) (x : Fin n → ℝ) (w : W) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • e i) - f x)) (𝓝[≠] 0) (𝓝 w)

theorem HasPartialAt.unique {f : (Fin n → ℝ) → W} {i : Fin n} {x : Fin n → ℝ} {w w' : W}
    (h : HasPartialAt f i x w) (h' : HasPartialAt f i x w') : w = w' :=
  tendsto_nhds_unique h h'

/-- A partial derivative at `b + s eᵢ` is a derivative of `s ↦ f(b + s eᵢ)`. -/
theorem hasPartialAt_iff {f : (Fin n → ℝ) → W} {i : Fin n} {b : Fin n → ℝ} {s : ℝ} {w : W} :
    HasPartialAt f i (b + s • e i) w ↔ HasDerivAt (fun r : ℝ => f (b + r • e i)) w s := by
  rw [hasDerivAt_iff_tendsto_slope_zero, HasPartialAt]
  simp only [add_smul, add_assoc]

/-- The linear map `h ↦ ∑ hᵢ wᵢ`. -/
noncomputable def lin (w : Fin n → W) : (Fin n → ℝ) →L[ℝ] W :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight (w i)

theorem lin_apply (w : Fin n → W) (h : Fin n → ℝ) : lin w h = ∑ i, h i • w i := by
  simp [lin, sum_apply]

/-- The map `h ↦ ∑ hᵢ wᵢ` is bounded by `∑ ‖wᵢ‖`. -/
theorem norm_lin_apply_le (w : Fin n → W) (h : Fin n → ℝ) : ‖lin w h‖ ≤ (∑ i, ‖w i‖) * ‖h‖ := by
  rw [lin_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) (norm_nonneg _)

theorem norm_lin_sub_le (w w' : Fin n → W) : ‖lin w - lin w'‖ ≤ ∑ i, ‖w i - w' i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  intro h
  have := norm_lin_apply_le (fun i => w i - w' i) h
  simpa only [lin_apply, sub_apply, smul_sub, Finset.sum_sub_distrib] using this

/-! ## The corners -/

/-- The corner `aₖ` of the box: the first `k` coordinates have been changed. -/
def corner (a h : Fin n → ℝ) (k : ℕ) : Fin n → ℝ := fun j => if (j : ℕ) < k then a j + h j else a j

theorem corner_zero (a h : Fin n → ℝ) : corner a h 0 = a := by
  funext j; simp [corner]

theorem corner_last (a h : Fin n → ℝ) : corner a h n = a + h := by
  funext j; simp [corner]

theorem corner_succ (a h : Fin n → ℝ) (i : Fin n) :
    corner a h (i + 1) = corner a h i + h i • e i := by
  funext j
  rcases lt_trichotomy (j : ℕ) i with l | l | l
  · have : j ≠ i := fun q => by simp [q] at l
    simp [corner, l, this, l.trans (Nat.lt_succ_self _)]
  · obtain rfl := Fin.ext l
    simp [corner]
  · have : j ≠ i := fun q => by simp [q] at l
    simp [corner, this, not_lt.mpr l.le, not_lt.mpr (Nat.succ_le_of_lt l)]

/-- For `s` between `0` and `hᵢ` the point `aᵢ₋₁ + s eᵢ` is no farther from `a` than `‖h‖`. -/
theorem edge_near (a h : Fin n → ℝ) (i : Fin n) {s : ℝ} (hs : |s| ≤ |h i|) :
    ‖corner a h i + s • e i - a‖ ≤ ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr fun j => ?_
  have hj := norm_le_pi_norm h j
  rcases lt_trichotomy (j : ℕ) i with l | l | l
  · have : j ≠ i := fun q => by simp [q] at l
    simpa [corner, l, this] using hj
  · obtain rfl := Fin.ext l
    rw [Real.norm_eq_abs] at hj
    simpa [corner] using hs.trans hj
  · have : j ≠ i := fun q => by simp [q] at l
    simp [corner, this, not_lt.mpr l.le]

/-! ## Step 1: along the edges -/

/-- The mean value inequality for `u(s) = f(b + s eᵢ) - s w` between `0` and `t`. -/
theorem edge {f : (Fin n → ℝ) → W} {i : Fin n} {b : Fin n → ℝ} {t ε : ℝ} {w : W} {q : ℝ → W}
    (hq : ∀ s, |s| ≤ |t| → HasPartialAt f i (b + s • e i) (q s))
    (hw : ∀ s, |s| ≤ |t| → ‖q s - w‖ ≤ ε) :
    ‖f (b + t • e i) - f b - t • w‖ ≤ ε * |t| := by
  let u : ℝ → W := fun s => f (b + s • e i) - s • w
  have du (s : ℝ) (hs : |s| ≤ |t|) : HasDerivAt u (q s - w) s := by
    have h2 : HasDerivAt (fun s : ℝ => s • w) w s := by
      simpa using (hasDerivAt_id s).smul_const w
    exact (hasPartialAt_iff.mp (hq s hs)).sub h2
  have bd (s : ℝ) (hs : |s| ≤ |t|) : ‖deriv u s‖ ≤ ε := by rw [(du s hs).deriv]; exact hw s hs
  have key : u t - u 0 = f (b + t • e i) - f b - t • w := by simp [u]; abel
  rw [← key]
  rcases le_total 0 t with ht | ht
  · have small (s : ℝ) (hs : s ∈ Icc 0 t) : |s| ≤ |t| := by
      rw [abs_of_nonneg hs.1, abs_of_nonneg ht]; exact hs.2
    have := Derivatives.MeanValue.bound ht
      (fun s hs => (du s (small s hs)).continuousAt.continuousWithinAt)
      (fun s hs => (du s (small s (Ioo_subset_Icc_self hs))).differentiableAt)
      (fun s hs => bd s (small s (Ioo_subset_Icc_self hs)))
    rw [abs_of_nonneg ht]
    rwa [sub_zero] at this
  · have small (s : ℝ) (hs : s ∈ Icc t 0) : |s| ≤ |t| := by
      rw [abs_of_nonpos hs.2, abs_of_nonpos ht]; exact neg_le_neg hs.1
    have := Derivatives.MeanValue.bound ht
      (fun s hs => (du s (small s hs)).continuousAt.continuousWithinAt)
      (fun s hs => (du s (small s (Ioo_subset_Icc_self hs))).differentiableAt)
      (fun s hs => bd s (small s (Ioo_subset_Icc_self hs)))
    rw [abs_of_nonpos ht]
    rwa [zero_sub, norm_sub_rev] at this

/-! ## Step 2: part (a) -/

/-- Adding the estimates for the `n` edges. -/
theorem box {f : (Fin n → ℝ) → W} {p : Fin n → (Fin n → ℝ) → W} {a h : Fin n → ℝ} {δ ε : ℝ}
    (hp : ∀ x, ‖x - a‖ < δ → ∀ i, HasPartialAt f i x (p i x) ∧ ‖p i x - p i a‖ ≤ ε)
    (hh : ‖h‖ < δ) :
    ‖f (a + h) - f a - lin (fun i => p i a) h‖ ≤ ε * ∑ i, |h i| := by
  have step1 (i : Fin n) :
      ‖f (corner a h (i + 1)) - f (corner a h i) - h i • p i a‖ ≤ ε * |h i| := by
    rw [corner_succ]
    exact edge (q := fun s => p i (corner a h i + s • e i))
      (fun s hs => (hp _ ((edge_near a h i hs).trans_lt hh) i).1)
      (fun s hs => (hp _ ((edge_near a h i hs).trans_lt hh) i).2)
  have tele : ∑ i : Fin n, (f (corner a h (i + 1)) - f (corner a h i)) = f (a + h) - f a := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (corner a h (k + 1)) - f (corner a h k)) n,
      Finset.sum_range_sub (fun k => f (corner a h k)), corner_last, corner_zero]
  rw [lin_apply, ← tele, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact norm_sum_le_of_le _ fun i _ => step1 i

/-- Part (a), with the derivative `h ↦ ∑ hᵢ ∂ᵢf(a)`. -/
theorem part_a {U : Set (Fin n → ℝ)} (hU : IsOpen U) {f : (Fin n → ℝ) → W}
    {p : Fin n → (Fin n → ℝ) → W} (hp : ∀ x ∈ U, ∀ i, HasPartialAt f i x (p i x))
    {a : Fin n → ℝ} (ha : a ∈ U) (hc : ∀ i, ContinuousWithinAt (p i) U a) :
    HasFDerivAt f (lin fun i => p i a) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc0
  -- The prose ends with `nε`; so start with `ε = c / (n + 1)`.
  have hn : (0 : ℝ) < n + 1 := by positivity
  have he : 0 < c / (n + 1) := div_pos hc0 hn
  have near : ∀ᶠ x in 𝓝 a, x ∈ U ∧ ∀ i, ‖p i x - p i a‖ ≤ c / (n + 1) := by
    refine (hU.eventually_mem ha).and (eventually_all.mpr fun i => ?_)
    have h1 := ((hc i).continuousAt (hU.mem_nhds ha)).eventually (Metric.ball_mem_nhds _ he)
    exact h1.mono fun x hx => (mem_ball_iff_norm.mp hx).le
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.mp near
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) d0] with h hh
  rw [mem_ball_zero_iff] at hh
  have hx (x : Fin n → ℝ) (h : ‖x - a‖ < δ) := hδ (by rwa [dist_eq_norm] : dist x a < δ)
  have est := box (fun x h i => ⟨hp x (hx x h).1 i, (hx x h).2 i⟩) hh
  have sum : ∑ i, |h i| ≤ n * ‖h‖ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => |h i|) ‖h‖
      fun i _ => norm_le_pi_norm h i
  calc _ ≤ c / (n + 1) * ∑ i, |h i| := est
    _ ≤ c / (n + 1) * ((n + 1) * ‖h‖) := by
      refine mul_le_mul_of_nonneg_left (sum.trans ?_) he.le
      nlinarith [norm_nonneg h]
    _ = c * ‖h‖ := by field_simp

/-! ## Step 3: part (b) -/

/-- The derivative along `eᵢ` is the partial derivative, `∂ᵢf(x) = Df(x)eᵢ`. -/
theorem partial_of_derivative {f : (Fin n → ℝ) → W} {D : (Fin n → ℝ) →L[ℝ] W} {x : Fin n → ℝ}
    (h : HasFDerivAt f D x) (i : Fin n) : HasPartialAt f i x (D (e i)) := by
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • e i)) (D (e i)) 0 := h.hasLineDerivAt (e i)
  simpa using hasPartialAt_iff.mpr h1

theorem norm_e (i : Fin n) : ‖e i‖ = 1 := by simp [e, Pi.norm_single]

/-- Part (b). -/
theorem part_b {U : Set (Fin n → ℝ)} (hU : IsOpen U) (f : (Fin n → ℝ) → W) :
    (∃ D : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] W, (∀ x ∈ U, HasFDerivAt f (D x) x) ∧
      ContinuousOn D U) ↔
    ∃ p : Fin n → (Fin n → ℝ) → W, (∀ x ∈ U, ∀ i, HasPartialAt f i x (p i x)) ∧
      ∀ i, ContinuousOn (p i) U := by
  constructor
  · rintro ⟨D, hD, cD⟩
    refine ⟨fun i x => D x (e i), fun x hx i => partial_of_derivative (hD x hx) i, ?_⟩
    intro i y hy
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun x => ?_) (tendsto_iff_norm_sub_tendsto_zero.mp (cD y hy)))
    simpa only [sub_apply, norm_e, mul_one] using (D x - D y).le_opNorm (e i)
  · rintro ⟨p, hp, cp⟩
    refine ⟨fun x => lin fun i => p i x, fun x hx => part_a hU hp hx fun i => cp i x hx, ?_⟩
    intro y hy
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun x => norm_lin_sub_le (fun i => p i x) fun i => p i y) ?_)
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_norm_sub_tendsto_zero.mp (cp i y hy)

/-- ana.linearise.partials.proof. Parts (a) and (b) for a map on an open subset `U` of `ℝⁿ`. -/
theorem partials {U : Set (Fin n → ℝ)} (hU : IsOpen U) (f : (Fin n → ℝ) → W) :
    (∀ p : Fin n → (Fin n → ℝ) → W, (∀ x ∈ U, ∀ i, HasPartialAt f i x (p i x)) →
      ∀ a ∈ U, (∀ i, ContinuousWithinAt (p i) U a) →
        ∃ D : (Fin n → ℝ) →L[ℝ] W, HasFDerivAt f D a ∧ ∀ h, D h = ∑ i, h i • p i a) ∧
    ((∃ D : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] W, (∀ x ∈ U, HasFDerivAt f (D x) x) ∧
        ContinuousOn D U) ↔
      ∃ p : Fin n → (Fin n → ℝ) → W, (∀ x ∈ U, ∀ i, HasPartialAt f i x (p i x)) ∧
        ∀ i, ContinuousOn (p i) U) :=
  ⟨fun _ hp _ ha hc => ⟨_, part_a hU hp ha hc, lin_apply _⟩, part_b hU f⟩

end Arche.Lessons.First.W5Linearise.Partials
