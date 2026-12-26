import Arche.Lessons.Ergodic.InvariantMean

open Filter Topology Finset MeasureTheory
noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.ArcsUniformly
open Arche.Lessons.Ergodic.InvariantMean

/-- The circle `ℝ/ℤ`. -/
abbrev S := AddCircle (1 : ℝ)

/-- `J` is an arc of length `ℓ`: it consists of the points of an interval `(a, a+ℓ)` with
`0 ≤ ℓ ≤ 1`, and perhaps of one or both of the ends. -/
def IsArc (J : Set S) (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ℓ ≤ 1 ∧ ∃ a : ℝ, (fun t : ℝ => (t : S)) '' Set.Ioo a (a+ℓ) ⊆ J ∧
    J ⊆ (fun t : ℝ => (t : S)) '' Set.Icc a (a+ℓ)

open Classical in
/-- The share `#{k : 0 ≤ k < n, u k ∈ J} / n`. -/
def share {Y : Type*} (u : ℕ → Y) (J : Set Y) (n : ℕ) : ℝ :=
  (((range n).filter fun k => u k ∈ J).card : ℝ) / n

/-- Two numbers of `[0,1)` with the same class are equal. -/
lemma coe_inj {s t : ℝ} (hs : s ∈ Set.Ico (0:ℝ) 1) (ht : t ∈ Set.Ico (0:ℝ) 1)
    (h : (s:S) = (t:S)) : s = t :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0) (by simpa using hs)
    (by simpa using ht)).mp h

/-! ### The functions `g₁ ≤ 1_J ≤ g₂` -/

/-- The trapezoid: `0` at a distance `≥ r` from `p`, `1` at a distance `≤ r-δ`, and a straight
line of slope `1/δ` between them. -/
def trap (p : S) (r δ : ℝ) : C(S,ℝ) := ⟨fun x => max 0 (min 1 ((r - ‖x-p‖)/δ)), by fun_prop⟩

lemma trap_apply (p : S) (r δ : ℝ) (x : S) :
    trap p r δ x = max 0 (min 1 ((r - ‖x-p‖)/δ)) := rfl
lemma trap_nonneg (p r δ x) : 0 ≤ trap p r δ x := by rw [trap_apply]; exact le_max_left _ _
lemma trap_le_one (p r δ x) : trap p r δ x ≤ 1 := by
  rw [trap_apply]; exact max_le zero_le_one (min_le_left _ _)
lemma trap_zero {p : S} {r δ : ℝ} (hδ : 0 < δ) {x : S} (h : r ≤ ‖x-p‖) : trap p r δ x = 0 := by
  rw [trap_apply]
  exact max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
lemma trap_one {p : S} {r δ : ℝ} (hδ : 0 < δ) {x : S} (h : ‖x-p‖ ≤ r-δ) : trap p r δ x = 1 := by
  have : 1 ≤ (r - ‖x-p‖)/δ := by rw [le_div_iff₀ hδ]; linarith
  rw [trap_apply, min_eq_left this]; norm_num

lemma ball (p : S) {r : ℝ} (hr : 0 ≤ r) :
    AddCircle.haarAddCircle.real (Metric.closedBall p r) = min 1 (2*r) := by
  have h := AddCircle.volume_closedBall (T := 1) (x := p) r
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h
  simp only [ENNReal.ofReal_one, one_smul] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by positivity)]

lemma integrable (f : C(S,ℝ)) : Integrable f AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma trap_upper (p : S) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) : haar (trap p r δ) ≤ 2*r := by
  have m : MeasurableSet (Metric.closedBall p r) := Metric.isClosed_closedBall.measurableSet
  have : haar (trap p r δ) ≤ ∫ x, (Metric.closedBall p r).indicator (fun _ => (1:ℝ)) x
      ∂AddCircle.haarAddCircle := by
    refine integral_mono (integrable _) ((integrable_const _).indicator m) fun x => ?_
    by_cases h : x ∈ Metric.closedBall p r
    · rw [Set.indicator_of_mem h]; exact trap_le_one _ _ _ _
    · rw [Set.indicator_of_notMem h]
      rw [mem_closedBall_iff_norm, not_le] at h
      exact (trap_zero hδ h.le).le
  rw [integral_indicator_const _ m, ball p hr, smul_eq_mul, mul_one] at this
  exact this.trans (min_le_right _ _)

lemma trap_lower (p : S) {r δ : ℝ} (hr : 2*r ≤ 1) (hδ : 0 < δ) :
    2*r - 2*δ ≤ haar (trap p r δ) := by
  by_cases h0 : r-δ < 0
  · exact le_trans (by linarith) (integral_nonneg fun x => trap_nonneg p r δ x)
  push Not at h0
  have m : MeasurableSet (Metric.closedBall p (r-δ)) := Metric.isClosed_closedBall.measurableSet
  have : ∫ x, (Metric.closedBall p (r-δ)).indicator (fun _ => (1:ℝ)) x
      ∂AddCircle.haarAddCircle ≤ haar (trap p r δ) := by
    refine integral_mono ((integrable_const _).indicator m) (integrable _) fun x => ?_
    by_cases h : x ∈ Metric.closedBall p (r-δ)
    · rw [Set.indicator_of_mem h]
      exact (trap_one hδ (mem_closedBall_iff_norm.mp h)).ge
    · rw [Set.indicator_of_notMem h]; exact trap_nonneg _ _ _ _
  rw [integral_indicator_const _ m, ball p h0, smul_eq_mul, mul_one,
    min_eq_right (by linarith)] at this
  linarith

/-- Continuous `0 ≤ g₁ ≤ 1_J ≤ g₂ ≤ 1` with integrals as close to `|J|` as one likes. -/
lemma between {J : Set S} {ℓ : ℝ} (hJ : IsArc J ℓ) {η : ℝ} (hη : 0 < η) :
    ∃ g₁ g₂ : C(S,ℝ), (∀ x, 0 ≤ g₁ x) ∧ (∀ x, g₁ x ≤ J.indicator 1 x) ∧
      (∀ x, J.indicator 1 x ≤ g₂ x) ∧ (∀ x, g₂ x ≤ 1) ∧
      ℓ - η ≤ haar g₁ ∧ haar g₂ ≤ ℓ + η := by
  obtain ⟨h0,h1,a,ha,hb⟩ := hJ
  let p : S := ((a+ℓ/2 : ℝ) : S)
  have hδ : 0 < η/2 := by positivity
  refine ⟨trap p (ℓ/2) (η/2), trap p (ℓ/2+η/2) (η/2), trap_nonneg _ _ _, fun x => ?_,
    fun x => ?_, trap_le_one _ _ _, ?_, ?_⟩
  · by_cases h : x ∈ J
    · rw [Set.indicator_of_mem h]; exact trap_le_one _ _ _ _
    rw [Set.indicator_of_notMem h]
    refine (trap_zero hδ ?_).le
    by_contra! hx
    obtain ⟨t,ht,hn⟩ := QuotientAddGroup.norm_lt_iff.mp hx
    apply h
    apply ha
    rw [Real.norm_eq_abs, abs_lt] at hn
    refine ⟨t+(a+ℓ/2), ⟨by linarith [hn.1], by linarith [hn.2]⟩, ?_⟩
    change ((t+(a+ℓ/2) : ℝ) : S) = x
    rw [AddCircle.coe_add]
    exact eq_sub_iff_add_eq.mp ht
  · by_cases h : x ∈ J
    · rw [Set.indicator_of_mem h]
      refine (trap_one hδ ?_).ge
      obtain ⟨t,ht,rfl⟩ := hb h
      change ‖((t:ℝ):S) - ((a+ℓ/2 : ℝ) : S)‖ ≤ _
      rw [← AddCircle.coe_sub]
      refine (QuotientAddGroup.norm_mk_le_norm (m := t-(a+ℓ/2))).trans ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [Set.indicator_of_notMem h]; exact trap_nonneg _ _ _ _
  · have := trap_lower p (r := ℓ/2) (by linarith) hδ
    linarith
  · have := trap_upper p (r := ℓ/2+η/2) (by positivity) hδ
    linarith

/-! ### Averages and shares -/

variable {X : Type*} [MetricSpace X] [CompactSpace X]

omit [CompactSpace X] in
lemma A_apply (T : C(X,X)) (n : ℕ) (f : C(X,ℝ)) (x : X) :
    A T n f x = (∑ k ∈ range n, f (T^[k] x)) / n := by
  simp only [A, LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
    sum_apply, smul_eq_mul, div_eq_inv_mul]
  rfl

/-- Invariant means (b): if `I` is the only invariant mean, the averages of `f` converge uniformly,
and the limit is `I f`. -/
lemma uniform [Nonempty X] (T : C(X,X)) {I} (hi : Mean T I) (hu : ∀ I', Mean T I' → I' = I)
    (f : C(X,ℝ)) : TendstoUniformly (fun n x => A T n f x) (fun _ => I f) atTop := by
  obtain ⟨c,hc⟩ := (unique_iff T).mp ⟨I,hi,hu⟩ f
  have e : c = I f := by
    by_contra hne
    have hp := dist_pos.mpr hne
    obtain ⟨N,hN,hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (Metric.tendstoUniformly_iff.mp hc _ (half_pos hp))).exists
    have b := near T hi (A T N f) c _ hs
    rw [fixed T hi f hN] at b
    linarith
  exact e ▸ hc

omit [MetricSpace X] [CompactSpace X] in
lemma share_eq (u : ℕ → X) (J : Set X) (n : ℕ) :
    share u J n = (∑ k ∈ range n, J.indicator (1 : X → ℝ) (u k)) / n := by
  classical
  simp [share, Set.indicator_apply]

/-- The share lies between two averages. -/
lemma squeeze [Nonempty X] (T : C(X,X)) {I} (hi : Mean T I) (hu : ∀ I', Mean T I' → I' = I)
    {B : Set X} {ℓ ε : ℝ} (hε : 0 < ε) {f₁ f₂ : C(X,ℝ)} (h₁ : ∀ x, f₁ x ≤ B.indicator 1 x)
    (h₂ : ∀ x, B.indicator 1 x ≤ f₂ x) (i₁ : ℓ - ε/2 ≤ I f₁) (i₂ : I f₂ ≤ ℓ + ε/2) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ x : X, |share (fun k => T^[k] x) B n - ℓ| ≤ ε := by
  obtain ⟨n₀,h⟩ := eventually_atTop.mp
    (((Metric.tendstoUniformly_iff.mp (uniform T hi hu f₁)) (ε/2) (by positivity)).and
      ((Metric.tendstoUniformly_iff.mp (uniform T hi hu f₂)) (ε/2) (by positivity)))
  refine ⟨n₀+1, by omega, fun n hn x => ?_⟩
  obtain ⟨a,b⟩ := h n (by omega)
  have a := abs_lt.mp (Real.dist_eq _ _ ▸ a x)
  have b := abs_lt.mp (Real.dist_eq _ _ ▸ b x)
  rw [A_apply] at a b
  have lo : (∑ k ∈ range n, f₁ (T^[k] x)) / n ≤ share (fun k => T^[k] x) B n := by
    rw [share_eq]; gcongr; exact h₁ _
  have up : share (fun k => T^[k] x) B n ≤ (∑ k ∈ range n, f₂ (T^[k] x)) / n := by
    rw [share_eq]; gcongr; exact h₂ _
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ### The rotation -/

lemma rot_iterate (α : ℝ) (k : ℕ) (x : S) : (rot α)^[k] x = x + ((k*α : ℝ) : S) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    change x + _ + (α : S) = _
    rw [add_assoc, ← AddCircle.coe_add]
    congr 2; push_cast; ring

/-- ana.orbit-means.arcs-uniformly.proof: one `n₀` serves all starts `x`. -/
theorem arcsUniformly {α : ℝ} (hα : Irrational α) {J : Set S} {ℓ : ℝ} (hJ : IsArc J ℓ)
    {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ x : S,
      |share (fun k => x + ((k*α : ℝ) : S)) J n - ℓ| ≤ ε := by
  -- the functions with straight lines in place of the jumps
  obtain ⟨g₁,g₂,_,h₁,h₂,_,i₁,i₂⟩ := between hJ (half_pos hε)
  -- (b) and (c) of the theorem on invariant means
  obtain ⟨⟨I,hi,hu⟩,hI⟩ := rotation hα
  have e (f : C(S,ℝ)) : I f = haar f := by
    rw [hI I hi f]
    change _ = ∫ x, f x ∂AddCircle.haarAddCircle
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage 1 0 f]
    simp
  obtain ⟨n₀,hp,h⟩ := squeeze (rot α) hi hu hε h₁ h₂ (by rw [e]; exact i₁) (by rw [e]; exact i₂)
  refine ⟨n₀,hp,fun n hn x => ?_⟩
  simpa only [rot_iterate] using h n hn x

end Arche.Lessons.Next.N14Ergodic.ArcsUniformly
