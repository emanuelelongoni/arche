import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Known
open Set Filter Topology
open scoped ContDiff
noncomputable section

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]

def Stable (S : ℝ → X →L[𝕜] X) (T : ℝ) :=
  ∃ K : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ Ioc (0:ℝ) δ, ∀ n : ℕ, n*k ≤ T → ‖S k ^ n‖ ≤ K

def Converges (S E : ℝ → X →L[𝕜] X) (T : ℝ) (x : X) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ Ioc (0:ℝ) δ, ∀ n : ℕ, n*k ≤ T →
    ‖(S k ^ n) x - E (n*k) x‖ < ε

-- The necessary direction does not require consistency.
lemma failure (S E : ℝ → X →L[𝕜] X) (T : ℝ)
    (he : ∀ x, ContinuousOn (fun t => E t x) (Icc 0 T)) (hs : ¬ Stable S T) :
    ∃ x, ¬ Converges S E T x := by
  unfold Stable at hs
  push Not at hs
  have h (i : ℕ) := hs (i : ℝ) (1/(i+1)) (by positivity)
  choose k hk n hn hg using h
  let A (i : ℕ) := S (k i) ^ n i
  by_contra! hc
  have hb (x : X) : ∃ C, ∀ i, ‖A i x‖ ≤ C := by
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (he x).norm
    obtain ⟨δ,hδ,hx⟩ := hc x 1 zero_lt_one
    have ht : ∀ᶠ i : ℕ in atTop, 1/((i:ℝ)+1) < δ :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
    have ht' : ∀ᶠ i in atTop, ‖A i x‖ ≤ 1+M := by
      filter_upwards [ht] with i hi
      have h1 := hx (k i) ⟨(hk i).1, (hk i).2.trans hi.le⟩ (n i) (hn i)
      have h2 : ‖E (n i * k i) x‖ ≤ M := hM ⟨_,⟨mul_nonneg (Nat.cast_nonneg _) (hk i).1.le, hn i⟩,rfl⟩
      exact (norm_le_norm_sub_add _ _).trans (add_le_add h1.le h2)
    obtain ⟨C,hC⟩ := (isBoundedUnder_of_eventually_le ht').bddAbove_range
    exact ⟨C,fun i => hC (mem_range_self i)⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := A) hb
  obtain ⟨i,hi⟩ := exists_nat_gt C
  exact hi.not_ge ((hg i).le.trans (hC i))

-- A separate counterexample on C[0,1] for the stationary law E(t) = id.
-- The scheme is eventually exact on the dense set of starts flat near zero.
abbrev B := C(unitInterval, ℝ)

def point (k : ℝ) : unitInterval := ⟨max 0 (min k 1), by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩

def bad (k : ℝ) : B →L[ℝ] B :=
  ContinuousLinearMap.id ℝ B + (ContinuousMap.evalCLM ℝ (point k) -
    ContinuousMap.evalCLM ℝ (0 : unitInterval) : B →L[ℝ] ℝ).smulRight ((1 / k^2) • (1 : B))

def stationary (_ : ℝ) := ContinuousLinearMap.id ℝ B

def start : B := ⟨fun x => x.val, continuous_subtypeVal⟩

lemma exactDense : Dense {x : B | ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ Ioc (0:ℝ) δ, bad k x = x} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hδ,hx⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous x.continuous) ε hε
  let a : unitInterval := ⟨min (δ/2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have ha : 0 < a.val := lt_min (by positivity) zero_lt_one
  let y : B := ⟨fun t => x (max a t), by fun_prop⟩
  refine ⟨y, ⟨a.val, ha, ?_⟩, (ContinuousMap.dist_lt_iff hε).mpr ?_⟩
  · intro k hk
    have hp : point k ≤ a := max_le ha.le ((min_le_left _ _).trans hk.2)
    have he : y (point k) = y 0 := by
      change x (max a (point k)) = x (max a 0)
      rw [max_eq_left hp, max_eq_left (show (0 : unitInterval) ≤ a from ha.le)]
    simp [bad,he]
  · intro t
    apply hx (a := t) (b := max a t)
    rcases le_total a t with h|h
    · rwa [max_eq_right h, dist_self]
    rw [max_eq_left h, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (show t.val ≤ a.val from h))]
    have : a.val ≤ δ/2 := min_le_left _ _
    linarith [t.property.1]

lemma blow (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) : bad k start 0 = 1/k := by
  have hp : (point k).val = k := by simp [point, min_eq_left hk.2, max_eq_right hk.1.le]
  simp [bad, start, hp]
  field_simp [hk.1.ne']

lemma unstable : ¬ Stable bad 1 := by
  rintro ⟨K,δ,hδ,h⟩
  obtain ⟨k,hk,hk'⟩ := exists_between (show 0 < min δ (min 1 (1/(|K*‖start‖|+1))) by positivity)
  obtain ⟨hd,h1,hsmall⟩ := (show k < δ ∧ k < 1 ∧ k < 1/(|K*‖start‖|+1) by
    simpa [lt_min_iff] using hk')
  have hbound := h k ⟨hk, hd.le⟩ 1 (by simpa using h1.le)
  rw [pow_one] at hbound
  have ht := ((bad k start).norm_coe_le_norm 0).trans
    (((bad k).le_opNorm start).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)))
  rw [blow k ⟨hk,h1.le⟩, Real.norm_eq_abs, abs_of_pos (by positivity)] at ht
  have hu : |K*‖start‖|+1 < 1/k :=
    (lt_div_iff₀ hk).mpr (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hsmall)
  linarith [le_abs_self (K*‖start‖)]

lemma notSmoothSuccess : ¬ Converges bad stationary 1 start := by
  intro h
  obtain ⟨δ,hδ,hx⟩ := h 1 zero_lt_one
  obtain ⟨k,hk,ht⟩ := exists_between (show 0 < min δ 1 by positivity)
  obtain ⟨hd,h1⟩ := lt_min_iff.mp ht
  have he := hx k ⟨hk,hd.le⟩ 1 (by simpa using h1.le)
  rw [pow_one] at he
  have hu := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm _ 0) he
  rw [sub_apply, blow k ⟨hk,h1.le⟩] at hu
  change ‖1/k - (0:ℝ)‖ < 1 at hu
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_iff₀ hk] at hu
  linarith

theorem certificate (S E : ℝ → X →L[𝕜] X) (T : ℝ)
    (he : ∀ x, ContinuousOn (fun t => E t x) (Icc 0 T)) (hs : ¬ Stable S T) :
    (∃ x, ¬ Converges S E T x) ∧ Converges S E T 0 ∧
    (Dense {x : B | ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ Ioc (0:ℝ) δ, bad k x = x} ∧
      ¬ Stable bad 1 ∧ (∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ t : unitInterval, start t = f t) ∧
      ¬ Converges bad stationary 1 start) := by
  refine ⟨failure S E T he hs, ?_, exactDense, unstable, ⟨id, contDiff_id, fun _ => rfl⟩,
    notSmoothSuccess⟩
  intro ε hε
  exact ⟨1,zero_lt_one,fun _ _ _ _ => by simpa⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Known
