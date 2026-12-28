import Arche.Lessons.Astra.AnaFractalsCurves1.Roofs
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Length
import Arche.Lessons.LebesgueMeasure.Monotone

namespace Arche.Lessons.Astra.AnaFractalsCurves1.Length
noncomputable section
open Set Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared (f periodic bounds converges ht cont twice half up down s_add zero)
open Arche.Lessons.Derivatives.Nowhere (s)
open Arche.Lessons.Astra.AnaFractalsCurves1.Shared
open MeasureTheory
open scoped ENNReal
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Length (edge polygon FiniteLength bound_all bv)
open Arche.Lessons.LebesgueMeasure.Monotone (derivativeExists)
open Finset (sum_le_sum sum_range_sub sum_mul sum_range_succ mem_range)

/-- The supremum over precisely the finite strictly ordered inscribed polygons
with both endpoints. In particular unbounded polygon lengths give +∞. -/
def length (h : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (u : ℕ → ℝ) (_ : StrictMonoOn u (Iic n)) (_ : u 0 = a) (_ : u n = b),
    ENNReal.ofReal (polygon h n u)

variable {a b r c : ℝ} {h : ℝ → ℝ}

lemma finite_of_ne_top (hf : length h a b ≠ ⊤) : FiniteLength h a b := by
  refine ⟨(length h a b).toReal, fun n u hu ha hb => ?_⟩
  have H : ENNReal.ofReal (polygon h n u) ≤ length h a b :=
    le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le ha (le_iSup_of_le hb le_rfl))))
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (H.trans_eq (ENNReal.ofReal_toReal hf).symm)

lemma segment {x y C : ℝ} (hxy : x ≤ y) (hs : |h y - h x| ≤ C * (y-x)) :
    edge h x y ≤ (y-x)*Real.sqrt (1+C^2) := by
  rw [edge, Real.sqrt_le_iff]
  have dy := sub_nonneg.mpr hxy
  refine ⟨by positivity, ?_⟩
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hs2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

lemma upper (hr : 0 < r) (hl : r < 1/2) (c a b : ℝ) :
    length (g r c) a b ≤ ENNReal.ofReal ((b-a)*Real.sqrt (1+c^2/(1-2*r)^2)) := by
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => iSup_le fun ha => iSup_le fun hb =>
    ENNReal.ofReal_le_ofReal ?_
  let C := |c|/(1-2*r)
  calc
    polygon (g r c) n u ≤
        ∑ i ∈ Finset.range n, (u (i+1)-u i)*Real.sqrt (1+C^2) := by
      refine sum_le_sum fun i hi => ?_
      have hl' : u i < u (i+1) :=
        hu (mem_range.mp hi).le (mem_range.mp hi) (Nat.lt_succ_self _)
      exact segment hl'.le (by
        simpa [abs_of_pos (sub_pos.mpr hl'), C] using
          Roofs.steepness hr (by linarith) hl c (u (i+1)) (u i))
    _ = _ := by
      rw [← sum_mul, sum_range_sub, ha, hb, show C^2 = c^2/(1-2*r)^2 by
        unfold C
        rw [div_pow, sq_abs]]

/-- Both proofs have exactly this conclusion. -/
def LengthClaim (r : ℝ) : Prop :=
  (1/2 ≤ r → ∀ a b, a < b → length (f r) a b = ⊤) ∧
  (r < 1/2 → ∀ a b, a < b → length (f r) a b ≤
    ENNReal.ofReal ((b-a)*Real.sqrt (1+1/(1-2*r)^2))) ∧
  (∀ c : ℝ, c ≠ 0 → ∀ a b, a < b →
    (1/2 ≤ r → length (g r c) a b = ⊤) ∧
    (r < 1/2 → length (g r c) a b ≤
      ENNReal.ofReal ((b-a)*Real.sqrt (1+c^2/(1-2*r)^2)) ∧ length (g r c) a b < ⊤))

lemma assemble (hr : 0 < r)
    (inf : ∀ c : ℝ, c ≠ 0 → ∀ a b, a < b → 1/2 ≤ r → length (g r c) a b = ⊤) :
    LengthClaim r :=
  ⟨fun h a b hab => by simpa using inf 1 one_ne_zero a b hab h,
    fun h a b _ => by simpa using upper hr h 1 a b,
    fun c hc a b hab => ⟨inf c hc a b hab, fun hl =>
      ⟨upper hr hl c a b, (upper hr hl c a b).trans_lt ENNReal.ofReal_lt_top⟩⟩⟩

section Variation

def V (h : ℝ → ℝ) (a b : ℝ) := variationOnFromTo h (Icc a b) a

lemma increment (hf : FiniteLength h a b) (hab : a ≤ b) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    |h y - h x| ≤ V h a b y - V h a b x :=
  variationOnFromTo.abs_sub_le_sub_of_le (bv hf).locallyBoundedVariationOn
    (left_mem_Icc.mpr hab) hx hy hxy

/-- A sum within ε of the total variation. Endpoints may be inserted
without decreasing the sum. The nodes here may omit either endpoint. -/
lemma near (h : ℝ → ℝ) (hab : a ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (u : ℕ → ℝ), StrictMonoOn u (Iic n) ∧ (∀ i ≤ n, u i ∈ Icc a b) ∧
    V h a b b - ε < ∑ i ∈ Finset.range n, |h (u (i+1)) - h (u i)| := by
  rw [V, variationOnFromTo.eq_of_le _ _ hab, inter_self]
  by_contra! hno
  have hn := hno 0 (fun _ => a) (by simp [StrictMonoOn]) (fun _ _ => left_mem_Icc.mpr hab)
  simp only [Finset.range_zero, Finset.sum_empty] at hn
  have hv : eVariationOn h (Icc a b) ≤ ENNReal.ofReal ((eVariationOn h (Icc a b)).toReal - ε) := by
    conv_lhs => rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    apply iSup_le
    rintro ⟨n,u,hu,hs⟩
    change (∑ i ∈ Finset.range n, edist (h (u (i+1))) (h (u i))) ≤ _
    simp only [edist_dist, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    simp only [Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hno n u hu hs)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal hn] at this
  linarith

/-- Inserting x and y into an edge spanning them gains at least
v(y)−v(x)−|h(y)−h(x)| in the available variation bound. Subtract this
one gap from the cumulative bound at and beyond y, then telescope. -/
lemma gap (hf : FiniteLength h a b) (hab : a ≤ b)
    {n : ℕ} {u : ℕ → ℝ} (hu : StrictMonoOn u (Iic n)) (hs : ∀ i ≤ n, u i ∈ Icc a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (lt : x < y)
    (skip : ∀ i ≤ n, u i ∉ Ioo x y) :
    (∑ i ∈ Finset.range n, |h (u (i+1)) - h (u i)|) ≤
      V h a b b - (V h a b y - V h a b x - |h y - h x|) := by
  let v := V h a b
  let d := v y - v x - |h y - h x|
  let w := fun z => v z - if y ≤ z then d else 0
  have step' {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (pq : p ≤ q)
      (hs' : p ∉ Ioo x y) : |h q - h p| ≤ w q - w p := by
    have le : |h q-h p| ≤ v q-v p := increment hf hab hp hq pq
    unfold w
    by_cases hq' : y ≤ q
    · rw [ite_eq_left hq']
      by_cases hp' : y ≤ p
      · rw [ite_eq_left hp']
        linarith
      rw [ite_eq_right hp']
      have px : p ≤ x := le_of_not_gt (fun e => hs' ⟨e,lt_of_not_ge hp'⟩)
      have e : |h x-h p| ≤ v x-v p := increment hf hab hp hx px
      have e' : |h q-h y| ≤ v q-v y := increment hf hab hy hq hq'
      unfold d
      linarith [abs_sub_le (h q) (h y) (h p), abs_sub_le (h y) (h x) (h p)]
    · simpa [hq', show ¬ y ≤ p from fun hp' => hq' (hp'.trans pq)] using le
  have lhs := step' (left_mem_Icc.mpr hab) (hs 0 (Nat.zero_le _)) (hs 0 (Nat.zero_le _)).1
    (by intro hax; exact (not_lt.mpr hx.1) hax.1)
  have rhs := step' (hs n le_rfl) (right_mem_Icc.mpr hab) (hs n le_rfl).2 (skip n le_rfl)
  have z : w a = 0 := by
    simp [w, v, V, variationOnFromTo.self, (hx.1.trans_lt lt).not_ge]
  have z' : w b = v b - d := by simp [w, hy.2]
  apply le_trans (b := ∑ i ∈ Finset.range n, (w (u (i+1)) - w (u i)))
  · refine sum_le_sum fun i hi => ?_
    have h' := mem_range.mp hi
    exact step' (hs i h'.le) (hs (i+1) h') (hu h'.le h' i.lt_succ_self).le (skip i h'.le)
  · rw [sum_range_sub (fun i => w (u i))]
    change _ ≤ v b - d
    linarith [abs_nonneg (h (u 0)-h a), abs_nonneg (h b-h (u n))]

end Variation

lemma continuous_variation (hf : FiniteLength h a b) (hab : a ≤ b)
    (hc : ContinuousOn h (Icc a b)) : ContinuousOn (V h a b) (Icc a b) := by
  intro x hx
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨n,u,hu,hs,hε⟩ := near h hab (half_pos he)
  have avoid : ∀ᶠ y in 𝓝[Icc a b] x, ∀ i ∈ Finset.range (n+1),
      u i ∉ Ioo x y ∧ u i ∉ Ioo y x := by
    refine (Finset.eventually_all _).mpr fun i _ => ?_
    rcases lt_trichotomy (u i) x with t|t|t
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds t)] with y hy
      exact ⟨fun h => t.not_gt h.1, fun h => (show u i < y from hy).not_gt h.1⟩
    · filter_upwards with y
      simp [t]
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds t)] with y hy
      exact ⟨fun h => (show y < u i from hy).not_gt h.2, fun h => t.not_gt h.2⟩
  have hm : MonotoneOn (V h a b) (Icc a b) := variationOnFromTo.monotoneOn (bv hf).locallyBoundedVariationOn
    (left_mem_Icc.mpr hab)
  filter_upwards [avoid, Metric.tendsto_nhds.mp (hc x hx) _ (half_pos he),
    self_mem_nhdsWithin] with y hy hdist hy'
  rw [Real.dist_eq] at hdist ⊢
  rcases lt_trichotomy x y with t|t|t
  · have z := gap hf hab hu hs hx hy' t (fun i hi => (hy i (mem_range.mpr (by omega))).1)
    rw [abs_of_nonneg (sub_nonneg.mpr (hm hx hy' t.le))]
    linarith
  · simpa [t]
  · have z := gap hf hab hu hs hy' hx t (fun i hi => (hy i (mem_range.mpr (by omega))).2)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm hy' hx t.le))]
    rw [abs_sub_comm] at hdist
    linarith

/-- Step 1, with the cumulative variation defined on the whole closed interval. -/
lemma decompose (hf : FiniteLength h a b) (hab : a ≤ b) :
    ∃ v w : ℝ → ℝ, h = v - w ∧ MonotoneOn v (Icc a b) ∧ MonotoneOn w (Icc a b) ∧
      (ContinuousOn h (Icc a b) → ContinuousOn v (Icc a b) ∧ ContinuousOn w (Icc a b)) := by
  have hl := (bv hf).locallyBoundedVariationOn
  have ha := left_mem_Icc.mpr hab
  exact ⟨V h a b, V h a b - h, by abel,
    variationOnFromTo.monotoneOn hl ha, variationOnFromTo.sub_self_monotoneOn hl ha,
    fun hc => ⟨continuous_variation hf hab hc, (continuous_variation hf hab hc).sub hc⟩⟩

lemma slopes_ae (hf : FiniteLength h a b) (hab : a ≤ b) (hc : ContinuousOn h (Icc a b)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), DifferentiableAt ℝ h x := by
  obtain ⟨v,w,he,hv,hw,conts⟩ := decompose hf hab
  obtain ⟨hvc,hwc⟩ := conts hc
  filter_upwards [derivativeExists hab hvc hv, derivativeExists hab hwc hw] with x dx dy
  obtain ⟨d,hd⟩ := dx
  obtain ⟨e,he'⟩ := dy
  rw [he]
  exact hd.differentiableAt.sub he'.differentiableAt

/-- ana.fractals.roof-length.proof-by-missing-slopes. The two increasing
functions have derivatives simultaneously almost everywhere. -/
theorem missing (hr : 0 < r) (h1 : r < 1) : LengthClaim r := by
  refine assemble hr fun c hc a b hab hl => ?_
  by_contra hf
  have hn : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr (by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
  obtain ⟨x,hx⟩ := (slopes_ae (finite_of_ne_top hf) hab.le
    (Roofs.scaled_cont hr h1 c).continuousOn).exists
  exact Roofs.scaled_nowhere hr h1 hc hl x hx

end
end Arche.Lessons.Astra.AnaFractalsCurves1.Length
