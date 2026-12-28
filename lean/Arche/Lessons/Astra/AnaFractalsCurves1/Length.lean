import Arche.Lessons.Astra.AnaFractalsCurves1.Roofs
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Length
import Arche.Lessons.LebesgueMeasure.Monotone
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Slopes
import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Moments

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

section Signs

open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared (Toss Coin sign total avg last total_last plus minus)
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Moments (A second_fourth fourth_le avg_add avg_mul)
open Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Slopes (branch)
open Finset (sum_nonneg)
variable {m : ℕ}

def shift (r : ℝ) (k i : ℕ) := (2*r)^(k+i)

/-- Step 1. This is a bijection of cells, so repeated numerical slopes
have the right multiplicity. The parent need not start at zero. -/
lemma children (hr : 0 < r) (h1 : r < 1) (k : ℕ) (j : ℤ) (m : ℕ) :
    ∃ e : Toss m ≃ Fin (2^m), ∀ v, D r (k+m) (index j m (e v).val) =
      D r k j + total (shift r k) v := by
  induction m with
  | zero =>
    let e : Toss 0 ≃ Fin (2^0) := Fintype.equivOfCardEq (by simp)
    refine ⟨e,fun v => ?_⟩
    simp [index, total]
  | succ m ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨branch e,fun v => ?_⟩
    obtain ⟨⟨d,w⟩,rfl⟩ := (last m).surjective v
    have hin : (branch e (last m (d,w))).val = 2*(e w).val+d.val := by
      simp only [branch,Equiv.trans_apply,Equiv.symm_apply_apply]
      change (finProdFinEquiv (e w,d)).val = _
      rw [finProdFinEquiv_apply_val,add_comm]
    have hn : index j (m+1) (2*(e w).val+d.val) = 2*index j m (e w).val+d.val := by
      unfold index
      push_cast
      rw [pow_succ]
      ring
    rw [hin, hn, total_last, Nat.add_succ]
    have halves := Roofs.halves hr h1 (k+m) (index j m (e w).val)
    fin_cases d
    · norm_num
      rw [halves.1, he, shift, add_assoc]
    · norm_num
      rw [halves.2, he, shift, sub_eq_add_neg, add_assoc]

lemma cs (X Y : Toss m → ℝ) : avg (fun v => X v*Y v)^2 ≤
    avg (fun v => X v ^ 2) * avg (fun v => Y v ^ 2) := by
  unfold avg
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

lemma two_applications (S : Toss m → ℝ) :
    avg (fun v => S v ^ 2)^2 ≤ avg (fun v => |S v|) * avg (fun v => |S v|^3) ∧
    avg (fun v => |S v|^3)^2 ≤ avg (fun v => S v^2) * avg (fun v => S v^4) := by
  constructor
  · have e (x : ℝ) : √|x| * (√|x| * |x|) = x^2 := by
      rw [← mul_assoc,Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have e' (x : ℝ) : (√|x| * |x|)^2 = |x|^3 := by
      rw [mul_pow,Real.sq_sqrt (abs_nonneg _)]
      ring
    simpa only [e,e', Real.sq_sqrt (abs_nonneg _)] using
      cs (fun v => √|S v|) (fun v => √|S v| * |S v|)
  · have e (x : ℝ) : |x| * x^2 = |x|^3 := by rw [← sq_abs x]; ring
    have f (x : ℝ) : (x^2)^2 = x^4 := by ring
    have res := cs (m := m) (fun v => |S v|) (fun v => S v ^ 2)
    simp only [e, sq_abs, f] at res
    exact res

/-- Step 2. First pair opposite signs in the squared and fourth powers.
Only after excluding the empty string do we cancel the positive A³. -/
lemma signed_lower (c : ℕ → ℝ) (hc : ∀ i < m, 1 ≤ c i) :
    Real.sqrt ((m:ℝ)/3) ≤ avg (fun v : Toss m => |total c v|) := by
  by_cases hm : m = 0
  · subst m
    simp [avg, total]
  have z : (m:ℝ) ≤ A c m := by
    calc
      _ = ∑ _ ∈ Finset.range m, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i hi => one_le_pow₀ (hc i (mem_range.mp hi))
  have p := (show 0 < (m:ℝ) by positivity).trans_le z
  let B := avg (fun v : Toss m => |total c v|)
  let T := avg (fun v : Toss m => |total c v|^3)
  have bp : 0 ≤ B := by unfold B avg; positivity
  obtain ⟨h,h'⟩ := two_applications (m := m) (total c)
  rw [(second_fourth c m).1] at h h'
  rw [(second_fourth c m).2] at h'
  have e : T^2 ≤ A c m * (3 * A c m ^ 2) :=
    h'.trans (mul_le_mul_of_nonneg_left (fourth_le c m) p.le)
  have b : (A c m ^ 2)^2 ≤ (B*T)^2 := pow_le_pow_left₀ (sq_nonneg _) h _
  rw [mul_pow] at b
  rw [Real.sqrt_le_left bp]
  refine (div_le_div_of_nonneg_right z (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 3*A c m^3 by positivity)
  linarith only [b, mul_le_mul_of_nonneg_left e (sq_nonneg B)]

def flip (m : ℕ) : Toss m ≃ Toss m :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.swap 0 1)

lemma flip_sum (c : ℕ → ℝ) (v : Toss m) : total c (flip m v) = - total c v := by
  have neg (d : Coin) : sign (Equiv.swap 0 1 d) = -sign d := by fin_cases d <;> simp
  rw [total, total, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change sign (Equiv.swap 0 1 (v i)) * c i.val = _
  rw [neg, neg_mul]

lemma offset (σ : ℝ) (c : ℕ → ℝ) (m : ℕ) :
    avg (fun v : Toss m => |total c v|) ≤ avg (fun v : Toss m => |σ+total c v|) := by
  have rev : avg (fun v : Toss m => |σ+total c v|) =
      avg (fun v : Toss m => |σ-total c v|) := by
    rw [avg, ← Equiv.sum_comp (flip m),avg]
    simp only [flip_sum, sub_eq_add_neg]
  have h : avg (fun v : Toss m => 2 * |total c v|) ≤
      avg (fun v : Toss m => |σ+total c v| + |σ-total c v|) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro v _
    have t := abs_sub (σ+total c v) (σ-total c v)
    rwa [show σ+total c v - (σ-total c v) = 2 * total c v by ring, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at t
  rw [avg_mul, avg_add, ← rev] at h
  linarith

def travel (r c : ℝ) (k : ℕ) (j : ℤ) (m : ℕ) :=
  ∑ i ∈ Finset.range (2^m),
    |g r c (division k j m (i+1)) - g r c (division k j m i)|

lemma travel_eq (hr : 0 < r) (h1 : r < 1) (c : ℝ) (k : ℕ) (j : ℤ) (m : ℕ) :
    travel r c k j m = |c| * span k *
      avg (fun v : Toss m => |D r k j + total (shift r k) v|) := by
  obtain ⟨e,he⟩ := children hr h1 k j m
  rw [travel, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp e, avg, ← mul_div_assoc,
      Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← he, division, division, index_step, g, g, ← mul_sub, abs_mul, D, abs_mul,
    abs_of_pos (by positivity : 0 < (2:ℝ)^(k+m)), span, pow_add]
  field_simp

lemma travel_le (r c : ℝ) (k : ℕ) (j : ℤ) (m : ℕ) :
    travel r c k j m ≤ polygon (g r c) (2^m) (division k j m) := by
  apply sum_le_sum
  intro i _
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))

lemma rate (hr : 0 < r) (h1 : r < 1) (hl : 1/2 ≤ r) (c : ℝ) (k : ℕ) (j : ℤ) (m : ℕ) :
    |c| * span k * Real.sqrt ((m:ℝ)/3) ≤ polygon (g r c) (2^m) (division k j m) := by
  apply le_trans _ (travel_le _ _ _ _ _)
  rw [travel_eq hr h1]
  refine mul_le_mul_of_nonneg_left ((signed_lower (shift r k) ?_).trans (offset _ _ _))
    (mul_nonneg (abs_nonneg _) (span_pos k).le)
  intro i _
  exact one_le_pow₀ (by linarith : 1 ≤ 2*r)

lemma unbounded (hr : 0 < r) (h1 : r < 1) (hc : c ≠ 0) (hab : a < b) (hl : 1/2 ≤ r) :
    length (g r c) a b = ⊤ := by
  by_contra hf
  obtain ⟨L,hL⟩ := bound_all (finite_of_ne_top hf)
  obtain ⟨k,j,hk⟩ := inside hab
  have large : Tendsto (fun m : ℕ => Real.sqrt ((m:ℝ)/3)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  obtain ⟨m,hm⟩ := (large.eventually (eventually_gt_atTop (L/(|c| * span k)))).exists
  have hp := mul_pos (abs_pos.mpr hc) (span_pos k)
  have he := hL _ _ ((division_inc k j m).strictMonoOn (Iic (2^m)))
    (fun i hi => hk (division_in k j m i hi))
  exact (not_lt.mpr ((rate hr h1 hl c k j m).trans he)) ((div_lt_iff₀' hp).mp hm)

/-- The random slope argument with its quantitative conclusion on every cell. -/
theorem random (hr : 0 < r) (h1 : r < 1) :
    LengthClaim r ∧
    (1/2 ≤ r → ∀ c k j (m : ℕ), |c| * span k * Real.sqrt ((m:ℝ)/3) ≤
      polygon (g r c) (2^m) (division k j m)) :=
  ⟨assemble hr (fun _ hc _ _ hab => unbounded hr h1 hc hab),rate hr h1⟩

/-- Over [0,1/4] at r = 1/2, one bisection. The parent slope is two,
the unshifted mean is one, and the total vertical travel is one half. -/
lemma first_quarter :
    D (1/2) 2 0 = 2 ∧ avg (fun v : Toss 1 => |total (shift (1/2) 2) v|) = 1 ∧
    travel (1/2) 1 2 0 1 = 1/2 := by
  have p := show (0:ℝ) < 1/2 by norm_num
  have t := show (1:ℝ)/2 < 1 by norm_num
  have start : D (1/2) 0 0 = 0 := by simp [D,node]
  have e := (Roofs.halves p t 0 0).1
  have e' := (Roofs.halves p t 1 0).1
  norm_num [start] at e
  norm_num [e] at e'
  refine ⟨e',?_,?_⟩
  · rw [Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared.avg_last (m := 0)]
    simp only [total_last, plus, minus]
    norm_num [shift, total, avg]
  · rw [travel_eq p t, e', Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps1.Shared.avg_last (m := 0)]
    simp only [total_last, plus, minus]
    norm_num [span, shift, total, avg]

/-- The growth estimate needs the hypothesis of part (a). On the unit
cell at r = 1/4 even the full Euclidean length is at most √5.
The same example bounds the unshifted mean for every m. -/
lemma flat_cell (m : ℕ) :
    avg (fun v : Toss m => |total (shift (1/4) 0) v|) ≤ Real.sqrt 5 ∧
    (16 ≤ m → polygon (f (1/4)) (2^m) (division 0 0 m) <
      span 0 * Real.sqrt ((m:ℝ)/3)) := by
  have hr : (0:ℝ) < 1/4 := by norm_num
  have h1 : (1:ℝ)/4 < 1 := by norm_num
  have h := upper hr (by norm_num) 1 0 1
  norm_num [unscaled, show (1:ℝ)+1^2/(1-2*(1/4))^2 = 5 by norm_num] at h
  have h0 : division 0 0 m 0 = 0 := by rw [(endpts 0 0 m).1]; simp [node]
  have he : division 0 0 m (2^m) = 1 := by rw [(endpts 0 0 m).2]; simp [node]
  have hp : polygon (f (1/4)) (2^m) (division 0 0 m) ≤ Real.sqrt 5 := by
    refine (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp (le_trans ?_ h)
    exact le_iSup_of_le (2^m) (le_iSup_of_le (division 0 0 m)
      (le_iSup_of_le ((division_inc 0 0 m).strictMonoOn (Iic (2^m)))
        (le_iSup_of_le h0 (le_iSup_of_le he le_rfl))))
  constructor
  · have t := travel_le (1/4) 1 0 0 m
    rw [travel_eq hr h1, unscaled] at t
    simpa [D, node, span] using t.trans hp
  · intro hm
    have low : (16:ℝ) ≤ m := by exact_mod_cast hm
    rw [show span 0 = 1 by simp [span], one_mul]
    exact hp.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by linarith))

end Signs

end
end Arche.Lessons.Astra.AnaFractalsCurves1.Length
