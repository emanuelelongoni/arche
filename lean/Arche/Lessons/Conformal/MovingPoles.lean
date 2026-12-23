import Mathlib

open Filter Set Metric Topology
noncomputable section
namespace Arche.Lessons.Conformal.MovingPoles

variable {K : Set ℂ} {f g : ℂ → ℂ}

/-- `f` is a uniform limit of polynomials on `K`. -/
def Limit (K : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ p : Polynomial ℂ, ∀ z ∈ K, ‖f z - p.eval z‖ ≤ ε

lemma Limit.poly (p : Polynomial ℂ) : Limit K fun z => p.eval z :=
  fun ε he => ⟨p, fun z _ => by simpa using he.le⟩

lemma Limit.congr (hf : Limit K f) (e : ∀ z ∈ K, f z = g z) : Limit K g := fun ε he => by
  obtain ⟨p, hp⟩ := hf ε he
  exact ⟨p, fun z hz => e z hz ▸ hp z hz⟩

lemma Limit.add (hf : Limit K f) (hg : Limit K g) : Limit K fun z => f z + g z := by
  intro ε he
  obtain ⟨p, hp⟩ := hf (ε/2) (by positivity)
  obtain ⟨q, hq⟩ := hg (ε/2) (by positivity)
  refine ⟨p+q, fun z hz => ?_⟩
  rw [Polynomial.eval_add, add_sub_add_comm]
  linarith [norm_add_le (f z - p.eval z) (g z - q.eval z), hp z hz, hq z hz]

lemma Limit.bounded (hK : IsCompact K) (hf : Limit K f) : ∃ M > 0, ∀ z ∈ K, ‖f z‖ ≤ M := by
  obtain ⟨p, hp⟩ := hf 1 one_pos
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn p.continuous.continuousOn
  refine ⟨|B| + 1, by positivity, fun z hz => ?_⟩
  linarith [norm_le_norm_add_norm_sub' (f z) (p.eval z), hp z hz, hB z hz, le_abs_self B]

lemma Limit.mul (hK : IsCompact K) (hf : Limit K f) (hg : Limit K g) :
    Limit K fun z => f z * g z := by
  intro ε he
  obtain ⟨M, hM, bf⟩ := hf.bounded hK
  obtain ⟨q, hq⟩ := hg (ε/(2*M)) (by positivity)
  obtain ⟨N, hN, bq⟩ := (Limit.poly (K := K) q).bounded hK
  obtain ⟨p, hp⟩ := hf (ε/(2*N)) (by positivity)
  refine ⟨p*q, fun z hz => ?_⟩
  have e : f z * g z - (p*q).eval z =
      f z * (g z - q.eval z) + (f z - p.eval z) * q.eval z := by
    rw [Polynomial.eval_mul]; ring
  have a := mul_le_mul (bf z hz) (hq z hz) (norm_nonneg _) hM.le
  have b := mul_le_mul (hp z hz) (bq z hz) (norm_nonneg _) (by positivity)
  have a' : M * (ε/(2*M)) = ε/2 := by field_simp
  have b' : ε/(2*N) * N = ε/2 := by field_simp
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith

lemma Limit.pow (hK : IsCompact K) (hf : Limit K f) (n : ℕ) : Limit K fun z => f z ^ n := by
  induction n with
  | zero => simpa using Limit.poly (K := K) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hK hf

lemma Limit.sum {ι : Type*} (s : Finset ι) {u : ι → ℂ → ℂ} (h : ∀ i ∈ s, Limit K (u i)) :
    Limit K fun z => ∑ i ∈ s, u i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Limit.poly (K := K) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Limit.closed (h : ∀ ε > 0, ∃ g, Limit K g ∧ ∀ z ∈ K, ‖f z - g z‖ ≤ ε) : Limit K f := by
  intro ε he
  obtain ⟨g, hg, e⟩ := h (ε/2) (by positivity)
  obtain ⟨p, hp⟩ := hg (ε/2) (by positivity)
  exact ⟨p, fun z hz => by
    linarith [norm_sub_le_norm_sub_add_norm_sub (f z) (g z) (p.eval z), e z hz, hp z hz]⟩

/-- A geometric series with a ratio of absolute value at most `θ < 1` converges uniformly. -/
lemma Limit.geometric (hK : IsCompact K) {b q : ℂ → ℂ} (hb : Limit K b) (hq : Limit K q)
    {θ : ℝ} (h1 : θ < 1) (small : ∀ z ∈ K, ‖q z‖ ≤ θ) :
    Limit K fun z => ∑' k : ℕ, b z * q z ^ k := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · exact fun ε _ => ⟨0, by simp⟩
  have h0 : 0 ≤ θ := (norm_nonneg _).trans (small z0 hz0)
  obtain ⟨M, _, bM⟩ := hb.bounded hK
  have U := tendstoUniformlyOn_tsum (f := fun (k : ℕ) z => b z * q z ^ k) (s := K)
    ((summable_geometric_of_lt_one h0 h1).mul_left M) fun k z hz => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (bM z hz) (pow_le_pow_left₀ (norm_nonneg _) (small z hz) k)
        (by positivity) ((norm_nonneg _).trans (bM z hz))
  refine Limit.closed fun ε he => ?_
  obtain ⟨s, hs⟩ := (Metric.tendstoUniformlyOn_iff.mp U ε he).exists
  refine ⟨fun z => ∑ k ∈ s, b z * q z ^ k, Limit.sum s fun k _ => hb.mul hK (hq.pow hK k), ?_⟩
  exact fun z hz => by simpa [dist_eq_norm] using (hs z hz).le

/-- The set `W` of the poles outside `K` whose simple fractions are limits of polynomials. -/
def W (K : Set ℂ) : Set ℂ := {w | w ∉ K ∧ Limit K fun z => 1 / (w - z)}

/-- `1/(w-z) = ∑ z^k / w^{k+1}` if `|w| > R` and `K` lies in the disc `|z| ≤ R`. -/
lemma far (hK : IsCompact K) {R : ℝ} (hR : 0 ≤ R) (sub : ∀ z ∈ K, ‖z‖ ≤ R) {w : ℂ}
    (hw : R < ‖w‖) : w ∈ W K := by
  have pos := hR.trans_lt hw
  have w0 : w ≠ 0 := norm_pos_iff.mp pos
  have ratio (z : ℂ) (hz : z ∈ K) : ‖z / w‖ ≤ R / ‖w‖ := by
    rw [norm_div]; exact div_le_div_of_nonneg_right (sub z hz) pos.le
  have lt : R / ‖w‖ < 1 := (div_lt_one pos).mpr hw
  refine ⟨fun h => (sub w h).not_gt hw, ?_⟩
  have q : Limit K fun z => z / w := (Limit.poly (Polynomial.C w⁻¹ * Polynomial.X)).congr
    fun z _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
  have b : Limit K fun _ => 1 / w := (Limit.poly (Polynomial.C (1/w))).congr fun z _ => by simp
  refine (Limit.geometric hK b q lt ratio).congr fun z hz => ?_
  have r1 := (ratio z hz).trans_lt lt
  have wz : w - z ≠ 0 := sub_ne_zero.mpr fun e => by
    rw [← e] at hz; exact (sub w hz).not_gt hw
  have e : 1 - z / w = (w - z) / w := by rw [sub_div, div_self w0]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one r1, e, inv_div, one_div_mul_eq_div,
    div_div_cancel_left₀ w0, one_div]

/-- `1/(w'-z) = ∑ (w-w')^k / (w-z)^{k+1}` if `|w'-w| < d/2`, where `d` is a positive lower
bound for the distance of `w` from the points of `K`. -/
lemma step (hK : IsCompact K) {w w' : ℂ} (hw : w ∈ W K) {d : ℝ} (hd : 0 < d)
    (dist : ∀ z ∈ K, d ≤ ‖w - z‖) (near : ‖w' - w‖ < d/2) : w' ∈ W K := by
  have ne (z : ℂ) (hz : z ∈ K) : w - z ≠ 0 := norm_pos_iff.mp (hd.trans_le (dist z hz))
  have ne' (z : ℂ) (hz : z ∈ K) : w' - z ≠ 0 := by
    intro e
    have := dist z hz
    rw [← sub_eq_zero.mp e, norm_sub_rev] at this
    linarith
  have ratio (z : ℂ) (hz : z ∈ K) : ‖(w - w') * (1 / (w - z))‖ ≤ 1/2 := by
    have := hd.trans_le (dist z hz)
    rw [norm_mul, norm_div, norm_one, mul_one_div, div_le_iff₀ this, norm_sub_rev]
    linarith [dist z hz]
  refine ⟨fun h => ne' w' h (sub_self _), ?_⟩
  have c : Limit K fun _ => w - w' :=
    (Limit.poly (Polynomial.C (w - w'))).congr fun z _ => by simp
  refine (Limit.geometric hK hw.2 (c.mul hK hw.2) one_half_lt_one ratio).congr fun z hz => ?_
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one ((ratio z hz).trans_lt one_half_lt_one)]
  have a := ne z hz
  have b := ne' z hz
  have e : 1 - (w - w') * (1 / (w - z)) = (w' - z) / (w - z) := by field_simp; ring
  rw [e]
  field_simp

/-- ana.conformal.runge.proof, Step 2: `W` is open, closed in `ℂ ∖ K` and not empty. -/
theorem moving (hK : IsCompact K) (conn : IsConnected Kᶜ) {w : ℂ} (hw : w ∉ K) :
    Limit K fun z => 1 / (w - z) := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact fun ε _ => ⟨0, by simp⟩
  have gap (v : ℂ) (hv : v ∉ K) : 0 < infDist v K := (hK.isClosed.notMem_iff_infDist_pos ne).mp hv
  have low (v z : ℂ) (hz : z ∈ K) : infDist v K ≤ ‖v - z‖ := by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hz
  have opened : IsOpen (W K) := by
    rw [Metric.isOpen_iff]
    intro v hv
    have p := gap v hv.1
    exact ⟨infDist v K / 2, by positivity, fun v' hv' =>
      step hK hv p (low v) (by rwa [← dist_eq_norm])⟩
  have closed : closure (W K) ∩ Kᶜ ⊆ W K := by
    rintro v' ⟨cl, hv'⟩
    have p := gap v' hv'
    obtain ⟨v, hv, near⟩ := Metric.mem_closure_iff.mp cl (infDist v' K / 3) (by positivity)
    have d : infDist v' K ≤ infDist v K + dist v' v := infDist_le_infDist_add_dist
    refine step hK hv (gap v hv.1) (low v) ?_
    rw [← dist_eq_norm]
    linarith
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have start : (|B| + 1 : ℂ) ∈ W K := by
    refine far hK (abs_nonneg B) (fun z hz => (hB z hz).trans (le_abs_self B)) ?_
    have : (|B| + 1 : ℂ) = ((|B| + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  exact (conn.isPreconnected.subset_of_closure_inter_subset opened ⟨_, start.1, start⟩ closed hw).2

end Arche.Lessons.Conformal.MovingPoles
