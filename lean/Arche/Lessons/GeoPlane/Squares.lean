import Arche.Lessons.GeoPlane.Sines
import Arche.Lessons.GeoPlane.Tones
import Mathlib.MeasureTheory.Integral.Indicator

/-! Many tones: squares inside the domain (Step 1 of geo.drums.weyl.proof). -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Squares
open MeasureTheory Filter Set Shared Box Sines Tones Module
open scoped Topology ENNReal RealInnerProductSpace

variable {Ω : Set E}

/-- Functions in `H¹₀(Ω)` that are orthogonal for `∫ uv` and for the energy, and whose energy is
at most `t ∫ u²`, are not more than the tones up to `t`. -/
lemma orth_count {e : HilbertBasis ℕ ℝ (L2 Ω)} {g : ℕ → G2 Ω} {l : ℕ → ℝ} (T : IsTones Ω e g l)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → L2 Ω × G2 Ω) (hw : ∀ i, w i ∈ H Ω) {c t : ℝ}
    (hc : 0 < c) (μ : ι → ℝ) (hμ : ∀ i, μ i ≤ t)
    (h1 : ∀ i j, ⟪(w i).1, (w j).1⟫ = if i = j then c else 0)
    (h2 : ∀ i j, ⟪(w i).2, (w j).2⟫ = μ i * if i = j then c else 0) :
    Fintype.card ι ≤ {k | l k ≤ t}.ncard := by
  have s1 : ∀ a : ι → ℝ, ⟪(∑ i, a i • w i).1, (∑ i, a i • w i).1⟫ = ∑ i, a i^2 * c := by
    intro a
    simp only [Prod.fst_sum, Prod.smul_fst, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, h1]
    simp; exact Finset.sum_congr rfl fun i _ => by ring
  have s2 : ∀ a : ι → ℝ, ⟪(∑ i, a i • w i).2, (∑ i, a i • w i).2⟫ = ∑ i, a i^2 * (μ i * c) := by
    intro a
    simp only [Prod.snd_sum, Prod.smul_snd, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, h2]
    simp; exact Finset.sum_congr rfl fun i _ => by ring
  have li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have z := s1 a
    rw [ha, Prod.fst_zero, inner_zero_left] at z
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp z.symm i (Finset.mem_univ i)
    simpa [hc.ne'] using this
  rw [← finrank_span_eq_card li]
  have := FiniteDimensional.span_of_finite ℝ (finite_range w)
  refine little_energy T t _ (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hw i)) ?_
  intro u hu
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  rw [s1, s2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_right (hμ i) (by positivity : 0 ≤ a i^2 * c)
  nlinarith

/-- The corner of a square of the grid with the width `h`. -/
def corner (h : ℝ) (z : ℤ × ℤ) : ℝ × ℝ := (z.1 * h, z.2 * h)

lemma grid_disj {h : ℝ} (hh : 0 < h) {a b : ℤ} {t : ℝ} (h1 : t ∈ Ico (a*h) (a*h+h))
    (h2 : t ∈ Ico (b*h) (b*h+h)) : a = b := by
  have k : ∀ {a b : ℤ}, t ∈ Ico (a*h) (a*h+h) → t ∈ Ico (b*h) (b*h+h) → a ≤ b := by
    intro a b h1 h2
    have : (a:ℝ) * h < (b+1) * h := by linarith [h1.1, h2.2]
    have := lt_of_mul_lt_mul_right this hh.le
    exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
  exact le_antisymm (k h1 h2) (k h2 h1)

/-- The number of squares of the grid times the number of the pairs `(j, l)` with a low tone is a
lower bound for the number of low tones. -/
lemma count (b : Bornology.IsBounded Ω) (o : IsOpen Ω) {e : HilbertBasis ℕ ℝ (L2 Ω)}
    {g : ℕ → G2 Ω} {l : ℕ → ℝ} (T : IsTones Ω e g l) {h : ℝ} (hh : 0 < h) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S, sq (h, h) (corner h z) ⊆ Ω) {t : ℝ} (ht : 0 ≤ t) :
    S.card * (pairs (h*√t/Real.pi)).ncard ≤ {k | l k ≤ t}.ncard := by
  have r0 : 0 ≤ h*√t/Real.pi := by have := Real.pi_pos; positivity
  have fin := pairs_finite r0
  let ι := S × fin.toFinset
  have rep := fun i : ι => wave_rep b o hh hh (hS i.1 i.1.2) i.2.1
  choose q hq q1 q2 using rep
  have pos : ∀ i : ι, 1 ≤ i.2.1.1 ∧ 1 ≤ i.2.1.2 ∧ _ := fun i => fin.mem_toFinset.mp i.2.2
  have apart : ∀ i j : ι, i.1 ≠ j.1 → ∀ x, x ∈ sq (h, h) (corner h i.1) → x ∉ sq (h, h) (corner h j.1) := by
    intro i j ne x hx hx'
    refine ne (Subtype.ext (Prod.ext ?_ ?_))
    · exact grid_disj hh (Ioo_subset_Ico_self hx.1) (Ioo_subset_Ico_self hx'.1)
    · exact grid_disj hh (Ioo_subset_Ico_self hx.2) (Ioo_subset_Ico_self hx'.2)
  have key := orth_count T q hq (c := h*h/4) (t := t) (by positivity)
    (fun i => fr h i.2.1.1^2 + fr h i.2.1.2^2) ?_ ?_ ?_
  · simpa [ι, ← ncard_eq_toFinset_card _ fin] using key
  · intro i
    have := (pos i).2.2
    have pp := Real.pi_pos
    rw [div_pow, mul_pow, Real.sq_sqrt ht, le_div_iff₀ (by positivity)] at this
    simp only [fr]
    rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
    nlinarith
  · intro i j
    have e : ⟪(q i).1, (q j).1⟫ =
        ∫ x in Ω, wave (h, h) (corner h i.1) i.2.1 x * wave (h, h) (corner h j.1) j.2.1 x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [q1 i, q1 j] with x a b
      rw [a, b]; exact mul_comm _ _
    rw [e]
    by_cases s : i.1 = j.1
    · rw [← s, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero o.measurableSet (hS i.1 i.1.2)
        (fun x hx => by rw [wave_out hh hh _ hx.2, zero_mul]), wave_orth hh hh _ (pos i).1 (pos i).2.1]
      have k : i.2.1 = j.2.1 ↔ i = j :=
        ⟨fun h => Prod.ext s (Subtype.ext h), fun h => congrArg (fun v : ι => v.2.1) h⟩
      simp only [k]
    · rw [ite_eq_right fun k => s (congrArg Prod.fst k)]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      change _ * _ = (0:ℝ)
      by_cases k : x ∈ sq (h, h) (corner h i.1)
      · rw [wave_out hh hh j.2.1 (apart i j s x k), mul_zero]
      · rw [wave_out hh hh i.2.1 k, zero_mul]
  · intro i j
    have e : ⟪(q i).2, (q j).2⟫ = ∫ x in Ω, ⟪(sq (h, h) (corner h i.1)).indicator (slope (h, h) (corner h i.1) i.2.1) x,
        (sq (h, h) (corner h j.1)).indicator (slope (h, h) (corner h j.1) j.2.1) x⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [q2 i, q2 j] with x a b
      rw [a, b]
    rw [e]
    by_cases s : i.1 = j.1
    · rw [← s, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero o.measurableSet (hS i.1 i.1.2)
        (fun x hx => by rw [indicator_of_notMem hx.2, inner_zero_left]),
        setIntegral_congr_fun (g := fun x => ⟪slope (h, h) (corner h i.1) i.2.1 x, slope (h, h) (corner h i.1) j.2.1 x⟫)
          (sq_open _ _).measurableSet (fun x hx => by
            simp only [indicator_of_mem hx]), slope_orth hh hh _ (pos i).1 (pos i).2.1]
      have k : i.2.1 = j.2.1 ↔ i = j :=
        ⟨fun h => Prod.ext s (Subtype.ext h), fun h => congrArg (fun v : ι => v.2.1) h⟩
      simp only [k]
    · rw [ite_eq_right fun k => s (congrArg Prod.fst k), mul_zero]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      change ⟪_, _⟫ = (0:ℝ)
      by_cases k : x ∈ sq (h, h) (corner h i.1)
      · rw [indicator_of_notMem (apart i j s x k), inner_zero_right]
      · rw [indicator_of_notMem k, inner_zero_left]

/-- The half open squares of the grid. -/
def cell (h : ℝ) (z : ℤ × ℤ) : Set E := box (Ico (z.1*h) (z.1*h+h)) (Ico (z.2*h) (z.2*h+h))

/-- The squares of a sufficiently fine grid that lie in `Ω` have nearly the area of `Ω`. -/
lemma fill (b : Bornology.IsBounded Ω) (o : IsOpen Ω) {a : ℝ} (ha : a < volume.real Ω) :
    ∃ h : ℝ, 0 < h ∧ ∃ S : Finset (ℤ × ℤ), (∀ z ∈ S, sq (h, h) (corner h z) ⊆ Ω) ∧ a < S.card * h^2 := by
  have fΩ : volume Ω ≠ ⊤ := b.measure_lt_top.ne
  let h : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hp : ∀ n, 0 < h n := fun n => by simp only [h]; positivity
  let S : ℕ → Set (ℤ × ℤ) := fun n => {z | cell (h n) z ⊆ Ω}
  let A : ℕ → Set E := fun n => ⋃ z ∈ S n, cell (h n) z
  have mc : ∀ n z, MeasurableSet (cell (h n) z) := fun n z => box_measurable measurableSet_Ico measurableSet_Ico
  have mA : ∀ n, MeasurableSet (A n) := fun n => MeasurableSet.biUnion (to_countable _) fun z _ => mc n z
  have sub : ∀ n, A n ⊆ Ω := fun n => iUnion₂_subset fun z hz => hz
  have lim : Tendsto (fun n => volume (A n)) atTop (𝓝 (volume Ω)) := by
    refine tendsto_measure_of_tendsto_indicator atTop mA o.measurableSet fΩ
      (Eventually.of_forall sub) fun x => ?_
    by_cases hx : x ∈ Ω
    · obtain ⟨δ, dp, hδ⟩ := Metric.isOpen_iff.mp o x hx
      have t0 : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [t0.eventually_lt_const (show 0 < δ/2 by positivity)] with n hn
      refine iff_of_true ?_ hx
      have ce : ∀ t : ℝ, t ∈ Ico ((⌊t/h n⌋:ℝ)*h n) (⌊t/h n⌋*h n+h n) := fun t => by
        have a := Int.floor_le (t/h n)
        have b := Int.lt_floor_add_one (t/h n)
        rw [le_div_iff₀ (hp n)] at a
        rw [div_lt_iff₀ (hp n)] at b
        exact ⟨a, by linarith⟩
      refine mem_iUnion₂.mpr ⟨(⌊x 0/h n⌋, ⌊x 1/h n⌋), fun y hy => hδ ?_, ce (x 0), ce (x 1)⟩
      have near : ∀ {t u c : ℝ}, t ∈ Ico c (c + h n) → u ∈ Ico c (c + h n) → |t-u| ≤ h n := by
        intro t u c a b; rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
      have n0 : |y 0 - x 0| ≤ h n := near hy.1 (ce (x 0))
      have n1 : |y 1 - x 1| ≤ h n := near hy.2 (ce (x 1))
      rw [Metric.mem_ball, dist_eq_norm]
      refine lt_of_le_of_lt ?_ (by linarith : 2 * h n < δ)
      have := hp n
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, PiLp.sub_apply]
      nlinarith [abs_nonneg (y 0 - x 0), abs_nonneg (y 1 - x 1)]
    · exact Eventually.of_forall fun n => iff_of_false (fun k => hx (sub n k)) hx
  have limr := (ENNReal.tendsto_toReal fΩ).comp lim
  obtain ⟨n, hn⟩ := (limr.eventually_const_lt ha).exists
  have vc : ∀ z, volume (cell (h n) z) = ENNReal.ofReal (h n^2) := fun z => by
    rw [cell, volume_box, Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul (by linarith [hp n])]
    congr 1; ring
  have dj : (S n).PairwiseDisjoint (cell (h n)) := fun z _ w _ ne => disjoint_left.mpr fun x hx hy =>
    ne (Prod.ext (grid_disj (hp n) hx.1 hy.1) (grid_disj (hp n) hx.2 hy.2))
  have fin : (S n).Finite := by
    refine Measure.finite_const_le_meas_of_disjoint_iUnion volume
      (ε := ENNReal.ofReal (h n^2)) (by have := hp n; simpa using by positivity)
      (As := fun z : ℤ × ℤ => cell (h n) z ∩ Ω) (fun z => (mc n z).inter o.measurableSet)
      (fun z w ne => disjoint_left.mpr fun x hx hy =>
        ne (Prod.ext (grid_disj (hp n) hx.1.1 hy.1.1) (grid_disj (hp n) hx.1.2 hy.1.2)))
      ((measure_mono (iUnion_subset fun z => inter_subset_right)).trans_lt b.measure_lt_top).ne |>.subset ?_
    intro z hz
    change _ ≤ volume (cell (h n) z ∩ Ω)
    rw [inter_eq_left.mpr hz, vc]
  refine ⟨h n, hp n, fin.toFinset, fun z hz => ?_, ?_⟩
  · refine subset_trans ?_ (fin.mem_toFinset.mp hz)
    exact fun x hx => ⟨Ioo_subset_Ico_self hx.1, Ioo_subset_Ico_self hx.2⟩
  · have v : volume (A n) = fin.toFinset.card * ENNReal.ofReal (h n^2) := by
      have : A n = ⋃ z ∈ fin.toFinset, cell (h n) z := by simp [A]
      rw [this, measure_biUnion_finset (by simpa using dj) fun z _ => mc n z]
      simp [vc]
    have : (volume (A n)).toReal = fin.toFinset.card * h n^2 := by
      rw [v, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
    rw [← this]; exact hn

/-- Step 1. The lower limit of `N(t)/t` is at least `|Ω|/(4π)`. -/
theorem lower (b : Bornology.IsBounded Ω) (o : IsOpen Ω) {e : HilbertBasis ℕ ℝ (L2 Ω)}
    {g : ℕ → G2 Ω} {l : ℕ → ℝ} (T : IsTones Ω e g l) {c : ℝ}
    (hc : c < volume.real Ω / (4*Real.pi)) :
    ∀ᶠ t in atTop, c * t ≤ ({k | l k ≤ t}.ncard : ℝ) := by
  have pp := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)] at hc
  obtain ⟨h, hh, S, hS, hA⟩ := fill b o hc
  let a := S.card * h^2 / (4*Real.pi)
  have ca : c < a := by simp only [a]; rwa [lt_div_iff₀ (by positivity)]
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop (S.card*h/(a-c)),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (2*Real.pi/h), eventually_ge_atTop 0] with t t1 t2 t0
  have n := count b o T hh S hS t0
  have m := pairs_many (r := h*√t/Real.pi) (by
    rw [le_div_iff₀ pp]; rw [div_le_iff₀ hh] at t2; linarith)
  have n' : (S.card:ℝ) * (pairs (h*√t/Real.pi)).ncard ≤ ({k | l k ≤ t}.ncard : ℝ) := by exact_mod_cast n
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left m (Nat.cast_nonneg S.card)).trans n')
  rw [div_le_iff₀ (by linarith)] at t1
  have st := Real.sq_sqrt t0
  have e : (S.card:ℝ) * (Real.pi * (h*√t/Real.pi-2)^2/4) = a * √t^2 - S.card*h*√t + S.card*Real.pi := by
    simp only [a]; field_simp; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right t1 (Real.sqrt_nonneg t)
  have q : 0 ≤ (S.card:ℝ)*Real.pi := by positivity
  have r : √t * (a-c) * √t = a * √t^2 - c * t := by rw [← st]; simp only [Real.sqrt_sq (Real.sqrt_nonneg t)]; ring
  linarith

end Arche.Lessons.GeoPlane.Squares
