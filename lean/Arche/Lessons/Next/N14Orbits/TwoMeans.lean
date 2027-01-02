import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Tactic
import Arche.Lessons.Next.N14Orbits.WatchedQuantity

/-! The arithmetic and the harmonic mean, again and again. -/

namespace Arche.Lessons.Next.N14Orbits.TwoMeans

open Filter Topology

/-- Step 1, one step: the sum cancels in the product of the two means. -/
lemma product_step {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u + v) / 2 * (2 * u * v / (u + v)) = u * v := by
  field_simp

/-- Step 2: the difference of the two means. -/
lemma difference_step {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u + v) / 2 - 2 * u * v / (u + v) = (u - v) ^ 2 / (2 * (u + v)) := by
  have h : (u + v) / 2 - 2 * u * v / (u + v) = ((u + v) ^ 2 - 4 * u * v) / (2 * (u + v)) := by
    field_simp; ring
  rw [h]; congr 1; ring

/-- Step 3: the set of all `(u, v)` in the square `[m, M]²` with `u v = P`. -/
def box (m M P : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Set.Icc m M ×ˢ Set.Icc m M ∧ p.1 * p.2 = P}

lemma box_compact (m M P : ℝ) : IsCompact (box m M P) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)

/-- The harmonic mean of two numbers of `[m, M]` lies in `[m, M]`: its reciprocal is the arithmetic
mean of the reciprocals. -/
lemma harmonic_mem {m M u v : ℝ} (hm : 0 < m) (hu : u ∈ Set.Icc m M) (hv : v ∈ Set.Icc m M) :
    2 * u * v / (u + v) ∈ Set.Icc m M := by
  have hu0 : 0 < u := hm.trans_le hu.1
  have hv0 : 0 < v := hm.trans_le hv.1
  have hM : 0 < M := hu0.trans_le hu.2
  have hr : 2 * u * v / (u + v) = ((u⁻¹ + v⁻¹) / 2)⁻¹ := by field_simp; ring
  have a1 := inv_anti₀ hm hu.1
  have a2 := inv_anti₀ hm hv.1
  have a3 := inv_anti₀ hu0 hu.2
  have a4 := inv_anti₀ hv0 hv.2
  have hpos : 0 < (u⁻¹ + v⁻¹) / 2 := by positivity
  rw [hr]
  constructor
  · rw [le_inv_comm₀ hm hpos]; linarith
  · rw [inv_le_comm₀ hpos hM]; linarith

/-- The map of the plane that is repeated. -/
noncomputable def F (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, 2 * p.1 * p.2 / (p.1 + p.2))

lemma F_mem {m M P : ℝ} (hm : 0 < m) {p : ℝ × ℝ} (hp : p ∈ box m M P) : F p ∈ box m M P := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  refine ⟨⟨⟨?_, ?_⟩, harmonic_mem hm h1 h2⟩, ?_⟩
  · have := h1.1; have := h2.1; simp only [F]; linarith
  · have := h1.2; have := h2.2; simp only [F]; linarith
  · exact (product_step (hm.trans_le h1.1) (hm.trans_le h2.1)).trans h3

/-- The map `T` of the compact set to itself. -/
noncomputable def T {m : ℝ} (M P : ℝ) (hm : 0 < m) (p : box m M P) : box m M P :=
  ⟨F p, F_mem hm p.2⟩

lemma T_continuous {m : ℝ} (M P : ℝ) (hm : 0 < m) : Continuous (T M P hm) := by
  have h1 : Continuous fun p : box m M P => (p : ℝ × ℝ).1 := continuous_fst.comp continuous_subtypeVal
  have h2 : Continuous fun p : box m M P => (p : ℝ × ℝ).2 := continuous_snd.comp continuous_subtypeVal
  refine Continuous.subtype_mk (((h1.add h2).div_const 2).prodMk
    (((continuous_const.mul h1).mul h2).div (h1.add h2) ?_)) _
  intro p
  have a := hm.trans_le p.2.1.1.1
  have b := hm.trans_le p.2.1.2.1
  exact (add_pos a b).ne'

/-- Step 4: the watched quantity `(u - v)²` falls if `u ≠ v`. -/
lemma falls {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    ((u + v) / 2 - 2 * u * v / (u + v)) ^ 2 < (u - v) ^ 2 := by
  have hs : 0 < u + v := add_pos hu hv
  have hd : 0 < (u - v) ^ 2 := by have := sub_ne_zero.mpr hne; positivity
  have e : ((u + v) / 2 - 2 * u * v / (u + v)) ^ 2 = (u - v) ^ 4 / (4 * (u + v) ^ 2) := by
    rw [difference_step hu hv, div_pow]; ring
  have hlt : (u - v) ^ 2 < (u + v) ^ 2 := by nlinarith [mul_pos hu hv]
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hd hd, mul_lt_mul_of_pos_left hlt hd]

/-- In the compact set the only point with `u = v` is `(√P, √P)`. -/
lemma diagonal {m M P : ℝ} (hm : 0 < m) {p : ℝ × ℝ} (hp : p ∈ box m M P) (h : p.1 = p.2) :
    p = (√P, √P) := by
  have h0 : 0 ≤ p.1 := hm.le.trans hp.1.1.1
  have h1 : √P = p.1 := by rw [← hp.2, ← h, Real.sqrt_mul_self h0]
  exact Prod.ext h1.symm (h.symm.trans h1.symm)

/-- Step 4, for the map on the compact set. -/
lemma orbit_tendsto {m : ℝ} (M P : ℝ) (hm : 0 < m) (x : box m M P) :
    Tendsto (fun n => ((T M P hm)^[n] x : ℝ × ℝ)) atTop (𝓝 (√P, √P)) := by
  have : CompactSpace (box m M P) := isCompact_iff_compactSpace.mp (box_compact m M P)
  have pos : ∀ y : box m M P, 0 < (y : ℝ × ℝ).1 ∧ 0 < (y : ℝ × ℝ).2 := fun y =>
    ⟨hm.trans_le y.2.1.1.1, hm.trans_le y.2.1.2.1⟩
  -- a point with `u = v` is fixed
  have fix : ∀ y : box m M P, (y : ℝ × ℝ).1 = (y : ℝ × ℝ).2 → T M P hm y = y := by
    intro y hy
    have h0 := (pos y).2
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change ((y : ℝ × ℝ).1 + (y : ℝ × ℝ).2) / 2 = _
      rw [hy]; ring
    · change 2 * (y : ℝ × ℝ).1 * (y : ℝ × ℝ).2 / ((y : ℝ × ℝ).1 + (y : ℝ × ℝ).2) = _
      rw [hy]; field_simp; norm_num
  let V : box m M P → ℝ := fun y => ((y : ℝ × ℝ).1 - (y : ℝ × ℝ).2) ^ 2
  have hV : Continuous V := ((continuous_fst.comp continuous_subtypeVal).sub
    (continuous_snd.comp continuous_subtypeVal)).pow 2
  have fall : ∀ y : box m M P, (y : ℝ × ℝ).1 ≠ (y : ℝ × ℝ).2 → V (T M P hm y) < V y :=
    fun y hy => falls (pos y).1 (pos y).2 hy
  have hlt : ∀ y, T M P hm y ≠ y → V (T M P hm y) < V y := fun y hy =>
    fall y fun h => hy (fix y h)
  have hle : ∀ y, V (T M P hm y) ≤ V y := fun y => by
    by_cases h : T M P hm y = y
    · rw [h]
    · exact (hlt y h).le
  -- a fixed point has `u = v`, so there is only one
  have only : ∀ y, T M P hm y = y → (y : ℝ × ℝ) = (√P, √P) := fun y hy => by
    refine diagonal hm y.2 ?_
    by_contra h
    exact absurd (fall y h) (by rw [hy]; exact lt_irrefl _)
  have hfin : ∀ c : ℝ, {y | T M P hm y = y ∧ V y = c}.Finite := fun c =>
    Set.Subsingleton.finite fun y hy z hz =>
      Subtype.ext ((only y hy.1).trans (only z hz.1).symm)
  obtain ⟨p, hp, hlim⟩ := (WatchedQuantity.watched_quantity (T_continuous M P hm) hV hle x).2
    inferInstance hlt hfin
  rw [← only p hp]
  exact (continuous_subtypeVal.tendsto p).comp hlim

/-- `top.orbits.two-means.proof`, all parts of `top.orbits.two-means`. -/
theorem two_means (a b : ℕ → ℝ) (ha0 : 0 < a 0) (hb0 : 0 < b 0)
    (ha : ∀ n, a (n + 1) = (a n + b n) / 2)
    (hb : ∀ n, b (n + 1) = 2 * a n * b n / (a n + b n)) :
    ((∀ n, a n * b n = a 0 * b 0) ∧ Tendsto a atTop (𝓝 √(a 0 * b 0)) ∧
      Tendsto b atTop (𝓝 √(a 0 * b 0))) ∧
    ∀ n, (min (a n) (b n) ≤ √(a 0 * b 0) ∧ √(a 0 * b 0) ≤ max (a n) (b n)) ∧
      0 ≤ a (n + 1) - b (n + 1) ∧
      a (n + 1) - b (n + 1) = (a n - b n) ^ 2 / (2 * (a n + b n)) ∧
      (a n - b n) ^ 2 / (2 * (a n + b n)) ≤ (a n - b n) ^ 2 / (4 * √(a 0 * b 0)) := by
  -- Step 1
  have pos : ∀ n, 0 < a n ∧ 0 < b n := by
    intro n
    induction n with
    | zero => exact ⟨ha0, hb0⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [ha, hb]; exact ⟨by positivity, by positivity⟩
  have prod : ∀ n, a n * b n = a 0 * b 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [ha, hb, product_step (pos n).1 (pos n).2, ih]
  -- Step 2
  have diff : ∀ n, a (n + 1) - b (n + 1) = (a n - b n) ^ 2 / (2 * (a n + b n)) := fun n => by
    rw [ha, hb, difference_step (pos n).1 (pos n).2]
  -- Steps 3 and 4
  have hm : 0 < min (a 0) (b 0) := lt_min ha0 hb0
  let x : box (min (a 0) (b 0)) (max (a 0) (b 0)) (a 0 * b 0) :=
    ⟨(a 0, b 0), ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩, rfl⟩
  have orb : ∀ n, ((T _ _ hm)^[n] x : ℝ × ℝ) = (a n, b n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change F ((T _ _ hm)^[n] x : ℝ × ℝ) = _
      rw [ih, ha, hb]; rfl
  have lim := orbit_tendsto _ _ hm x
  simp only [orb] at lim
  -- Step 5
  have hP : 0 < √(a 0 * b 0) := Real.sqrt_pos.mpr (mul_pos ha0 hb0)
  have hsq : √(a 0 * b 0) * √(a 0 * b 0) = a 0 * b 0 := Real.mul_self_sqrt (mul_pos ha0 hb0).le
  refine ⟨⟨prod, (continuous_fst.tendsto _).comp lim, (continuous_snd.tendsto _).comp lim⟩,
    fun n => ⟨⟨?_, ?_⟩, ?_, diff n, ?_⟩⟩
  · by_contra h
    obtain ⟨h1, h2⟩ := lt_min_iff.mp (not_le.mp h)
    have := mul_lt_mul'' h1 h2 hP.le hP.le
    rw [prod n, hsq] at this
    exact lt_irrefl _ this
  · by_contra h
    obtain ⟨h1, h2⟩ := max_lt_iff.mp (not_le.mp h)
    have := mul_lt_mul'' h1 h2 (pos n).1.le (pos n).2.le
    rw [prod n, hsq] at this
    exact lt_irrefl _ this
  · obtain ⟨h1, h2⟩ := pos n
    rw [diff n]; positivity
  · obtain ⟨h1, h2⟩ := pos n
    have h3 : 2 * √(a 0 * b 0) ≤ a n + b n := by
      rw [← prod n, Real.sqrt_mul h1.le]
      nlinarith [sq_nonneg (√(a n) - √(b n)), Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

end Arche.Lessons.Next.N14Orbits.TwoMeans
