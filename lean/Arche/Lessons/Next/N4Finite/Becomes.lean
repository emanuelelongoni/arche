import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic
import Arche.Lessons.Next.N4Finite.NewPoint

/-! Four spaces and one new point (`x.top.finite.what-becomes`). The space `Plus X` with its topology is
the one of `top.finite.new-point`. -/

namespace Arche.Lessons.Next.N4Finite.Becomes

open Set Topology Arche.Lessons.Next.N4Finite.NewPoint Arche.Lessons.Next.N4Finite.NewPoint.Plus

universe u v

/-- The remark before Step 1, from part (d) of `top.finite.new-point`: it is enough to find a compact
Hausdorff space `Y` with a point `p` such that `Y \ {p}` is homeomorphic to `X`. -/
theorem recognise {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] (p : Y) (e : X ≃ₜ {y : Y // y ≠ p}) :
    ∃ H : Plus X ≃ₜ Y, H inf = p ∧ ∀ x, H (old x) = e x := by
  have hj : IsEmbedding fun x => (e x : Y) := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hr : range (fun x => (e x : Y)) = {p}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).2
    · exact fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩
  exact ⟨((new_point X).2.2.2.1 Y p _ hj hr).homeomorph, rfl, fun _ => rfl⟩

/-! ### Step 1. The half-open interval -/

/-- `[0,1] \ {1} = [0,1)`. -/
def intervalHomeo : Ico (0 : ℝ) 1 ≃ₜ {y : Icc (0 : ℝ) 1 // y ≠ ⟨1, by simp⟩} where
  toFun x := ⟨⟨x, x.2.1, x.2.2.le⟩, fun h => x.2.2.ne (congrArg Subtype.val h)⟩
  invFun y := ⟨y.1, y.1.2.1, lt_of_le_of_ne y.1.2.2 fun h => y.2 (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Part (a). -/
theorem interval : ∃ H : Plus (Ico (0 : ℝ) 1) ≃ₜ Icc (0 : ℝ) 1,
    (H inf : ℝ) = 1 ∧ ∀ x, (H (old x) : ℝ) = x := by
  obtain ⟨H, h1, h2⟩ := recognise _ intervalHomeo
  exact ⟨H, by rw [h1], fun x => by rw [h2]; rfl⟩

/-! ### Step 2. Two lines -/

/-- `ℝ × {0,1}` as a subspace of the plane. -/
def TwoLines : Set (ℝ × ℝ) := {q | q.2 = 0 ∨ q.2 = 1}

/-- The circle with radius `1` around `(c, 0)`. -/
def circle (c : ℝ) : Set (ℝ × ℝ) := {q | (q.1 - c) ^ 2 + q.2 ^ 2 = 1}

/-- The union of the circles with radius `1` around `(1, 0)` and `(-1, 0)`. -/
def TwoCircles : Set (ℝ × ℝ) := circle 1 ∪ circle (-1)

/-- The first circle lies where the first coordinate is at least `0`, the second where it is at most
`0`, and `(0,0)` is the only point of either with first coordinate `0`. -/
theorem circles_position :
    (∀ q ∈ circle 1, 0 ≤ q.1) ∧ (∀ q ∈ circle (-1), q.1 ≤ 0) ∧
      ∀ q ∈ TwoCircles, q.1 = 0 → q = (0, 0) := by
  refine ⟨fun q (h : _ = _) => by nlinarith [sq_nonneg q.2], fun q (h : _ = _) => by
    nlinarith [sq_nonneg q.2], ?_⟩
  rintro ⟨x, y⟩ h (rfl : x = 0)
  have : y ^ 2 = 0 := by
    rcases h with h | h <;> simp only [circle, mem_ofPred_eq] at h <;> linarith
  simp [pow_eq_zero_iff] at this
  simp [this]

/-- The two circles have only `(0,0)` in common. -/
theorem circles_inter : circle 1 ∩ circle (-1) = {(0, 0)} := by
  ext q
  constructor
  · rintro ⟨h1, h2⟩
    exact circles_position.2.2 q (.inl h1)
      (le_antisymm (circles_position.2.1 q h2) (circles_position.1 q h1))
  · rintro rfl
    constructor <;> simp [circle]

/-- The set `Y` is closed and bounded in the plane, so it is compact. -/
theorem isCompact_twoCircles : IsCompact TwoCircles := by
  have hc : ∀ c, IsClosed (circle c) := fun c => isClosed_eq (by fun_prop) (by fun_prop)
  refine (isCompact_Icc (a := ((-2, -1) : ℝ × ℝ)) (b := (2, 1))).of_isClosed_subset
    ((hc _).union (hc _)) ?_
  rintro ⟨x, y⟩ h
  rcases h with h | h <;> simp only [circle, mem_ofPred_eq] at h <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith [sq_nonneg y, sq_nonneg (y - 1),
      sq_nonneg (y + 1), sq_nonneg (x - 1), sq_nonneg (x + 1)]

instance : CompactSpace TwoCircles := isCompact_iff_compactSpace.1 isCompact_twoCircles

/-- The point `(0,0)` of the two circles. -/
def node : TwoCircles := ⟨(0, 0), .inl (by simp [circle])⟩

theorem fst_ne_zero {q : TwoCircles} (h : q ≠ node) : q.1.1 ≠ 0 := fun h0 =>
  h (Subtype.ext (circles_position.2.2 _ q.2 h0))

/-- In `Y \ {p}` each of the two punctured circles is open: it is the part with a positive or with a
negative first coordinate. -/
theorem punctured_open :
    IsOpen {q : {q : TwoCircles // q ≠ node} | q.1.1 ∈ circle 1} ∧
      IsOpen {q : {q : TwoCircles // q ≠ node} | q.1.1 ∈ circle (-1)} := by
  have h1 : {q : {q : TwoCircles // q ≠ node} | q.1.1 ∈ circle 1} = {q | 0 < q.1.1.1} := by
    ext q
    have hq := fst_ne_zero q.2
    exact ⟨fun h => lt_of_le_of_ne (circles_position.1 _ h) hq.symm, fun h =>
      q.1.2.resolve_right fun h' => absurd (circles_position.2.1 _ h') (not_le.2 h)⟩
  have h2 : {q : {q : TwoCircles // q ≠ node} | q.1.1 ∈ circle (-1)} = {q | q.1.1.1 < 0} := by
    ext q
    have hq := fst_ne_zero q.2
    exact ⟨fun h => lt_of_le_of_ne (circles_position.2.1 _ h) hq, fun h =>
      q.1.2.resolve_left fun h' => absurd (circles_position.1 _ h') (not_le.2 h)⟩
  rw [h1, h2]
  exact ⟨isOpen_lt (by fun_prop) (by fun_prop), isOpen_lt (by fun_prop) (by fun_prop)⟩

/-- The point of the circle around `(c, 0)`, `c = 1` or `c = -1`, that the projection from `(0,0)` to the
vertical line through `(c, 0)` sends to `(c, t)`. -/
noncomputable def onCircle (c t : ℝ) : ℝ × ℝ := (2 * c / (1 + t ^ 2), 2 * t / (1 + t ^ 2))

theorem onCircle_mem {c : ℝ} (hc : c ^ 2 = 1) (t : ℝ) : onCircle c t ∈ circle c := by
  have : 1 + t ^ 2 ≠ 0 := by positivity
  simp only [circle, onCircle, mem_ofPred_eq]
  field_simp
  linear_combination (t ^ 2 - 1) ^ 2 * hc

/-- The projection of a circle without `(0,0)` to a line is inverse to `onCircle`. -/
theorem onCircle_proj {c : ℝ} (hc : c ^ 2 = 1) {q : ℝ × ℝ} (hq : q ∈ circle c) (h0 : q.1 ≠ 0) :
    onCircle c (c * q.2 / q.1) = q := by
  obtain ⟨x, y⟩ := q
  simp only [circle, mem_ofPred_eq] at hq h0
  have hs : x ^ 2 + y ^ 2 = 2 * c * x := by linear_combination hq - hc
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hd : 1 + (c * y / x) ^ 2 = 2 * c / x := by
    field_simp
    linear_combination hs + y ^ 2 * hc
  simp only [onCircle, hd]
  ext <;> field_simp

theorem proj_onCircle {c : ℝ} (hc : c ^ 2 = 1) (t : ℝ) :
    c * (onCircle c t).2 / (onCircle c t).1 = t := by
  have : 1 + t ^ 2 ≠ 0 := by positivity
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  simp only [onCircle]
  field_simp

/-- The line at height `s` goes to the circle around `(1 - 2s, 0)`. -/
theorem line_sq (q : TwoLines) : (1 - 2 * q.1.2) ^ 2 = 1 := by
  rcases q.2 with h | h <;> rw [h] <;> norm_num

open Classical in
/-- The number of the line that belongs to a point: `0` on the first circle, `1` on the second. -/
noncomputable def side (q : {q : TwoCircles // q ≠ node}) : ℝ := if q.1.1 ∈ circle 1 then 0 else 1

theorem side_spec (q : {q : TwoCircles // q ≠ node}) :
    q.1.1 ∈ circle (1 - 2 * side q) ∧ (side q = 0 ∨ side q = 1) := by
  unfold side
  split_ifs with h
  · exact ⟨by simpa using h, .inl rfl⟩
  · refine ⟨?_, .inr rfl⟩
    rw [show (1 - 2 * 1 : ℝ) = -1 by norm_num]
    exact q.1.2.resolve_left h

/-- `side` is continuous since both punctured circles are open. -/
theorem side_continuous : Continuous side := by
  classical
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun q => ?_)
  by_cases h : q.1.1 ∈ circle 1
  · exact ⟨_, punctured_open.1, h, fun r (hr : r.1.1 ∈ circle 1) => by simp [side, h, hr]⟩
  · refine ⟨_, punctured_open.2, q.1.2.resolve_left h, fun r (hr : r.1.1 ∈ circle (-1)) => ?_⟩
    have hr' : r.1.1 ∉ circle 1 := fun h' =>
      r.2 (Subtype.ext (circles_inter.subset ⟨h', hr⟩))
    simp [side, h, hr']

theorem onCircle_fst_ne {c : ℝ} (hc : c ^ 2 = 1) (t : ℝ) : (onCircle c t).1 ≠ 0 := by
  have : 1 + t ^ 2 ≠ 0 := by positivity
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  simp [onCircle, this, hc0]

/-- `Y \ {p}` is homeomorphic to two separate lines. -/
noncomputable def linesHomeo : TwoLines ≃ₜ {q : TwoCircles // q ≠ node} where
  toFun q := ⟨⟨onCircle (1 - 2 * q.1.2) q.1.1, by
      have := onCircle_mem (line_sq q) q.1.1
      rcases q.2 with h | h
      · left; simpa [h] using this
      · right; rw [h] at this ⊢; convert this using 2; norm_num⟩,
    fun h => onCircle_fst_ne (line_sq q) q.1.1 (congrArg (fun z => z.1.1) h)⟩
  invFun q := ⟨((1 - 2 * side q) * q.1.1.2 / q.1.1.1, side q), (side_spec q).2⟩
  left_inv q := by
    have hs : ∀ r : {q : TwoCircles // q ≠ node}, r.1.1 = onCircle (1 - 2 * q.1.2) q.1.1 →
        side r = q.1.2 := by
      intro r hr
      have hm := onCircle_mem (line_sq q) q.1.1
      rw [← hr] at hm
      rcases q.2 with h | h
      · rw [h] at hm ⊢
        simp only [mul_zero, sub_zero] at hm
        simp [side, hm]
      · rw [h] at hm ⊢
        rw [show (1 - 2 * 1 : ℝ) = -1 by norm_num] at hm
        have hr' : r.1.1 ∉ circle 1 := fun h' =>
          r.2 (Subtype.ext (circles_inter.subset ⟨h', hm⟩))
        simp [side, hr']
    refine Subtype.ext (Prod.ext ?_ (hs _ rfl))
    dsimp only
    rw [hs _ rfl]
    exact proj_onCircle (line_sq q) _
  right_inv q := by
    have hc : (1 - 2 * side q) ^ 2 = 1 := by
      rcases (side_spec q).2 with h | h <;> rw [h] <;> norm_num
    exact Subtype.ext (Subtype.ext (onCircle_proj hc (side_spec q).1 (fst_ne_zero q.2)))
  continuous_toFun := by
    have h : ∀ q : TwoLines, 1 + q.1.1 ^ 2 ≠ 0 := fun q => by positivity
    unfold onCircle
    have hd : Continuous fun q : TwoLines => 1 + q.1.1 ^ 2 := by fun_prop
    have h1 : Continuous fun q : TwoLines => 2 * (1 - 2 * q.1.2) := by fun_prop
    have h2 : Continuous fun q : TwoLines => 2 * q.1.1 := by fun_prop
    exact Continuous.subtype_mk (Continuous.subtype_mk ((h1.div hd h).prodMk (h2.div hd h)) _) _
  continuous_invFun := by
    have hs := side_continuous
    have h1 : Continuous fun q : {q : TwoCircles // q ≠ node} => (1 - 2 * side q) * q.1.1.2 := by
      fun_prop
    have h2 : Continuous fun q : {q : TwoCircles // q ≠ node} => q.1.1.1 := by fun_prop
    exact Continuous.subtype_mk ((h1.div h2 fun q => fst_ne_zero q.2).prodMk hs) _

/-- Part (b). The new point becomes the common point, and each line one circle without it. -/
theorem twoLines : ∃ H : Plus TwoLines ≃ₜ TwoCircles, (H inf : ℝ × ℝ) = (0, 0) ∧
    ∀ q : TwoLines, (H (old q) : ℝ × ℝ) = onCircle (1 - 2 * q.1.2) q.1.1 := by
  obtain ⟨H, h1, h2⟩ := recognise _ linesHomeo
  exact ⟨H, by rw [h1]; rfl, fun x => by rw [h2]; rfl⟩

/-! ### Step 3. The natural numbers -/

/-- `{0} ∪ {1, 1/2, 1/3, …}`. -/
def Fractions : Set ℝ := {0} ∪ {y | ∃ n : ℕ, 1 ≤ n ∧ y = 1 / n}

/-- Two different fractions `1/n`, `1/m` have at least the distance `1/(n(n+1))`. -/
theorem gap {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : m ≠ n) :
    1 / ((n : ℝ) * (n + 1)) ≤ |1 / (m : ℝ) - 1 / n| := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    refine le_trans ?_ (le_abs_self _)
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ n * (n + 1)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - m)]
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      (by linarith : (0 : ℝ) ≤ m - (n + 1))]

/-- `Y` is closed: near a point `y < 0` there is nothing, and near `y > 0` only finitely many `1/n`.
It is also bounded, so it is compact. -/
theorem isCompact_fractions : IsCompact Fractions := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro y hy
    have hy0 : y ≠ 0 := fun h => hy (.inl h)
    rcases lt_or_gt_of_ne hy0 with h | h
    · refine ⟨-y, by linarith, fun z hz hzF => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
      have : 0 ≤ z := by
        rcases hzF with rfl | ⟨n, -, rfl⟩
        · exact le_rfl
        · positivity
      linarith
    · -- the finitely many `1/n` that are at least `y/2`
      have hfin : ({z | ∃ n : ℕ, 1 ≤ n ∧ z = 1 / (n : ℝ) ∧ y / 2 ≤ z}).Finite := by
        refine ((finite_le_nat ⌊2 / y⌋₊).image fun n : ℕ => 1 / (n : ℝ)).subset ?_
        rintro z ⟨n, hn, rfl, hz⟩
        refine ⟨n, Nat.le_floor ?_, rfl⟩
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [le_div_iff₀ hn'] at hz
        rw [le_div_iff₀ h]
        linarith
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl y
        fun ⟨n, hn, h1, _⟩ => hy (.inr ⟨n, hn, h1⟩)
      refine ⟨min δ (y / 2), by positivity, fun z hz hzF => ?_⟩
      have hz1 := hb (Metric.ball_subset_ball (min_le_left _ _) hz)
      have hz2 := Metric.ball_subset_ball (min_le_right _ _) hz
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz2
      rcases hzF with rfl | ⟨n, hn, rfl⟩
      · linarith
      · exact hz1 ⟨n, hn, rfl, by linarith⟩
  · rintro y (rfl | ⟨n, hn, rfl⟩)
    · simp
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨by positivity, by rw [div_le_one (by positivity)]; exact hn'⟩

instance : CompactSpace Fractions := isCompact_iff_compactSpace.1 isCompact_fractions

/-- The point `0` of `Y`. -/
def zero : Fractions := ⟨0, .inl rfl⟩

theorem exists_eq (y : {y : Fractions // y ≠ zero}) : ∃ n : ℕ, 1 ≤ n ∧ (y.1 : ℝ) = 1 / n :=
  y.1.2.resolve_left fun h => y.2 (Subtype.ext h)

/-- In `Y \ {0}` each point is open. -/
instance : DiscreteTopology {y : Fractions // y ≠ zero} := by
  refine discreteTopology_iff_isOpen_singleton.2 fun y => Metric.isOpen_iff.2 ?_
  rintro _ rfl
  rename_i y
  obtain ⟨n, hn, hy⟩ := exists_eq y
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨1 / ((n : ℝ) * (n + 1)), by positivity, fun z hz => ?_⟩
  obtain ⟨m, hm, hz'⟩ := exists_eq z
  have hd : |1 / (m : ℝ) - 1 / n| < 1 / ((n : ℝ) * (n + 1)) := by
    rw [← hz', ← hy, ← Real.dist_eq]; exact hz
  by_cases hmn : m = n
  · exact Subtype.ext (Subtype.ext (by rw [hz', hy, hmn]))
  · exact absurd (gap hn hm hmn) (not_le.2 hd)

/-- The map `n ↦ 1/n` from `{1, 2, 3, …}` to `Y \ {0}`. -/
noncomputable def fraction (n : {n : ℕ // 1 ≤ n}) : {y : Fractions // y ≠ zero} :=
  ⟨⟨1 / (n.1 : ℝ), .inr ⟨n.1, n.2, rfl⟩⟩, fun h => by
    have h' : 1 / (n.1 : ℝ) = 0 := congrArg Subtype.val h
    have h0 : n.1 = 0 := by simpa using h'
    have := n.2
    omega⟩

theorem fraction_bijective : Function.Bijective fraction := by
  constructor
  · intro n m h
    have h' : 1 / (n.1 : ℝ) = 1 / (m.1 : ℝ) := congrArg (fun z => (z.1 : ℝ)) h
    exact Subtype.ext (by simpa using h')
  · intro y
    obtain ⟨n, hn, hy⟩ := exists_eq y
    exact ⟨⟨n, hn⟩, Subtype.ext (Subtype.ext hy.symm)⟩

/-- `n ↦ 1/n` is a homeomorphism, since in both spaces all subsets are open. -/
noncomputable def natHomeo : {n : ℕ // 1 ≤ n} ≃ₜ {y : Fractions // y ≠ zero} :=
  (Equiv.ofBijective fraction fraction_bijective).toHomeomorphOfDiscrete

/-- Part (c). -/
theorem naturals : ∃ H : Plus {n : ℕ // 1 ≤ n} ≃ₜ Fractions, (H inf : ℝ) = 0 ∧
    ∀ n : {n : ℕ // 1 ≤ n}, (H (old n) : ℝ) = 1 / (n.1 : ℝ) := by
  obtain ⟨H, h1, h2⟩ := recognise _ natHomeo
  exact ⟨H, by rw [h1]; rfl, fun x => by rw [h2]; rfl⟩

/-! ### Step 4. The rational numbers -/

/-- Step 4. A compact subset of `ℚ` contains no open set around a point `x`. In `ℝ` it is closed, so it
would contain a whole interval, and with it irrational numbers. -/
theorem no_open_in_compact {K U : Set ℚ} (hK : IsCompact K) (hU : IsOpen U) {x : ℚ} (hx : x ∈ U) :
    ¬ U ⊆ K := by
  intro hUK
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have hcl : IsClosed ((fun q : ℚ => (q : ℝ)) '' K) :=
    (hK.image Rat.continuous_coe_real).isClosed
  -- all rational numbers of the interval are in `K`
  have hrat : Ioo (x - r : ℝ) (x + r) ∩ range (fun q : ℚ => (q : ℝ)) ⊆
      (fun q : ℚ => (q : ℝ)) '' K := by
    rintro _ ⟨hq, q, rfl⟩
    refine ⟨q, hUK (hrU ?_), rfl⟩
    rw [Metric.mem_ball, Rat.dist_eq, abs_lt]
    constructor <;> linarith [hq.1, hq.2]
  -- so the whole interval is
  have hall : Ioo (x - r : ℝ) (x + r) ⊆ (fun q : ℚ => (q : ℝ)) '' K :=
    (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans
      (closure_minimal hrat hcl)
  obtain ⟨t, ht, h1, h2⟩ := exists_irrational_btwn (show (x - r : ℝ) < x + r by linarith)
  obtain ⟨q, -, hq⟩ := hall ⟨h1, h2⟩
  exact ht ⟨q, hq⟩

/-- Part (d), the first half, for any point `x` in the place of `0`. -/
theorem rationals_meet (x : ℚ) {A B : Set (Plus ℚ)} (hA : IsOpen A) (hB : IsOpen B)
    (hi : inf ∈ A) (hx : old x ∈ B) : (A ∩ B).Nonempty := by
  obtain ⟨K, hK, rfl⟩ := PlusOpen.of_inf hA hi
  obtain ⟨q, hq, hqK⟩ := not_subset.1 (no_open_in_compact hK (PlusOpen.trace hB) hx)
  exact ⟨old q, by simpa [old_injective.mem_set_image] using hqK, hq⟩

/-- `x.top.finite.what-becomes.solution`: all four parts. In (d) the missing hypothesis is that every
point has a compact neighbourhood: no point of `ℚ` has one, and `ℚ*` is not a Hausdorff space. -/
theorem what_becomes :
    (∃ H : Plus (Ico (0 : ℝ) 1) ≃ₜ Icc (0 : ℝ) 1,
      (H inf : ℝ) = 1 ∧ ∀ x, (H (old x) : ℝ) = x) ∧
    (circle 1 ∩ circle (-1) = {(0, 0)} ∧ ∃ H : Plus TwoLines ≃ₜ ↥(circle 1 ∪ circle (-1)),
      (H inf : ℝ × ℝ) = (0, 0) ∧
      ∀ q : TwoLines, (H (old q) : ℝ × ℝ) = onCircle (1 - 2 * q.1.2) q.1.1) ∧
    (∃ H : Plus {n : ℕ // 1 ≤ n} ≃ₜ ↥({0} ∪ {y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ y = 1 / n}),
      (H inf : ℝ) = 0 ∧ ∀ n, (H (old n) : ℝ) = 1 / (n.1 : ℝ)) ∧
    (∀ A B : Set (Plus ℚ), IsOpen A → IsOpen B → inf ∈ A → old 0 ∈ B → (A ∩ B).Nonempty) ∧
    (∀ x : ℚ, ¬ ∃ K : Set ℚ, IsCompact K ∧ ∃ U : Set ℚ, IsOpen U ∧ x ∈ U ∧ U ⊆ K) ∧
    ¬ T2Space (Plus ℚ) := by
  have hno : ∀ x : ℚ, ¬ ∃ K : Set ℚ, IsCompact K ∧ ∃ U : Set ℚ, IsOpen U ∧ x ∈ U ∧ U ⊆ K :=
    fun x ⟨_, hK, _, hU, hx, hUK⟩ => no_open_in_compact hK hU hx hUK
  exact ⟨interval, ⟨circles_inter, twoLines⟩, naturals,
    fun _ _ hA hB hi h0 => rationals_meet 0 hA hB hi h0, hno,
    fun h => hno 0 ((new_point.{0, 0} ℚ).2.1.1 h 0)⟩

end Arche.Lessons.Next.N4Finite.Becomes
