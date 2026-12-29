import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Polygonal approximation relative to the endpoints. No closedness of the
obstacle set and no local finiteness of the bad directions are required. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Avoid

open Set Metric Filter Topology AffineMap
open scoped unitInterval

variable {A U : Set ℂ} {a b p q z : ℂ} {r : ℝ}

/-- The countable set of directions from p, as whole lines. -/
def Clear (A : Set ℂ) (p q : ℂ) := ∀ c ∈ A, q ∉ line[ℝ, p, c]

lemma Clear.outside (h : Clear A p q) : q ∉ A :=
  fun hc => h q hc (right_mem_affineSpan_pair _ _ _)

/-- Step 1. In fact the whole line through the two points is safe. -/
lemma Clear.safe (h : Clear A p q) (hp : p ∉ A) (hz : z ∈ line[ℝ, p, q]) : z ∉ A := by
  intro bad
  have ne : z ≠ p := fun e => hp (e ▸ bad)
  apply h z bad
  rw [affineSpan_pair_eq_of_right_mem_of_ne hz ne]
  exact right_mem_affineSpan_pair _ _ _

/-- Step 2. Starting with any intersection on the circle, the only other
possible point is the second intersection in the direction of the line. -/
lemma two (z : ℂ) (r : ℝ) (p q : ℂ) :
    (sphere z r ∩ (line[ℝ, p, q] : Set ℂ)).Countable := by
  let s : EuclideanGeometry.Sphere ℂ := ⟨z, r⟩
  rcases (sphere z r ∩ (line[ℝ, p, q] : Set ℂ)).eq_empty_or_nonempty with h | ⟨x, hx, hx'⟩
  · rw [h]; exact countable_empty
  obtain ⟨w, hw⟩ : ∃ w, line[ℝ, x, w] = line[ℝ, p, q] := by
    rcases eq_or_ne x p with rfl | ne
    · exact ⟨q, rfl⟩
    · exact ⟨p, by rw [Set.pair_comm x p, affineSpan_pair_eq_of_right_mem_of_ne hx' ne]⟩
  refine ((finite_singleton (s.secondInter x (w -ᵥ x))).insert x).countable.mono ?_
  rintro y ⟨hy, hy'⟩
  have hline : y ∈ line[ℝ, x, w] := hw.symm ▸ (show y ∈ line[ℝ, p, q] from hy')
  exact (EuclideanGeometry.Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
    (s := s) hx hline).mpr hy

lemma circle (hr : 0 < r) : ¬ (sphere z r).Countable := by
  intro h
  have l : z - (r : ℂ) ∈ sphere z r := by
    simp [sub_right_comm z, abs_of_pos hr]
  have u : z + (r : ℂ) ∈ sphere z r := by
    simp [abs_of_pos hr]
  have sub := (isPreconnected_sphere (by simp) z r).intermediate_value l u
    Complex.continuous_re.continuousOn
  obtain ⟨v, hv, hl, hu⟩ := ((h.image Complex.re).dense_compl ℝ).exists_mem_open
    (isOpen_Ioo (a := z.re - r) (b := z.re + r)) ⟨z.re, by constructor <;> linarith⟩
  apply hv
  apply sub
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re]
  exact ⟨hl.le, hu.le⟩

lemma corner (hA : A.Countable) (hr : 0 < r) (z p b : ℂ) :
    ∃ q ∈ ball z r, Clear A p q ∧ Clear A b q := by
  let S := sphere z (r/2)
  let bad (w : ℂ) := ⋃ c ∈ A, S ∩ (line[ℝ, w, c] : Set ℂ)
  have hc (w : ℂ) : (bad w).Countable := hA.biUnion fun c _ => two _ _ _ _
  have nsub : ¬ S ⊆ bad p ∪ bad b :=
    fun sub => circle (half_pos hr) (((hc p).union (hc b)).mono sub)
  obtain ⟨q, hq, avoid⟩ := Set.not_subset.mp nsub
  have free (w : ℂ) (hw : q ∉ bad w) : Clear A w q :=
    fun c h l => hw (mem_iUnion₂.mpr ⟨c, h, hq, l⟩)
  exact ⟨q, (mem_sphere.mp hq).trans_lt (half_lt_self hr),
    free p (fun h => avoid (.inl h)), free b (fun h => avoid (.inr h))⟩

/-! ### Step 3. Perturb vertices on an equally spaced subdivision. -/

variable {k i j : ℕ}

def node (k i : ℕ) : I := projIcc 0 1 zero_le_one ((i : ℝ) / k)

lemma node_eq (hk : 0 < k) (hi : i ≤ k) : (node k i : ℝ) = (i : ℝ) / k := by
  have pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have h : (i : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one pos).mpr (by exact_mod_cast hi)⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)

def block (k i : ℕ) := {t : I | (t : ℝ) * k ∈ Icc (i : ℝ) (i + 1)}

lemma vertices (γ : I → ℂ) (hA : A.Countable) (ha : γ 0 ∉ A) (hb : γ 1 ∉ A)
    (hk : 2 ≤ k) (hr : 0 < r) :
    ∃ p : ℕ → ℂ, p 0 = γ 0 ∧ p k = γ 1 ∧
      (∀ i ≤ k, dist (p i) (γ (node k i)) < r) ∧
      ∀ i < k, ∀ z ∈ line[ℝ, p i, p (i+1)], z ∉ A := by
  choose next hn using fun i x => corner hA hr (γ (node k i)) x (γ 1)
  let p : ℕ → ℂ := Nat.rec (γ 0) fun i x => if i + 1 = k then γ 1 else next (i+1) x
  have succ (i : ℕ) (h : i+1 ≠ k) : p (i+1) = next (i+1) (p i) := ite_eq_right h
  have pos : 0 < k := by omega
  have last : p k = γ 1 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [hj]
    exact ite_eq_left hj.symm
  have out (i : ℕ) (hi : i < k) : p i ∉ A := by
    cases i with
    | zero => exact ha
    | succ i =>
      rw [succ _ hi.ne]
      exact (hn _ _).2.1.outside
  refine ⟨p, rfl, last, fun i hi => ?_, fun i hi z hz => ?_⟩
  · rcases hi.eq_or_lt with rfl | lt
    · have h : node i i = 1 := Subtype.ext ((node_eq pos le_rfl).trans
        (div_self (Nat.cast_ne_zero.mpr pos.ne')))
      simpa only [last, h, dist_self] using hr
    cases i with
    | zero =>
      have h : node k 0 = 0 := Subtype.ext ((node_eq pos (Nat.zero_le k)).trans (by simp))
      rw [h]; exact (dist_self _).trans_lt hr
    | succ i =>
      rw [succ _ lt.ne]
      exact (hn _ _).1
  · by_cases eq : i+1 = k
    · rw [eq, last, Set.pair_comm (p i)] at hz
      cases i with
      | zero => omega
      | succ i =>
        rw [succ _ hi.ne] at hz
        exact (hn _ _).2.2.safe hb hz
    · rw [succ i eq] at hz
      exact (hn _ _).2.1.safe (out i hi) hz

lemma covered (hk : 0 < k) (t : I) : ∃ i : Fin k, t ∈ block k i := by
  let u := (t : ℝ) * k
  have up : u ≤ k := mul_le_of_le_one_left (by positivity) t.2.2
  rcases up.eq_or_lt with h | h
  · refine ⟨⟨k - 1, by omega⟩, ?_⟩
    change u ∈ Icc ((k - 1 : ℕ) : ℝ) (((k - 1 : ℕ) : ℝ) + 1)
    rw [h, Nat.cast_sub hk, Nat.cast_one]
    constructor <;> linarith
  · have nonneg : 0 ≤ u := mul_nonneg t.2.1 (by positivity)
    have ht : ⌊u⌋₊ < k := by exact_mod_cast (Nat.floor_le nonneg).trans_lt h
    exact ⟨⟨_, ht⟩, Nat.floor_le nonneg, (Nat.lt_floor_add_one u).le⟩

def edge (p : ℕ → ℂ) (k i : ℕ) (t : I) :=
  lineMap (p i) (p (i+1)) ((t : ℝ) * k - i)

lemma edge_ordered (p : ℕ → ℂ) {t : I} (le : i ≤ j) (hi : t ∈ block k i)
    (hj : t ∈ block k j) : edge p k i t = edge p k j t := by
  rcases le.eq_or_lt with rfl | lt
  · rfl
  have v : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast lt
  have eq : j = i + 1 := by exact_mod_cast (hj.1.trans hi.2).antisymm v
  have e : (t : ℝ) * k = (i : ℝ) + 1 := hi.2.antisymm (v.trans hj.1)
  simp [edge, eq, e]

lemma paste (p : ℕ → ℂ) (hk : 0 < k) :
    ∃ δ : I → ℂ, Continuous δ ∧ ∀ i < k, EqOn δ (edge p k i) (block k i) := by
  choose pick hpick using covered hk
  let δ : I → ℂ := fun t => edge p k (pick t) t
  have eq (i : ℕ) (_ : i < k) : EqOn δ (edge p k i) (block k i) := by
    intro t ht
    rcases le_total (pick t).val i with le | le
    · exact edge_ordered p le (hpick t) ht
    · exact (edge_ordered p le ht (hpick t)).symm
  refine ⟨δ, continuous_iff_isClosed.mpr fun s hs => ?_, eq⟩
  have cover : δ ⁻¹' s = ⋃ i : Fin k, block k i ∩ (δ ⁻¹' s) := by
    ext t
    exact ⟨fun h => mem_iUnion.mpr ⟨pick t, hpick t, h⟩, fun h =>
      (mem_iUnion.mp h).choose_spec.2⟩
  rw [cover]
  refine isClosed_iUnion_of_finite fun i => ?_
  have c : Continuous (edge p k i) := by
    unfold edge
    simp only [lineMap_apply_module]
    fun_prop
  have h : ContinuousOn δ (block k i) := c.continuousOn.congr (eq i i.isLt)
  apply h.preimage_isClosed_of_isClosed _ hs
  exact isClosed_Icc.preimage (show Continuous (fun t : I => (t : ℝ) * k) by fun_prop)

lemma near (hk : 0 < k) {t : I} (ht : t ∈ block k i) (hi : i < k)
    (hj : j = i ∨ j = i+1) : dist (node k j) t ≤ 1 / k := by
  have pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have le : j ≤ k := by omega
  rw [Subtype.dist_eq, Real.dist_eq, node_eq hk le, div_sub' pos.ne', mul_comm (k : ℝ) (t : ℝ),
    abs_div, abs_of_pos pos, div_le_div_iff_of_pos_right pos]
  have h := ht.1
  have h' := ht.2
  rcases hj with rfl | rfl <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith

lemma stepSize (γ : I → ℂ) (hγ : Continuous γ) (hr : 0 < r) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ s t : I, dist s t ≤ 1 / k → dist (γ s) (γ t) < r := by
  obtain ⟨d, hd, small⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hγ) r hr
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  refine ⟨n + 2, by omega, fun _ _ e => small (e.trans_lt (lt_of_le_of_lt ?_ hn))⟩
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  linarith

lemma ends (p : ℕ → ℂ) (hk : 0 < k) {δ : I → ℂ}
    (e : ∀ i < k, EqOn δ (edge p k i) (block k i)) : δ 0 = p 0 ∧ δ 1 = p k := by
  constructor
  · rw [e 0 hk (by simp [block])]
    simp [edge]
  · have h : k - 1 + 1 = k := by omega
    have mem : (1 : I) ∈ block k (k-1) := by
      simp only [block, mem_ofPred_eq, mem_Icc, show ((1 : I) : ℝ) = 1 from rfl, one_mul, Nat.cast_sub hk,
        Nat.cast_one]
      constructor <;> linarith
    rw [e (k-1) (by omega) mem]
    simp [edge, Nat.cast_sub hk, h]

/-- A polygon, with an explicit finite uniform subdivision. On the i-th
closed interval it traverses the segment from p i to p (i+1) linearly. -/
def Polygon (f : I → ℂ) : Prop :=
  ∃ (k : ℕ) (p : ℕ → ℂ), 2 ≤ k ∧ ∀ i < k, EqOn f (edge p k i) (block k i)

lemma approx (γ : I → ℂ) (hγ : Continuous γ) (hA : A.Countable)
    (ha : γ 0 ∉ A) (hb : γ 1 ∉ A) (hr : 0 < r) :
    ∃ δ : I → ℂ, Continuous δ ∧ δ 0 = γ 0 ∧ δ 1 = γ 1 ∧ Polygon δ ∧
      ∀ t, δ t ∉ A ∧ dist (δ t) (γ t) < 2 * r := by
  obtain ⟨k, hk, small⟩ := stepSize γ hγ hr
  have pos : 0 < k := by omega
  obtain ⟨p, hp, hp', nearP, safe⟩ := vertices γ hA ha hb hk hr
  obtain ⟨δ, c, e⟩ := paste p pos
  obtain ⟨a, b⟩ := ends p pos e
  refine ⟨δ, c, a.trans hp, b.trans hp', ⟨k, p, hk, e⟩, fun t => ?_⟩
  obtain ⟨⟨i, hi⟩, ht⟩ := covered pos t
  change t ∈ block k i at ht
  have mem (j : ℕ) (hj : j = i ∨ j = i+1) : p j ∈ ball (γ t) (2 * r) := by
    have d := small _ _ (near pos ht hi hj)
    exact (dist_triangle _ (γ (node k j)) _).trans_lt
      ((add_lt_add (nearP j (by omega)) d).trans_eq (two_mul r).symm)
  rw [e i hi ht]
  refine ⟨safe i hi _ (lineMap_mem_affineSpan_pair _ _ _), ?_⟩
  apply (convex_ball (γ t) (2 * r)).lineMap_mem (mem i (.inl rfl)) (mem (i+1) (.inr rfl))
  exact ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩

/-- Step 4. We can make even the polygon as close as desired, and its
straight-line homotopy stays in U and fixes both ends, including for loops. -/
theorem avoidCountable (hU : IsOpen U) (hA : A.Countable) {a b : U}
    (γ : Path a b) (ha : (a : ℂ) ∉ A) (hb : (b : ℂ) ∉ A) {η : ℝ} (hη : 0 < η) :
    ∃ δ : Path a b, Polygon (fun t => (δ t : ℂ)) ∧
      (∀ t, (δ t : ℂ) ∉ A ∧ dist (δ t : ℂ) (γ t : ℂ) < η) ∧ γ.Homotopic δ := by
  let g : I → ℂ := fun t => γ t
  have c : Continuous g := continuous_subtypeVal.comp γ.continuous
  have g0 : g 0 = a := congrArg Subtype.val γ.source
  have g1 : g 1 = b := congrArg Subtype.val γ.target
  obtain ⟨ρ, hρ, sub⟩ := (isCompact_range c).exists_thickening_subset_open hU
    (range_subset_iff.mpr fun t => (γ t).2)
  obtain ⟨f, cf, e0, e1, pg, close⟩ := approx g c hA (by rwa [g0]) (by rwa [g1])
    (half_pos (lt_min hρ hη))
  have small (t : I) : dist (f t) (g t) < min ρ η := by
    simpa only [two_mul, add_halves] using (close t).2
  have within (t : I) : ball (g t) ρ ⊆ U :=
    fun _ h => sub (mem_thickening_iff.mpr ⟨g t, mem_range_self t, h⟩)
  have fmem (t : I) : f t ∈ ball (g t) ρ := lt_of_lt_of_le (small t) (min_le_left _ _)
  let δ : Path a b := {
    toFun t := ⟨f t, within t (fmem t)⟩
    continuous_toFun := cf.subtype_mk _
    source' := Subtype.ext (e0.trans g0)
    target' := Subtype.ext (e1.trans g1) }
  refine ⟨δ, pg, fun t => ⟨(close t).1, (small t).trans_le (min_le_right _ _)⟩, ⟨?_⟩⟩
  have inside (s t : I) : lineMap (g t) (f t) (s : ℝ) ∈ U :=
    within t ((convex_ball _ _).lineMap_mem (mem_ball_self hρ) (fmem t) s.2)
  refine {
    toFun := fun st => ⟨_, inside st.1 st.2⟩
    continuous_toFun := ?_
    map_zero_left := fun t => Subtype.ext ?_
    map_one_left := fun t => Subtype.ext ?_
    prop' := ?_ }
  · apply Continuous.subtype_mk
    simp only [lineMap_apply_module]
    fun_prop
  · exact lineMap_apply_zero _ _
  · exact lineMap_apply_one _ _
  · intro s t ht
    apply Subtype.ext
    change lineMap (g t) (f t) (s : ℝ) = g t
    rcases ht with ht | ht
    · simp [ht, e0]
    · rw [mem_singleton_iff] at ht
      simp [ht, e1]

end Arche.Lessons.Astra.FldFormulas2.Avoid
