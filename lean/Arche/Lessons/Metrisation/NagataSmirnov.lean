import Arche.Lessons.Metrisation.Paracompact
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The metrisation theorem of Nagata and Smirnov, with the metric that is a weighted sum of one
distance for each locally finite family. No metrisation theorem of Mathlib is used. The families
are counted from `0`, so the family `n` has the weight `(1/2)^(n+1)`. -/
namespace Arche.Lessons.Metrisation.NagataSmirnov
open Set Topology TopologicalSpace Function
universe u

/-- The conditions (a), (b) and (c). A family is a set of open sets. -/
structure Conditions (X : Type u) [TopologicalSpace X] (B : ℕ → Set (Set X)) : Prop where
  point : ∀ x : X, IsClosed ({x} : Set X)
  regular : ∀ V : Set X, IsOpen V → ∀ x ∈ V, ∃ U, IsOpen U ∧ x ∈ U ∧ closure U ⊆ V
  finite : ∀ n, LocallyFinite (fun b : B n => (b : Set X))
  basis : IsTopologicalBasis (⋃ n, B n)

/-- Step 1. The balls of radius `1/(m+1)` have a locally finite refinement. -/
theorem ofMetric (X : Type u) [MetricSpace X] : ∃ B, Conditions X B := by
  have refine_ (m : ℕ) : ∃ D : X × ℕ+ → Set X, (∀ p, IsOpen (D p)) ∧ (⋃ p, D p = univ) ∧
      LocallyFinite D ∧ ∀ p, D p ⊆ Metric.ball p.1 (1 / (m + 1 : ℝ)) :=
    Paracompact.refinement _ (fun _ => Metric.isOpen_ball) (eq_univ_of_forall fun x =>
      mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
  choose D oD cD fD sD using refine_
  refine ⟨fun m => range (D m), fun _ => isClosed_singleton, fun V hV x hx => ?_,
    fun m => (fD m).on_range, isTopologicalBasis_of_isOpen_of_nhds ?_ fun x O hx hO => ?_⟩
  · obtain ⟨ε, he, sub⟩ := Metric.isOpen_iff.mp hV x hx
    refine ⟨Metric.ball x (ε / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos he), ?_⟩
    exact (Metric.closure_ball_subset_closedBall).trans
      ((Metric.closedBall_subset_ball (half_lt_self he)).trans sub)
  · intro U hU
    obtain ⟨m, p, rfl⟩ := mem_iUnion.mp hU
    exact oD m p
  · obtain ⟨ε, he, sub⟩ := Metric.isOpen_iff.mp hO x hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
    obtain ⟨p, hp⟩ := mem_iUnion.mp (cD m ▸ mem_univ x)
    refine ⟨D m p, mem_iUnion.mpr ⟨m, p, rfl⟩, hp, fun y hy => sub ?_⟩
    have h1 := Metric.mem_ball.mp (sD m p hp)
    have h2 := Metric.mem_ball.mp (sD m p hy)
    rw [Metric.mem_ball]
    linarith [dist_triangle_right y x p.1]

variable {X : Type u} [TopologicalSpace X] {B : ℕ → Set (Set X)}

/-- The members of the families are open, and small members lie in a given open set. -/
lemma Conditions.isOpen (h : Conditions X B) {n : ℕ} {b : Set X} (hb : b ∈ B n) : IsOpen b :=
  h.basis.isOpen (mem_iUnion.mpr ⟨n, hb⟩)

lemma Conditions.small (h : Conditions X B) {W : Set X} (hW : IsOpen W) {x : X} (hx : x ∈ W) :
    ∃ n, ∃ b ∈ B n, x ∈ b ∧ b ⊆ W := by
  obtain ⟨b, hb, xb, sub⟩ := h.basis.exists_subset_of_mem_open hx hW
  obtain ⟨n, hn⟩ := mem_iUnion.mp hb
  exact ⟨n, b, hn, xb, sub⟩

/-- Step 2. Every open set is a union of countably many open sets whose closures lie in it. -/
theorem layers (h : Conditions X B) {W : Set X} (hW : IsOpen W) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, closure (U n) ⊆ W) ∧ W = ⋃ n, U n := by
  let U (n : ℕ) : Set X := ⋃ b : {b : B n // closure (b : Set X) ⊆ W}, (b.1 : Set X)
  have inside (n : ℕ) : closure (U n) ⊆ W := by
    have fin : LocallyFinite fun b : {b : B n // closure (b : Set X) ⊆ W} => (b.1 : Set X) :=
      (h.finite n).comp_injective Subtype.val_injective
    rw [fin.closure_iUnion]
    exact iUnion_subset fun b => b.2
  refine ⟨U, fun n => isOpen_iUnion fun b => h.isOpen b.1.2, inside,
    Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n => subset_closure.trans (inside n))⟩
  obtain ⟨V, hV, xV, cV⟩ := h.regular W hW x hx
  obtain ⟨n, b, hb, xb, sub⟩ := h.small hV xV
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨⟨b, hb⟩, (closure_mono sub).trans cV⟩, xb⟩⟩

/-- Step 3. The space is normal. -/
theorem normal (h : Conditions X B) : NormalSpace X := by
  refine ⟨fun A C hA hC d => ?_⟩
  obtain ⟨U, oU, cU, eU⟩ := layers h hC.isOpen_compl
  obtain ⟨V, oV, cV, eV⟩ := layers h hA.isOpen_compl
  let U' (n : ℕ) := U n \ ⋃ m ∈ Finset.range (n + 1), closure (V m)
  let V' (n : ℕ) := V n \ ⋃ m ∈ Finset.range (n + 1), closure (U m)
  have closed (S : ℕ → Set X) (n : ℕ) : IsClosed (⋃ m ∈ Finset.range (n + 1), closure (S m)) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨⋃ n, U' n, ⋃ n, V' n, isOpen_iUnion fun n => (oU n).sdiff (closed V n),
    isOpen_iUnion fun n => (oV n).sdiff (closed U n), fun x hx => ?_, fun x hx => ?_,
    disjoint_left.mpr fun x h1 h2 => ?_⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp (eU ▸ disjoint_left.mp d hx : x ∈ ⋃ n, U n)
    refine mem_iUnion.mpr ⟨n, hn, fun k => ?_⟩
    obtain ⟨m, -, hm⟩ := mem_iUnion₂.mp k
    exact cV m hm hx
  · obtain ⟨n, hn⟩ := mem_iUnion.mp (eV ▸ disjoint_right.mp d hx : x ∈ ⋃ n, V n)
    refine mem_iUnion.mpr ⟨n, hn, fun k => ?_⟩
    obtain ⟨m, -, hm⟩ := mem_iUnion₂.mp k
    exact cU m hm hx
  · obtain ⟨m, hm⟩ := mem_iUnion.mp h1
    obtain ⟨n, hn⟩ := mem_iUnion.mp h2
    rcases le_total m n with l | l
    · exact hn.2 (mem_iUnion₂.mpr ⟨m, Finset.mem_range_succ_iff.mpr l, subset_closure hm.1⟩)
    · exact hm.2 (mem_iUnion₂.mpr ⟨n, Finset.mem_range_succ_iff.mpr l, subset_closure hn.1⟩)

/-- The weights `1/2, 1/4, …`. -/
noncomputable def wt (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

lemma wt_pos (n : ℕ) : 0 < wt n := by unfold wt; positivity

lemma wt_sum : HasSum wt 1 := by
  have := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 2)
  convert this using 1
  · funext n; simp only [wt]; ring
  · norm_num

/-- A weighted sum of numbers in `[0,1]`. -/
lemma summable_wt {a : ℕ → ℝ} (h : ∀ n, a n ∈ Icc (0 : ℝ) 1) : Summable fun n => wt n * a n :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (wt_pos n).le (h n).1)
    (fun n => mul_le_of_le_one_right (wt_pos n).le (h n).2) wt_sum.summable

/-- A uniformly convergent sum of continuous functions. -/
lemma continuous_wt {Y : Type*} [TopologicalSpace Y] {a : ℕ → Y → ℝ} (c : ∀ n, Continuous (a n))
    (h : ∀ n y, a n y ∈ Icc (0 : ℝ) 1) : Continuous fun y => ∑' n, wt n * a n y := by
  refine continuous_tsum (fun n => continuous_const.mul (c n)) wt_sum.summable fun n y => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_pos n).le (h n y).1)]
  exact mul_le_of_le_one_right (wt_pos n).le (h n y).2

lemma le_wt {a : ℕ → ℝ} (h : ∀ n, a n ∈ Icc (0 : ℝ) 1) (n : ℕ) : wt n * a n ≤ ∑' n, wt n * a n :=
  (summable_wt h).le_tsum n fun m _ => mul_nonneg (wt_pos m).le (h m).1

/-- Step 4. A continuous function that is positive exactly on `W`. -/
theorem positive (h : Conditions X B) {W : Set X} (hW : IsOpen W) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ ∀ x, 0 < f x ↔ x ∈ W := by
  have := normal h
  obtain ⟨U, -, cU, eU⟩ := layers h hW
  have sep (n : ℕ) := exists_continuous_zero_one_of_isClosed hW.isClosed_compl
    (isClosed_closure (s := U n)) (disjoint_left.mpr fun x hx k => hx (cU n k))
  choose g g0 g1 gI using sep
  have gI' (x : X) (n : ℕ) : g n x ∈ Icc (0 : ℝ) 1 := gI n x
  refine ⟨fun x => ∑' n, wt n * g n x, continuous_wt (fun n => (g n).continuous) gI, fun x =>
    ⟨tsum_nonneg fun n => mul_nonneg (wt_pos n).le (gI n x).1, ?_⟩, fun x => ⟨fun pos => ?_, ?_⟩⟩
  · rw [← wt_sum.tsum_eq]
    exact (summable_wt (gI' x)).tsum_le_tsum
      (fun n => mul_le_of_le_one_right (wt_pos n).le (gI n x).2) wt_sum.summable
  · by_contra out
    have zero (n : ℕ) : g n x = 0 := g0 n out
    simp [zero] at pos
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (eU ▸ hx : x ∈ ⋃ n, U n)
    have one : g n x = 1 := g1 n (subset_closure hn)
    have := le_wt (gI' x) n
    rw [one, mul_one] at this
    exact (wt_pos n).trans_le this

section metric
variable (B) (f : Set X → X → ℝ)

/-- The distance `d_n` of one family. For each pair of points finitely many terms are not `0`. -/
noncomputable def dn (n : ℕ) (x y : X) : ℝ := ∑ᶠ b : B n, |f b x - f b y|

/-- The metric of Step 5. -/
noncomputable def d (x y : X) : ℝ := ∑' n, wt n * min 1 (dn B f n x y)

variable {B f}

/-- The functions of the members of the families. -/
def Good (B : ℕ → Set (Set X)) (f : Set X → X → ℝ) : Prop :=
  ∀ n, ∀ b ∈ B n, Continuous (f b) ∧ (∀ x, f b x ∈ Icc (0 : ℝ) 1) ∧ ∀ x, 0 < f b x ↔ x ∈ b

lemma Good.zero (g : Good B f) {n : ℕ} {b : Set X} (hb : b ∈ B n) {x : X} (hx : x ∉ b) :
    f b x = 0 :=
  le_antisymm (not_lt.mp fun k => hx (((g n b hb).2.2 x).mp k)) ((g n b hb).2.1 x).1

lemma support_sub (g : Good B f) (n : ℕ) (x : X) (b : B n) :
    support (fun y => |f b x - f b y|) ⊆ {y | y ∈ (b : Set X) ∨ x ∈ (b : Set X)} := by
  intro y hy
  by_contra k
  obtain ⟨k1, k2⟩ := not_or.mp k
  exact hy (by simp [g.zero b.2 k1, g.zero b.2 k2])

/-- Near every point only finitely many terms of `d_n(x, ·)` are not `0`. -/
lemma local_finite (h : Conditions X B) (g : Good B f) (n : ℕ) (x : X) :
    LocallyFinite fun b : B n => support fun y => |f b x - f b y| := by
  intro y₀
  obtain ⟨N, hN, fin⟩ := h.finite n y₀
  refine ⟨N, hN, (fin.union ((h.finite n).point_finite x)).subset ?_⟩
  rintro b ⟨y, hy, yN⟩
  rcases support_sub g n x b hy with k | k
  · exact Or.inl ⟨y, k, yN⟩
  · exact Or.inr k

lemma finite_terms (h : Conditions X B) (g : Good B f) (n : ℕ) (x y : X) :
    (support fun b : B n => |f b x - f b y|).Finite :=
  (local_finite h g n x).point_finite y

omit [TopologicalSpace X] in
lemma dn_nonneg (n : ℕ) (x y : X) : 0 ≤ dn B f n x y := finsum_nonneg fun _ => abs_nonneg _

lemma dn_continuous (h : Conditions X B) (g : Good B f) (n : ℕ) (x : X) :
    Continuous (dn B f n x) :=
  continuous_finsum (fun b => (continuous_const.sub (g n b b.2).1).abs) (local_finite h g n x)

lemma dn_triangle (h : Conditions X B) (g : Good B f) (n : ℕ) (x y z : X) :
    dn B f n x z ≤ dn B f n x y + dn B f n y z := by
  unfold dn
  rw [← finsum_add_distrib (finite_terms h g n x y) (finite_terms h g n y z)]
  refine finsum_le_finsum (finite_terms h g n x z)
    (((finite_terms h g n x y).union (finite_terms h g n y z)).subset (support_add _ _))
    fun b => abs_sub_le _ _ _

lemma le_dn (h : Conditions X B) (g : Good B f) {n : ℕ} {b : Set X} (hb : b ∈ B n) (x y : X) :
    |f b x - f b y| ≤ dn B f n x y :=
  single_le_finsum (⟨b, hb⟩ : B n) (finite_terms h g n x y) fun _ => abs_nonneg _

omit [TopologicalSpace X] in
lemma cut (n : ℕ) (x y : X) : min 1 (dn B f n x y) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (dn_nonneg n x y), min_le_left _ _⟩

omit [TopologicalSpace X] in
lemma d_self (x : X) : d B f x x = 0 := by simp [d, dn]

omit [TopologicalSpace X] in
lemma d_comm (x y : X) : d B f x y = d B f y x := by
  simp only [d, dn, abs_sub_comm (f _ x) (f _ y)]

lemma d_triangle (h : Conditions X B) (g : Good B f) (x y z : X) :
    d B f x z ≤ d B f x y + d B f y z := by
  unfold d
  rw [← (summable_wt fun n => cut n x y).tsum_add (summable_wt fun n => cut n y z)]
  refine (summable_wt fun n => cut n x z).tsum_le_tsum (fun n => ?_)
    ((summable_wt fun n => cut n x y).add (summable_wt fun n => cut n y z))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (wt_pos n).le
  have t := dn_triangle h g n x y z
  have a := dn_nonneg (B := B) (f := f) n x y
  have c := dn_nonneg (B := B) (f := f) n y z
  rcases min_cases 1 (dn B f n x y) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
  rcases min_cases 1 (dn B f n y z) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2]
  · linarith [min_le_left 1 (dn B f n x z)]
  · linarith [min_le_left 1 (dn B f n x z)]
  · linarith [min_le_left 1 (dn B f n x z)]
  · exact (min_le_right _ _).trans t

lemma d_continuous (h : Conditions X B) (g : Good B f) (x : X) : Continuous (d B f x) :=
  continuous_wt (fun n => continuous_const.min (dn_continuous h g n x)) fun n y => cut n x y

/-- Step 6, the estimate: a point `y` with `d x y < 2⁻ⁿ f_b(x)` lies in `b`. -/
lemma near (h : Conditions X B) (g : Good B f) {n : ℕ} {b : Set X} (hb : b ∈ B n) {x y : X}
    (hy : d B f x y < wt n * f b x) : y ∈ b := by
  have r1 := ((g n b hb).2.1 x).2
  have low := (le_wt (fun n => cut (B := B) (f := f) n x y) n).trans_lt hy
  have lt : min 1 (dn B f n x y) < f b x := lt_of_mul_lt_mul_left low (wt_pos n).le
  have lt' : dn B f n x y < f b x := (min_lt_iff.mp lt).resolve_left (not_lt.mpr r1)
  have := (le_abs_self _).trans_lt ((le_dn h g hb x y).trans_lt lt')
  exact ((g n b hb).2.2 y).mp (by linarith)

/-- Step 5, the last assertion: different points have a positive distance. -/
lemma d_eq (h : Conditions X B) (g : Good B f) (x y : X) (zero : d B f x y = 0) : x = y := by
  by_contra ne
  obtain ⟨n, b, hb, xb, sub⟩ := h.small (h.point y).isOpen_compl (x := x) ne
  refine sub (near h g hb (x := x) (y := y) ?_) rfl
  rw [zero]
  exact mul_pos (wt_pos n) (((g n b hb).2.2 x).mpr xb)

/-- Step 6. The metric defines the given topology. -/
lemma compatible (h : Conditions X B) (g : Good B f) (O : Set X) :
    IsOpen O ↔ ∀ x ∈ O, ∃ ε > 0, ∀ y, d B f x y < ε → y ∈ O := by
  refine ⟨fun hO x hx => ?_, fun H => isOpen_iff_mem_nhds.mpr fun x hx => ?_⟩
  · obtain ⟨n, b, hb, xb, sub⟩ := h.small hO hx
    exact ⟨wt n * f b x, mul_pos (wt_pos n) (((g n b hb).2.2 x).mpr xb),
      fun y hy => sub (near h g hb hy)⟩
  · obtain ⟨ε, he, sub⟩ := H x hx
    refine Filter.mem_of_superset
      ((isOpen_lt (d_continuous h g x) continuous_const).mem_nhds ?_) fun y hy => sub y hy
    rwa [mem_ofPred_eq, d_self]
end metric

theorem toMetric (h : Conditions X B) :
    ∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      ‹TopologicalSpace X› := by
  have each (W : Set X) : ∃ f : X → ℝ, IsOpen W →
      Continuous f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ ∀ x, 0 < f x ↔ x ∈ W := by
    by_cases hW : IsOpen W
    · obtain ⟨f, hf⟩ := positive h hW
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun k => (hW k).elim⟩
  choose f hf using each
  have g : Good B f := fun n b hb => hf b (h.isOpen hb)
  exact ⟨MetricSpace.ofDistTopology (d B f) d_self d_comm (d_triangle h g) (compatible h g)
    (d_eq h g), rfl⟩

/-- `top.metrisation.nagata-smirnov.proof`. The topology of `X` comes from a metric if and only if
points are closed, `X` is regular, and countably many locally finite families of open sets have a
basis as their union. -/
theorem nagataSmirnov (X : Type u) [t : TopologicalSpace X] :
    (∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t) ↔
      (∀ x : X, IsClosed ({x} : Set X)) ∧
      (∀ V : Set X, IsOpen V → ∀ x ∈ V, ∃ U, IsOpen U ∧ x ∈ U ∧ closure U ⊆ V) ∧
      ∃ B : ℕ → Set (Set X), (∀ n, ∀ b ∈ B n, IsOpen b) ∧
        (∀ n, LocallyFinite (fun b : B n => (b : Set X))) ∧
        IsTopologicalBasis (⋃ n, B n) := by
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨B, h⟩ := ofMetric X
    exact ⟨h.point, h.regular, B, fun n b hb => h.isOpen hb, h.finite, h.basis⟩
  · rintro ⟨h1, h2, B, -, h3, h4⟩
    exact toMetric ⟨h1, h2, h3, h4⟩

end Arche.Lessons.Metrisation.NagataSmirnov
