import Arche.Developments.OpenSetsOnly.Claim1
import Arche.Lessons.First.W4Topology.Products

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.top.built.product-map.all-coordinates`, stated in the opening
and in the section "Two coordinates". The plane is `ℝ × ℝ`. Its usual topology is given by discs, so
it is `metricTopology d2` with the usual distance `d2`.
-/

namespace Arche.Developments.AllCoordinates.Claim1

open Set Topology
open Arche.Lessons.First.W4Topology.Bases (IsBase)
open Arche.Lessons.First.W4Topology.MetricTopology
open Arche.Developments.OpenSetsOnly.Claim1 (d2 metric_d2)

/-- The numbers `t` with `|t| < 1/n` for all `n ≥ 1`. -/
def passes : Set ℝ := {t | ∀ n : ℕ, 1 ≤ n → |t| < 1 / (n : ℝ)}

theorem passes_eq : passes = {0} := by
  ext t
  constructor
  · intro h
    by_contra ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 ht)
    have := h (n + 1) (by omega)
    push_cast at this
    exact lt_asymm hn this
  · rintro rfl n hn
    rw [abs_zero]
    exact one_div_pos.2 (Nat.cast_pos.2 hn)

theorem not_isOpen_zero : ¬ IsOpen ({0} : Set ℝ) := by
  intro h
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 h 0 rfl
  have : r / 2 ∈ ({0} : Set ℝ) := hs (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  exact (half_pos hr).ne' this

/-- The open rectangles `U × V`. -/
def rectangles : Set (Set (ℝ × ℝ)) :=
  {S | ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ S = {p | p.1 ∈ U ∧ p.2 ∈ V}}

theorem isMetric_d2 : IsMetric d2 :=
  ⟨metric_d2.nonneg, metric_d2.eq_zero, metric_d2.symm, metric_d2.triangle⟩

theorem fst_le (x y : ℝ × ℝ) : |x.1 - y.1| ≤ d2 x y :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.2 - y.2)])

theorem snd_le (x y : ℝ × ℝ) : |x.2 - y.2| ≤ d2 x y :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.1 - y.1)])

theorem le_add (x y : ℝ × ℝ) : d2 x y ≤ |x.1 - y.1| + |x.2 - y.2| := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (x.1 - y.1), sq_abs (x.2 - y.2),
    mul_nonneg (abs_nonneg (x.1 - y.1)) (abs_nonneg (x.2 - y.2))]

/-- The intersection of two open rectangles is one. -/
theorem inter_mem {S T : Set (ℝ × ℝ)} (hS : S ∈ rectangles) (hT : T ∈ rectangles) :
    S ∩ T ∈ rectangles := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hS
  obtain ⟨U', V', hU', hV', rfl⟩ := hT
  exact ⟨U ∩ U', V ∩ V', hU.inter hU', hV.inter hV', by ext p; exact and_and_and_comm⟩

/-- Around each point of a rectangle there is room for a disc, and around each point of a disc for a
rectangle. -/
theorem isBase_rectangles : IsBase (metricTopology d2) rectangles := by
  constructor
  · rintro _ ⟨U, V, hU, hV, rfl⟩ p ⟨h1, h2⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU _ h1
    obtain ⟨s, hs, hsV⟩ := Metric.isOpen_iff.1 hV _ h2
    refine ⟨min r s, lt_min hr hs, fun q hq => ?_⟩
    have hq : d2 q p < min r s := hq
    exact ⟨hrU ((fst_le q p).trans_lt (hq.trans_le (min_le_left r s))),
      hsV ((snd_le q p).trans_lt (hq.trans_le (min_le_right r s)))⟩
  · intro W hW p hp
    obtain ⟨r, hr, hrW⟩ := hW p hp
    refine ⟨_, ⟨Metric.ball p.1 (r / 2), Metric.ball p.2 (r / 2), Metric.isOpen_ball,
      Metric.isOpen_ball, rfl⟩, ⟨Metric.mem_ball_self (half_pos hr),
        Metric.mem_ball_self (half_pos hr)⟩, ?_⟩
    rintro q ⟨h1, h2⟩
    have h1 : |q.1 - p.1| < r / 2 := h1
    have h2 : |q.2 - p.2| < r / 2 := h2
    exact hrW (show d2 q p < r by linarith [le_add q p])

/-- Certifies the claim. The numbers with `|t| < 1/n` for all `n ≥ 1` form `{0}`, which is not open.
The open rectangles are closed under intersections of two and are a base of the topology of the
plane that is given by discs. The formula for the inverse image of a rectangle, and a map into the
plane is continuous if its two coordinates are. -/
theorem certificate :
    (passes = {0} ∧ ¬ IsOpen passes) ∧
    ((∀ S ∈ rectangles, ∀ T ∈ rectangles, S ∩ T ∈ rectangles) ∧
      IsBase (metricTopology d2) rectangles) ∧
    ∀ (W : Type*) [TW : TopologicalSpace W] (f₁ f₂ : W → ℝ),
      (∀ U V : Set ℝ, (fun w => (f₁ w, f₂ w)) ⁻¹' {p | p.1 ∈ U ∧ p.2 ∈ V} =
        f₁ ⁻¹' U ∩ f₂ ⁻¹' V) ∧
      (Continuous f₁ → Continuous f₂ →
        Continuous[TW, metricTopology d2] fun w => (f₁ w, f₂ w)) := by
  refine ⟨⟨passes_eq, passes_eq ▸ not_isOpen_zero⟩,
    ⟨fun S hS T hT => inter_mem hS hT, isBase_rectangles⟩,
    fun W TW f₁ f₂ => ⟨fun U V => rfl, fun h₁ h₂ => ?_⟩⟩
  refine @Continuous.mk _ _ TW (metricTopology d2) _ fun O hO => ?_
  -- it is enough to test the members of the base
  refine isOpen_iff_forall_mem_open.2 fun w hw => ?_
  obtain ⟨_, ⟨U, V, hU, hV, rfl⟩, hwB, hBO⟩ := isBase_rectangles.2 O hO _ hw
  exact ⟨f₁ ⁻¹' U ∩ f₂ ⁻¹' V, fun v hv => hBO hv, (hU.preimage h₁).inter (hV.preimage h₂), hwB⟩

end Arche.Developments.AllCoordinates.Claim1
