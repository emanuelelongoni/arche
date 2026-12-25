import Arche.Lessons.First.W4Topology.CauchySequences
import Arche.Lessons.First.W4Topology.SumOfFactorials
import Mathlib.Topology.UniformSpace.Basic

set_option autoImplicit false

namespace Arche.Developments.SettlingDown.Claim2

/-!
Certificate for the claim `m2` of `dev.top.filters.extend.settling-down`: the definition of a uniform
space with its examples and "half", and the topology of a uniform space.

A uniformity is `Uniformities.Uniformity`: a filter `ent` of sets of pairs with the three rules of the
text. `Uniformity.top` is its topology, and `at' E x` is the set `E[x]`. It is proved below that this
is the same as a `UniformSpace` of Mathlib.
-/

open Set Topology Arche.Lessons.First.W4Topology
open Neighbourhoods Uniformities MetricTopology

variable {X : Type*}

/-- A uniformity from a non-empty family of degrees `B i`: its entourages are the sets that contain
some `B i`. The set `X` may be empty. -/
def ofDegrees {ι : Type*} [Nonempty ι] (B : ι → Set (X × X))
    (h0 : ∀ i j, ∃ k, B k ⊆ B i ∩ B j) (h1 : ∀ i x, (x, x) ∈ B i)
    (h2 : ∀ i, ∃ j, B j ⊆ inv (B i)) (h3 : ∀ i, ∃ j, comp (B j) (B j) ⊆ B i) : Uniformity X where
  ent :=
    { sets := {E | ∃ i, B i ⊆ E}
      univ_sets := ⟨Classical.arbitrary ι, subset_univ _⟩
      sets_of_superset := fun ⟨i, hi⟩ h => ⟨i, hi.trans h⟩
      inter_sets := fun ⟨i, hi⟩ ⟨j, hj⟩ =>
        let ⟨k, hk⟩ := h0 i j
        ⟨k, hk.trans (inter_subset_inter hi hj)⟩ }
  refl := fun _ ⟨i, hi⟩ x => hi (h1 i x)
  symm := fun _ ⟨i, hi⟩ =>
    let ⟨j, hj⟩ := h2 i
    ⟨j, fun _ hp => hi (hj hp)⟩
  half := fun _ ⟨i, hi⟩ =>
    let ⟨j, hj⟩ := h3 i
    ⟨B j, ⟨j, Subset.rfl⟩, hj.trans hi⟩

/-- The uniformity of a distance, also on the empty set. -/
def ofDistance (d : X → X → ℝ) (hd : IsMetric d) : Uniformity X :=
  haveI : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩
  ofDegrees (fun r : {r : ℝ // 0 < r} => near d r)
    (fun r s => ⟨⟨min r s, lt_min r.2 s.2⟩, (near_inter d r s).ge⟩)
    (fun r x => show d x x < r by rw [(hd.eq_zero x x).2 rfl]; exact r.2)
    (fun r => ⟨r, (near_inv hd r).ge⟩)
    (fun r => ⟨⟨r / 2, half_pos r.2⟩, near_comp hd r⟩)

theorem mem_ofDistance {d : X → X → ℝ} (hd : IsMetric d) (E : Set (X × X)) :
    E ∈ (ofDistance d hd).ent ↔ ∃ r > 0, {p : X × X | d p.1 p.2 < r} ⊆ E :=
  ⟨fun ⟨r, h⟩ => ⟨r, r.2, h⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩

/-- The usual distance of the line. -/
def line (x y : ℝ) : ℝ := |x - y|

theorem isMetric_line : IsMetric line where
  nonneg _ _ := abs_nonneg _
  eq_zero _ _ := abs_eq_zero.trans sub_eq_zero
  symm _ _ := abs_sub_comm _ _
  triangle _ _ _ := abs_sub_le _ _ _

/-- The uniformity of the usual distance of the line. -/
def lineUniformity : Uniformity ℝ := ofDistance line isMetric_line

/-- The same uniformity as a `UniformSpace` of Mathlib. -/
@[instance_reducible]
def toMathlib (𝒰 : Uniformity X) : UniformSpace X where
  toTopologicalSpace := 𝒰.top
  uniformity := 𝒰.ent
  symm := fun E hE => 𝒰.symm E hE
  comp := fun E hE => by
    obtain ⟨D, hD, h⟩ := 𝒰.half E hE
    exact Filter.mem_of_superset (Filter.mem_lift' hD) fun p ⟨y, h1, h2⟩ => h ⟨y, h1, h2⟩
  nhds_eq_comap_uniformity := fun x => by
    let := 𝒰.top
    ext N
    rw [Filter.mem_comap, mem_nhds_iff]
    constructor
    · rintro ⟨U, hUN, hU, hx⟩
      obtain ⟨E, hE, h⟩ := hU x hx
      exact ⟨E, hE, h.trans hUN⟩
    · rintro ⟨E, hE, h⟩
      obtain ⟨U, hU, hx, hUE⟩ := isNbhd_at 𝒰 hE x
      exact ⟨U, hUE.trans h, hU, hx⟩

/-- A `UniformSpace` of Mathlib as a uniformity of the text. -/
def ofMathlib (u : UniformSpace X) : Uniformity X where
  ent := uniformity X
  refl := fun _ hE _ => refl_mem_uniformity hE
  symm := fun _ hE => symm_le_uniformity hE
  half := fun _ hE => by
    obtain ⟨D, hD, h⟩ := comp_mem_uniformity_sets hE
    exact ⟨D, hD, fun p ⟨y, h1, h2⟩ => h ⟨y, h1, h2⟩⟩

theorem top_ofMathlib (u : UniformSpace X) : (ofMathlib u).top = u.toTopologicalSpace := by
  apply TopologicalSpace.ext
  funext U
  refine propext (Iff.trans (forall₂_congr fun x _ => ?_) isOpen_iff_mem_nhds.symm)
  rw [nhds_eq_comap_uniformity, Filter.mem_comap]
  exact Iff.rfl

/-- The topology of the uniformity of a distance is the topology of the distance. -/
theorem top_ofDistance {d : X → X → ℝ} (hd : IsMetric d) :
    (ofDistance d hd).top = metricTopology d := by
  apply TopologicalSpace.ext
  funext U
  refine propext (forall₂_congr fun x _ => ?_)
  constructor
  · rintro ⟨E, hE, hEU⟩
    obtain ⟨r, hr, hrE⟩ := (mem_ofDistance hd E).1 hE
    exact ⟨r, hr, near_at hd x r ▸ fun y hy => hEU (hrE hy)⟩
  · rintro ⟨r, hr, hrU⟩
    exact ⟨near d r, (mem_ofDistance hd _).2 ⟨r, hr, Subset.rfl⟩, (near_at hd x r).le.trans hrU⟩

/-- For the line it is the usual topology. -/
theorem top_line : lineUniformity.top = (inferInstance : TopologicalSpace ℝ) := by
  refine (top_ofDistance isMetric_line).trans (TopologicalSpace.ext ?_)
  funext U
  exact propext Metric.isOpen_iff.symm

/-- The claim `m2`. -/
theorem certificate :
    -- a set with a distance
    (∀ (X : Type*) (d : X → X → ℝ), IsMetric d → ∃ 𝒰 : Uniformity X,
      (∀ E, E ∈ 𝒰.ent ↔ ∃ r > 0, {p : X × X | d p.1 p.2 < r} ⊆ E) ∧
      𝒰.top = metricTopology d ∧ ∀ x r, at' {p : X × X | d p.1 p.2 < r} x = ball d x r) ∧
    -- the integers; `kl` asks for `k` and `l` together, and each degree is its own half
    ((∃ 𝒰 : Uniformity ℤ,
        ∀ E, E ∈ 𝒰.ent ↔ ∃ k : ℤ, 1 ≤ k ∧ {p : ℤ × ℤ | k ∣ p.1 - p.2} ⊆ E) ∧
      (∀ k l x y : ℤ, k * l ∣ x - y → k ∣ x - y ∧ l ∣ x - y) ∧
      ∀ k x y z : ℤ, k ∣ x - y → k ∣ y - z → k ∣ x - z) ∧
    -- pictures: functions from the real numbers to `{0,1}`
    (∃ 𝒰 : Uniformity (ℝ → Bool), ∀ E, E ∈ 𝒰.ent ↔
      ∃ T : Finset ℝ, {p : (ℝ → Bool) × (ℝ → Bool) | ∀ t ∈ T, p.1 t = p.2 t} ⊆ E) ∧
    -- for every uniformity
    (∀ (X : Type*) (𝒰 : Uniformity X),
      -- the pairs that are `D`-close there and back are a half of `E`, the same in both directions
      (∀ E, ∀ D ∈ 𝒰.ent, comp D D ⊆ E → D ∩ inv D ∈ 𝒰.ent ∧ inv (D ∩ inv D) = D ∩ inv D ∧
        comp (D ∩ inv D) (D ∩ inv D) ⊆ E) ∧
      -- so each entourage has a symmetric half, which lies in it
      (∀ E ∈ 𝒰.ent, ∃ D ∈ 𝒰.ent, inv D = D ∧ comp D D ⊆ E ∧ D ⊆ E) ∧
      -- the topology, and its neighbourhoods
      ∃ t : TopologicalSpace X, t = 𝒰.top ∧
        (∀ U, IsOpen[t] U ↔ ∀ x ∈ U, ∃ E ∈ 𝒰.ent, at' E x ⊆ U) ∧
        ∀ x N, (∃ U, IsOpen[t] U ∧ x ∈ U ∧ U ⊆ N) ↔ ∃ E ∈ 𝒰.ent, at' E x = N) ∧
    -- uniformities in this sense are the uniform spaces of Mathlib, with the same topology
    (∀ X : Type*,
      (∀ 𝒰 : Uniformity X, ∃ u : UniformSpace X,
        @uniformity X u = 𝒰.ent ∧ u.toTopologicalSpace = 𝒰.top) ∧
      ∀ u : UniformSpace X, ∃ 𝒰 : Uniformity X,
        𝒰.ent = @uniformity X u ∧ 𝒰.top = u.toTopologicalSpace) := by
  have half : ∀ {X : Type _} (𝒰 : Uniformity X) (E : Set (X × X)), ∀ D ∈ 𝒰.ent, comp D D ⊆ E →
      D ∩ inv D ∈ 𝒰.ent ∧ inv (D ∩ inv D) = D ∩ inv D ∧ comp (D ∩ inv D) (D ∩ inv D) ⊆ E :=
    fun 𝒰 E D hD h => ⟨Filter.inter_mem hD (𝒰.symm D hD), inter_comm (inv D) D,
      fun _ ⟨y, h1, h2⟩ => h ⟨y, h1.1, h2.1⟩⟩
  refine ⟨fun X d hd => ⟨ofDistance d hd, mem_ofDistance hd, top_ofDistance hd,
      fun x r => near_at hd x r⟩,
    ⟨⟨SumOfFactorials.divisibility, fun E => ?_⟩, fun k l x y h =>
      ⟨(dvd_mul_right k l).trans h, (dvd_mul_left l k).trans h⟩, fun k x y z h1 h2 => ?_⟩,
    ⟨CauchySequences.agree, CauchySequences.mem_agree⟩,
    fun X 𝒰 => ⟨half 𝒰, fun E hE => ?_, 𝒰.top, rfl, fun _ => Iff.rfl, isNbhd_iff 𝒰⟩,
    fun X => ⟨fun 𝒰 => ⟨toMathlib 𝒰, rfl, rfl⟩, fun u => ⟨ofMathlib u, rfl, top_ofMathlib u⟩⟩⟩
  · rw [SumOfFactorials.mem_divisibility]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [show {p : ℤ × ℤ | k ∣ p.1 - p.2} = SumOfFactorials.E k from
      Set.ext fun p => dvd_sub_comm]
  · have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  · obtain ⟨D, hD, h⟩ := 𝒰.half E hE
    obtain ⟨h1, h2, h3⟩ := half 𝒰 E D hD h
    exact ⟨_, h1, h2, h3, fun p hp => h3 ⟨p.1, 𝒰.refl _ h1 _, hp⟩⟩

end Arche.Developments.SettlingDown.Claim2
