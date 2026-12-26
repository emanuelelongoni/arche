import Arche.Lessons.Next.N4Mapping.CompactFilms
import Arche.Lessons.Next.N4Mapping.Wishes
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
For a metric target the compact-open topology is uniform closeness on compact sets.
-/

namespace Arche.Lessons.Next.N4Mapping.UniformOnCompacts
set_option linter.dupNamespace false
open Set Filter Topology
open Arche.Lessons.Next.N4Finite
open Arche.Lessons.Next.N4Mapping.CompactFilms Arche.Lessons.Next.N4Mapping.Wishes

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [MetricSpace Y]

/-- `N(f, K, ε)`: the maps that differ from `f` by less than `ε` at every point of `K`. -/
def N (f : C(X, Y)) (K : Set X) (ε : ℝ) : Set C(X, Y) := {g | ∀ x ∈ K, dist (g x) (f x) < ε}

/-- Step 1 for one wish: a compact set `f(K)` inside an open set `U` has a positive distance `ε` from
the outside. -/
theorem margin (f : C(X, Y)) {K : Set X} {U : Set Y} (hK : IsCompact K) (hU : IsOpen U)
    (h : f '' K ⊆ U) : ∃ ε > 0, ∀ x ∈ K, ∀ y, dist y (f x) < ε → y ∈ U := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  rcases (Uᶜ).eq_empty_or_nonempty with hU' | hU'
  · exact ⟨1, one_pos, fun _ _ y _ => compl_empty_iff.1 hU' ▸ mem_univ y⟩
  -- the distance from `Y ∖ U` has a least value on the nonempty compact set `f(K)`
  have : CompactSpace (f '' K) := isCompact_iff_compactSpace.1 (hK.image f.continuous)
  have : Nonempty (f '' K) := (hne.image f).to_subtype
  have hc : Continuous fun y : f '' K => -Metric.infDist (y : Y) Uᶜ :=
    ((Metric.continuous_infDist_pt _).comp continuous_subtypeVal).neg
  obtain ⟨p, hp⟩ := Tube.exists_largest hc
  refine ⟨Metric.infDist (p : Y) Uᶜ, ?_, fun x hx y hy => ?_⟩
  · exact (hU.isClosed_compl.notMem_iff_infDist_pos hU').1 fun hn => hn (h p.2)
  · by_contra hyU
    have h1 := hp ⟨f x, x, hx, rfl⟩
    have h2 : Metric.infDist (f x) Uᶜ ≤ dist (f x) y := Metric.infDist_le_dist_of_mem hyU
    rw [dist_comm] at h2
    linarith

/-- Step 1 for a finite intersection of wishes: unite the compact sets and take the least margin. -/
theorem finite_margin (f : C(X, Y)) {F : Set (Set C(X, Y))} (hF : F.Finite)
    (hs : F ⊆ wishSets X Y) (hf : f ∈ ⋂₀ F) :
    ∃ K ε, IsCompact K ∧ 0 < ε ∧ N f K ε ⊆ ⋂₀ F := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨∅, 1, isCompact_empty, one_pos, by simp⟩
  | @insert A F _ _ ih =>
    rw [sInter_insert] at hf
    obtain ⟨K, ε, hK, hε, hN⟩ := ih ((subset_insert A F).trans hs) hf.2
    obtain ⟨K₁, U₁, hK₁, hU₁, rfl⟩ := hs (mem_insert A F)
    obtain ⟨ε₁, hε₁, h₁⟩ := margin f hK₁ hU₁ hf.1
    refine ⟨K₁ ∪ K, min ε₁ ε, hK₁.union hK, lt_min hε₁ hε, fun g hg => ?_⟩
    rw [sInter_insert]
    refine ⟨?_, hN fun x hx => (hg x (Or.inr hx)).trans_le (min_le_right _ _)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h₁ x hx _ ((hg x (Or.inl hx)).trans_le (min_le_left _ _))

/-- Step 1: every neighbourhood of `f` contains a set `N(f, K, ε)`. -/
theorem contains_N (f : C(X, Y)) {A : Set C(X, Y)} (hA : A ∈ @nhds _ (wishes X Y) f) :
    ∃ K ε, IsCompact K ∧ 0 < ε ∧ N f K ε ⊆ A := by
  obtain ⟨O, hOA, hO, hfO⟩ := (@mem_nhds_iff _ (wishes X Y) f A).1 hA
  obtain ⟨B, hB, rfl⟩ := (isOpen_iff O).1 hO
  obtain ⟨b, hb, hfb⟩ := hfO
  obtain ⟨F, hFs, hF, rfl⟩ := hB b hb
  obtain ⟨K, ε, hK, hε, h⟩ := finite_margin f hF hFs hfb
  exact ⟨K, ε, hK, hε, h.trans ((subset_sUnion_of_mem hb).trans hOA)⟩

/-- Step 2: every set `N(f, K, ε)` is a neighbourhood of `f`. Cut `K` into finitely many compact
pieces on which `f` stays within `ε/4` of one value. -/
theorem N_mem_nhds (f : C(X, Y)) {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    N f K ε ∈ @nhds _ (wishes X Y) f := by
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun p => {x | dist (f x) (f p) < ε / 4})
    fun p _ => (isOpen_lt (f.continuous.dist continuous_const) continuous_const).mem_nhds
      (by simpa using (by positivity : 0 < ε / 4))
  let P : X → Set X := fun p => K ∩ {x | dist (f x) (f p) ≤ ε / 4}
  have hP : ∀ p, IsCompact (P p) := fun p =>
    hK.inter_right (isClosed_le (f.continuous.dist continuous_const) continuous_const)
  refine (@mem_nhds_iff _ (wishes X Y) f _).2
    ⟨⋂ p ∈ t, S (P p) (Metric.ball (f p) (ε / 2)), ?_, ?_, ?_⟩
  · intro g hg x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov hx)
    have hxp : dist (f x) (f p) < ε / 4 := hxp
    have h1 : dist (g x) (f p) < ε / 2 := mem_iInter₂.1 hg p hp ⟨x, ⟨hx, hxp.le⟩, rfl⟩
    have h2 := dist_triangle (g x) (f p) (f x)
    rw [dist_comm (f p)] at h2
    linarith
  · exact @isOpen_biInter_finset _ _ (wishes X Y) t _ fun p _ => isOpen_S (hP p) Metric.isOpen_ball
  · refine mem_iInter₂.2 fun p _ => ?_
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    have hx : dist (f x) (f p) ≤ ε / 4 := hx
    exact Metric.mem_ball.2 (by linarith)

/-- Step 3 for (b): convergence is uniform convergence on every compact set. -/
theorem tendsto_iff (F : ℕ → C(X, Y)) (f : C(X, Y)) :
    Tendsto F atTop (@nhds _ (wishes X Y) f) ↔
      ∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ K, dist (F n x) (f x) < ε := by
  constructor
  · intro h K hK ε hε
    exact eventually_atTop.1 (h (N_mem_nhds f hK hε))
  · intro h A hA
    obtain ⟨K, ε, hK, hε, hN⟩ := contains_N f hA
    exact (eventually_atTop.2 (h K hK ε hε)).mono fun n hn => hN hn

/-- Step 3 for (c): `N(f, X, ε)` is the open ball around `f` for the greatest distance `D`. -/
theorem N_univ [CompactSpace X] [Nonempty X] (f : C(X, Y)) (ε : ℝ) :
    N f univ ε = {g | D g f < ε} := by
  ext g
  exact (forall_congr' fun x => ⟨fun h => h (mem_univ x), fun h _ => h⟩).trans D_lt_iff.symm

theorem wishes_eq_max [CompactSpace X] [Nonempty X] : wishes X Y = maxTopology := by
  refine @TopologicalSpace.ext_nhds _ (wishes X Y) maxTopology fun f => ?_
  ext A
  refine Iff.trans ?_ (@Metric.mem_nhds_iff _ maxMetric.toPseudoMetricSpace f A).symm
  change _ ↔ ∃ ε > 0, {g | D g f < ε} ⊆ A
  constructor
  · intro hA
    obtain ⟨K, ε, -, hε, hN⟩ := contains_N f hA
    refine ⟨ε, hε, fun g hg => hN fun x _ => ?_⟩
    exact D_lt_iff.1 hg x
  · rintro ⟨ε, hε, h⟩
    rw [← N_univ] at h
    exact @Filter.mem_of_superset _ (@nhds _ (wishes X Y) f) _ _
      (N_mem_nhds f isCompact_univ hε) h

/-- `top.mapping.uniform-on-compacts`, certifies `top.mapping.uniform-on-compacts.proof`. For a space
`X` and a metric space `Y`, with the compact-open topology on `C(X, Y)`: (a) the sets `N(f, K, ε)` with
`K` compact and `ε > 0` are neighbourhoods of `f`, and each neighbourhood of `f` contains one; (b) a
sequence converges to `f` if and only if it converges uniformly to `f` on every compact set; (c) if `X`
is compact and nonempty, the topology comes from the greatest distance `D`. -/
theorem uniform_on_compacts (X : Type u) (Y : Type v) [TopologicalSpace X] [MetricSpace Y] :
    (∀ f : C(X, Y),
      (∀ (K : Set X) (ε : ℝ), IsCompact K → 0 < ε → N f K ε ∈ @nhds _ (wishes X Y) f) ∧
      ∀ A ∈ @nhds _ (wishes X Y) f, ∃ K ε, IsCompact K ∧ 0 < ε ∧ N f K ε ⊆ A) ∧
    (∀ (F : ℕ → C(X, Y)) (f : C(X, Y)), Tendsto F atTop (@nhds _ (wishes X Y) f) ↔
      ∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ K, dist (F n x) (f x) < ε) ∧
    ∀ (_ : CompactSpace X) (_ : Nonempty X),
      (∀ f g : C(X, Y), IsGreatest (range fun x => dist (f x) (g x)) (D f g)) ∧
      wishes X Y = maxTopology :=
  ⟨fun f => ⟨fun _ _ hK hε => N_mem_nhds f hK hε, fun _ hA => contains_N f hA⟩, tendsto_iff,
    fun _ _ => ⟨D_greatest, wishes_eq_max⟩⟩

end Arche.Lessons.Next.N4Mapping.UniformOnCompacts
