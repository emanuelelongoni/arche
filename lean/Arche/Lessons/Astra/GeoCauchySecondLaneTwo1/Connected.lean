import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Link

open Set
namespace Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Connected
open Arche.Lessons.GeoCauchy.Shared Opening Link
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Sections Shared2

/-- Cut off the vertex. Each corner of the section picks out an incident edge,
and each side lifts to a facet containing the two incident edges. -/
theorem connected {P : Set E} (h : IsPolytope P) (d : dim P = 3) (x : Vert P) :
    (graph x).Connected := by
  obtain ⟨H, pQ, ne, dQ, cut, liftFace, reflect⟩ := Football.figure h x.property (by omega)
  let S (y : Nbr x) := segment ℝ x.val y.val.val
  have large (y : Nbr x) : S y ≠ {x.val} := by
    intro eq
    have one : dim (S y) = 1 := dim_segment y.property.1
    rw [eq, dim_singleton] at one
    contradiction
  have corners (u : Vert (P ∩ H)) : ∃ y : Nbr x, S y ∩ H = {u.val} := by
    obtain ⟨K, hK, xK, nK, e⟩ := liftFace _ (singleton_face pQ u.property)
    have one := (cut K hK xK nK).2
    rw [← e, dim_singleton] at one
    obtain ⟨w, hw, nw, rfl⟩ := DehnSommerville.edge_ends h x.property
      (K := K) ⟨hK, one.symm, xK⟩
    exact ⟨⟨⟨w, hw⟩, nw.symm, hK⟩, e.symm⟩
  choose f hf using corners
  have inj : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    apply singleton_injective
    rw [← hf u, ← hf v, e]
  have sub (y z : Nbr x) (le : S y ∩ H ⊆ S z ∩ H) : S y ⊆ S z :=
    reflect _ _ y.property.2 (left_mem_segment ℝ _ _) (large y) z.property.2
      (le.trans inter_subset_left)
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨face, zero⟩ := cut (S y) y.property.2 (left_mem_segment ℝ _ _) (large y)
    have one : dim (S y) = 1 := dim_segment y.property.1
    obtain ⟨u, hu, e⟩ := (face_dim_zero pQ _).mp ⟨face, by omega⟩
    let v : Vert (P ∩ H) := ⟨u, hu⟩
    have eq : S (f v) ∩ H = S y ∩ H := (hf v).trans e.symm
    refine ⟨v, Subtype.ext (Subtype.ext ?_)⟩
    exact edge_inj (f v).val.property (f v).property y.property
      (Subset.antisymm (sub _ _ eq.subset) (sub _ _ eq.symm.subset))
  have mapped {u v : Vert (P ∩ H)} (a : (edgeGraph (P ∩ H)).Adj u v) :
      (graph x).Adj (f u) (f v) := by
    obtain ⟨K, hK, xK, nK, e⟩ := liftFace _ a.2
    have two := (cut K hK xK nK).2
    rw [← e, dim_segment a.1] at two
    have mem (w : Vert (P ∩ H)) (hw : w.val ∈ segment ℝ u.val v.val) :
        (f w).val.val ∈ K := by
      have le : S (f w) ∩ H ⊆ K := by
        rw [hf, singleton_subset_iff]
        rw [e] at hw
        exact hw.1
      exact reflect _ _ (f w).property.2 (left_mem_segment ℝ _ _) (large _) hK le
        (right_mem_segment ℝ _ _)
    exact ⟨fun eq => a.1 (congrArg Subtype.val (inj eq)), K, ⟨hK, two.symm⟩, xK,
      mem u (left_mem_segment ℝ _ _), mem v (right_mem_segment ℝ _ _)⟩
  obtain ⟨u, hu, _⟩ := highest pQ ne 0
  let : Nonempty (Nbr x) := ⟨f ⟨u, hu⟩⟩
  constructor
  intro y z
  obtain ⟨v, rfl⟩ := onto y
  obtain ⟨w, rfl⟩ := onto z
  have r := Balinski.balinski pQ (by omega) ∅ (by simp)
  let m : ((edgeGraph (P ∩ H)).induce (∅ : Set (Vert (P ∩ H)))ᶜ) →g graph x :=
    ⟨fun t => f t.val, fun a => mapped a⟩
  exact (r ⟨v, by simp⟩ ⟨w, by simp⟩).map m

end Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Connected
