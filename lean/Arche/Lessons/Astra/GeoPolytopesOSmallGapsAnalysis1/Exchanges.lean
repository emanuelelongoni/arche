import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Exchanges
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry


section Two

variable {α : Type*} {K : Set α} {x : α}

theorem pair (two : K.ncard = 2) (hx : x ∈ K) : ∃ y, y ≠ x ∧ K = {x,y} := by
  obtain ⟨u, v, n, rfl⟩ := ncard_eq_two.mp two
  rcases mem_insert_iff.mp hx with rfl | h
  · exact ⟨v, n.symm, rfl⟩
  · obtain rfl := mem_singleton_iff.mp h
    exact ⟨u, n, Set.pair_comm _ _⟩

def other (two : K.ncard = 2) (hx : x ∈ K) := (pair two hx).choose

theorem ne (two : K.ncard = 2) (hx : x ∈ K) : other two hx ≠ x :=
  (pair two hx).choose_spec.1

theorem cases_two (two : K.ncard = 2) (hx : x ∈ K) {y : α} :
    y ∈ K ↔ y = x ∨ y = other two hx := by
  have eq : K = {x, other two hx} := (pair two hx).choose_spec.2
  exact (congrArg (fun s => y ∈ s) eq).to_iff.trans (by simp)

theorem other_mem (two : K.ncard = 2) (hx : x ∈ K) : other two hx ∈ K :=
  (cases_two two hx).mpr (.inr rfl)

theorem twice (two : K.ncard = 2) (hx : x ∈ K) :
    other two (other_mem two hx) = x :=
  ((cases_two two (other_mem two hx)).mp hx).resolve_left (ne two hx).symm |>.symm

end Two

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {P : Solid W}


def a (P : Solid W) : Flip (Flag P) where
  act x := ⟨other (ends x.e) x.ve, x.e, x.f, other_mem (ends x.e) x.ve, x.ef⟩
  twice x := Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry.Flag.ext (twice (ends x.e) x.ve) rfl rfl
  move x h := ne (ends x.e) x.ve (congrArg Flag.v h)

def b (P : Solid W) : Flip (Flag P) where
  act x := ⟨x.v, other (in_corner x.v x.f x.vf) ⟨x.ve, x.ef⟩, x.f,
    (other_mem (in_corner x.v x.f x.vf) ⟨x.ve, x.ef⟩).1,
    (other_mem (in_corner x.v x.f x.vf) ⟨x.ve, x.ef⟩).2⟩
  twice x := Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry.Flag.ext rfl (twice (in_corner x.v x.f x.vf) ⟨x.ve, x.ef⟩) rfl
  move x h := ne (in_corner x.v x.f x.vf) ⟨x.ve, x.ef⟩ (congrArg Flag.e h)

def c (P : Solid W) : Flip (Flag P) where
  act x := ⟨x.v, x.e, other (covers x.e) x.ef, x.ve, other_mem (covers x.e) x.ef⟩
  twice x := Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry.Flag.ext rfl rfl (twice (covers x.e) x.ef)
  move x h := ne (covers x.e) x.ef (congrArg Flag.f h)

theorem by_a (x y : Flag P) (e : y.e = x.e) (f : y.f = x.f) :
    y = x ∨ y = a P x := by
  have m : y.v ∈ verts x.e := e ▸ y.ve
  exact ((cases_two (ends x.e) x.ve).mp m).imp
    (fun h => Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry.Flag.ext h e f) (fun h => Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry.Flag.ext h e f)

theorem by_b (x y : Flag P) (v : y.v = x.v) (f : y.f = x.f) :
    y = x ∨ y = b P x := by
  have m : y.e ∈ between x.v x.f := ⟨v ▸ y.ve, f ▸ y.ef⟩
  exact ((cases_two (in_corner x.v x.f x.vf) (show x.e ∈ between _ _ from
    ⟨x.ve, x.ef⟩)).mp m).imp (fun h => Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry.Flag.ext v h f) (fun h => Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry.Flag.ext v h f)

theorem by_c (x y : Flag P) (v : y.v = x.v) (e : y.e = x.e) :
    y = x ∨ y = c P x := by
  have m : y.f ∈ aboveEdge x.e := e ▸ y.ef
  exact ((cases_two (covers x.e) x.ef).mp m).imp
    (fun h => Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry.Flag.ext v e h) (fun h => Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry.Flag.ext v e h)

theorem choose_ve (v : Vertex P) (e : Edge P) (h : v.val ∈ e.val) :
    ∃ x : Flag P, x.v = v ∧ x.e = e := by
  obtain ⟨f, hf⟩ := Set.nonempty_of_ncard_ne_zero (show (aboveEdge e).ncard ≠ 0 by rw [covers]; decide)
  exact ⟨⟨v,e,f,h,hf⟩,rfl,rfl⟩

theorem choose_vf (v : Vertex P) (f : Facet P) (h : v.val ∈ f.val) :
    ∃ x : Flag P, x.v = v ∧ x.f = f := by
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero
    (show (between v f).ncard ≠ 0 by rw [in_corner v f h]; decide)
  exact ⟨⟨v,e,f,he.1,he.2⟩,rfl,rfl⟩

theorem choose_ef (e : Edge P) (f : Facet P) (h : e.val ⊆ f.val) :
    ∃ x : Flag P, x.e = e ∧ x.f = f := by
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (show (verts e).ncard ≠ 0 by rw [ends]; decide)
  exact ⟨⟨v,e,f,hv,h⟩,rfl,rfl⟩

theorem onto_e : Surjective (Flag.e (P := P)) := by
  intro e
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (show (verts e).ncard ≠ 0 by rw [ends]; decide)
  obtain ⟨x, -, hx⟩ := choose_ve v e hv
  exact ⟨x,hx⟩

theorem onto_f : Surjective (Flag.f (P := P)) := by
  intro f
  obtain ⟨v, hv, -⟩ := highest (face_polytope P.poly f.property.1) f.property.1.1 0
  rw [face_vertices f.property.1] at hv
  obtain ⟨x, -, hx⟩ := choose_vf (P := P) ⟨v,hv.1⟩ f hv.2
  exact ⟨x,hx⟩
end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Exchanges

