import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis3.Shared
import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Counts

/-! Exchange walks and the face lattice of an arbitrary separating cut. -/

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis3.Flags
noncomputable section
open Set Function
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Sections TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis3.Shared

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

section Plane

variable {P F H : Set W} {v : W}

/-- A positive-dimensional polytope has a vertex other than any prescribed point. -/
private theorem away (h : IsPolytope P) (d : 0 < dim P) (v : W) :
    ∃ x ∈ P.extremePoints ℝ, x ≠ v := by
  obtain ⟨x, hx, y, hy, n⟩ := two_vertices h d
  by_cases e : x = v
  · exact ⟨y, hy, e ▸ n.symm⟩
  · exact ⟨x, hx, e⟩

/-- Expose the vertex, then take a level in the gap above the remaining vertices. -/
theorem exists_plane (h : IsPolytope P) (d : dim P = 3) (hv : v ∈ P.extremePoints ℝ) :
    ∃ H, Separates P v H := by
  obtain ⟨-, u, hu⟩ := singleton_face h hv
  have high : ∀ y ∈ P, u y ≤ u v := by
    have m : v ∈ ({v} : Set W) := rfl
    rw [hu] at m
    exact m.2
  obtain ⟨w, hw, n⟩ := away h (by omega) v
  have fin : (P.extremePoints ℝ \ {v}).Finite := ((twoDescriptions _).2 h).1.sdiff
  obtain ⟨z, hz, max⟩ := exists_max_image _ u fin ⟨w, hw, n⟩
  have gap : u z < u v := by
    by_contra! rev
    apply hz.2
    rw [hu]
    exact ⟨hz.1.1, fun y hy => (high y hy).trans rev⟩
  obtain ⟨r, l, g⟩ := exists_between gap
  exact ⟨_, u, r, rfl, g, fun x hx ne => lt_of_le_of_lt (max x ⟨hx, ne⟩) l⟩

omit [FiniteDimensional ℝ W] in
private theorem nontrivial_face {k : ℕ} (h : F ∈ rankAt P v (k+1)) :
    F ∈ starFaces P v := by
  refine ⟨h.1, h.2.1, fun e => ?_⟩
  have z := h.2.2
  rw [e, dim_singleton] at z
  omega

/-- A face that meets the plane must contain the lone high vertex. -/
private theorem hit_star (h : IsPolytope P) {u : W →ₗ[ℝ] ℝ} {r : ℝ} (hi : r < u v)
    (lo : ∀ w ∈ P.extremePoints ℝ, w ≠ v → u w < r)
    (hf : IsFace P F) {x : W} (hx : x ∈ F) (hr : u x = r) : F ∈ starFaces P v := by
  obtain ⟨z, hz, high⟩ := highest (face_polytope h hf) hf.1 u
  rw [face_vertices hf] at hz
  have vz : z = v := by
    by_contra ne
    exact (lo z hz.1 ne).not_ge (hr ▸ high x hx)
  refine ⟨hf, vz ▸ hz.2, fun e => ?_⟩
  have eq : x = v := e.subset hx
  exact hi.ne (hr.symm.trans (congrArg u eq))

/-- Conversely the plane meets the inner part, strictly between the two extremes. -/
private theorem star_hit (h : IsPolytope P) {u : W →ₗ[ℝ] ℝ} {r : ℝ} (hi : r < u v)
    (lo : ∀ w ∈ P.extremePoints ℝ, w ≠ v → u w < r)
    (hf : F ∈ starFaces P v) :
    (∃ x ∈ innerPart P F, u x = r) ∧ (∃ y ∈ F, ∃ z ∈ F, u y ≠ u z) := by
  obtain ⟨face, vf, ne⟩ := hf
  have poly := face_polytope h face
  have pos : 0 < dim F := by
    by_contra! e
    obtain ⟨x, eq⟩ := dim_zero face.1 (Nat.eq_zero_of_le_zero e)
    have vx : v = x := eq.subset vf
    exact ne (by rw [vx]; exact eq)
  obtain ⟨w, hw, n⟩ := away poly pos v
  have wf := hw.1
  rw [face_vertices face] at hw
  obtain ⟨y, hy, low⟩ := highest poly face.1 (-u)
  obtain ⟨z, hz, high⟩ := highest poly face.1 u
  have low' (t) (ht : t ∈ F) : u y ≤ u t := neg_le_neg_iff.mp (low _ ht)
  have yl := lt_of_le_of_lt (low' w wf) (lo w hw.1 n)
  have zh := hi.trans_le (high v vf)
  exact ⟨(hit_iff h face hy.1 hz.1 low' high (yl.trans zh) r).mpr ⟨yl, zh⟩,
    y, hy.1, z, hz.1, (yl.trans zh).ne⟩

omit [FiniteDimensional ℝ W] in
private theorem at_rank (m : BijOn (· ∩ H) (starFaces P v) {G | IsFace (P ∩ H) G})
    (d : ∀ F ∈ starFaces P v, dim (F ∩ H) + 1 = dim F) (k : ℕ) :
    BijOn (· ∩ H) (rankAt P v (k+1)) {G | IsFace (P ∩ H) G ∧ dim G = k} := by
  refine ⟨fun F hf => ⟨m.1 (nontrivial_face hf), ?_⟩,
    fun _ hf _ hg => m.2.1 (nontrivial_face hf) (nontrivial_face hg), ?_⟩
  · exact Nat.succ.inj ((d F (nontrivial_face hf)).trans hf.2.2)
  · rintro G ⟨hg, dg⟩
    obtain ⟨F, hf, rfl⟩ := m.2.2 hg
    exact ⟨F, ⟨hf.1, hf.2.1, (d F hf).symm.trans (congrArg (· + 1) dg)⟩, rfl⟩

private theorem inner_face (h : IsPolytope P) {x : W} (hx : x ∈ P) :
    ∃! G, IsFace P G ∧ x ∈ innerPart P G := by
  obtain ⟨_, a, b, eq⟩ := walls h
  exact (faces h a b eq).2.2.1 x hx

/-- Step 1. Restricting the tight inequalities identifies the smallest face at
each section point. No particular choice of the height or the normal is made. -/
theorem every_plane (h : IsPolytope P) (d : dim P = 3) (hv : v ∈ P.extremePoints ℝ)
    (sep : Separates P v H) : Figure P v H := by
  obtain ⟨u, r, rfl, hi, lo⟩ := sep
  let T := {x | u x = r}
  have poly := section_polytope h u r
  have cut (F) (hf : F ∈ starFaces P v) : IsFace (P ∩ T) (F ∩ T) ∧
      innerPart (P ∩ T) (F ∩ T) = innerPart P F ∩ T :=
    section_face h hf.1 (star_hit h hi lo hf).1
  have drop (F) (hf : F ∈ starFaces P v) : dim (F ∩ T) + 1 = dim F :=
    section_dim h hf.1 (star_hit h hi lo hf).1 (star_hit h hi lo hf).2
  have reflects (F K) (hf : F ∈ starFaces P v) (hk : K ∈ starFaces P v)
      (sub : F ∩ T ⊆ K ∩ T) : F ⊆ K := by
    obtain ⟨x, hx, xr⟩ := (star_hit h hi lo hf).1
    have xk := (sub ⟨hx.1, xr⟩).1
    obtain ⟨_, a, b, eq⟩ := walls h
    have both := (faces h a b eq).1.2.2.1 F K hf.1 hk.1 ⟨x, hx.1, xk⟩
    exact (hx.2 _ both inter_subset_left ⟨hx.1, xk⟩) ▸ inter_subset_right
  have bij : BijOn (· ∩ T) (starFaces P v) {G | IsFace (P ∩ T) G} := by
    refine ⟨fun F hf => (cut F hf).1, fun F hf K hk eq =>
      Subset.antisymm (reflects F K hf hk eq.subset) (reflects K F hk hf eq.symm.subset), ?_⟩
    intro G hg
    change IsFace (P ∩ T) G at hg
    obtain ⟨x, hx⟩ := inner_nonempty poly hg
    have xt := hg.subset hx.1
    obtain ⟨F, ⟨hf, xf⟩, -⟩ := inner_face h xt.1
    have fs := hit_star h hi lo hf xf.1 xt.2
    refine ⟨F, fs, (inner_face poly xt).unique ⟨(cut F fs).1, ?_⟩ ⟨hg, hx⟩⟩
    rw [(cut F fs).2]
    exact ⟨xf, xt.2⟩
  have self : P ∈ starFaces P v :=
    nontrivial_face (k := 2) ⟨isFace_self ⟨v, hv.1⟩, hv.1, d⟩
  refine ⟨poly, (cut _ self).1.1, Nat.succ.inj ((drop _ self).trans d), bij, drop,
    ?_, at_rank bij drop 1, fun e he F hf =>
    ⟨reflects e F (nontrivial_face (k := 0) he) (nontrivial_face (k := 1) hf),
      fun sub => inter_subset_inter sub (Subset.refl _)⟩⟩
  have corners := at_rank bij drop 0
  have eq : {G | IsFace (P ∩ T) G ∧ dim G = 0} =
      {G | ∃ x ∈ (P ∩ T).extremePoints ℝ, G = {x}} := Set.ext (face_dim_zero poly)
  rw [eq] at corners
  exact corners

end Plane

open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry Exchanges Paths Counts Circuits
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared

/-- Finite walks, including the walk with no exchanges. -/
def reach {S : Type*} (r s : S → S) : S → S → Prop :=
  Relation.ReflTransGen (fun x y => y = r x ∨ y = s x)

def reachAll {S : Type*} (r s t : S → S) : S → S → Prop :=
  Relation.ReflTransGen (fun x y => y = r x ∨ y = s x ∨ y = t x)

section Pairs

variable {S T : Type*} {r s : Flip S} {X : S → T}

/-- Convert the invariant-predicate description of an orbit to an actual finite walk. -/
private theorem routes (lab : Labels r s X) (x y : S) :
    reach r s x y ↔ X x = X y := by
  rw [lab.labels]
  constructor
  · intro w
    induction w with
    | refl => rfl
    | @tail z y _ step ih =>
      rcases step with rfl | rfl
      · exact ih.trans (first r s z).symm
      · exact ih.trans (second r s z).symm
  · intro h
    exact (same.mp h (reach r s x)
      (holds (fun _ hz => Relation.ReflTransGen.tail hz (.inl rfl)))
      (holds (fun _ hz => Relation.ReflTransGen.tail hz (.inr rfl)))).mp .refl

/-- Step 3 for one polygon. Its number of sides can vary from orbit to orbit.
The two disjoint half-walks in Circuits.size have equal length. -/
private theorem orbit [Finite S] (lab : Labels r s X) (N : T → ℕ)
    (card : ∀ x, Nat.card (fibre X x) = 2 * N (X x)) (i : T) :
    Nat.card {x // X x = i} = 2 * N i ∧
    ∀ x, X x = i → (∀ y, reach r s x y ↔ X y = i) ∧ (r.act ∘ s.act)^[N i] x = x := by
  obtain ⟨z, rfl⟩ := lab.onto i
  refine ⟨card z, fun x hx => ⟨?_, ?_⟩⟩
  · intro y
    rw [routes lab, hx, eq_comm]
  · have eq : fibre X x = fibre (key r s) x :=
      congrArg Subtype (funext fun y => propext (lab.labels y x))
    have d := card x
    rw [eq, size, hx] at d
    have e : N (X z) = minimalPeriod (turn r s) x := by omega
    rw [e]
    exact iterate_minimalPeriod

end Pairs

variable (P : Solid W)

/-- The three specific exchanges are a, b and c. The biconditionals specify
both existence and uniqueness of the other flag. Parts (a), (b), (c), (d). -/
theorem certificate :
    (∀ x y : Flag P,
      (y = a P x ↔ y ≠ x ∧ y.e = x.e ∧ y.f = x.f) ∧
      (y = b P x ↔ y ≠ x ∧ y.v = x.v ∧ y.f = x.f) ∧
      (y = c P x ↔ y ≠ x ∧ y.v = x.v ∧ y.e = x.e)) ∧
    Involutive (a P).act ∧ Involutive (b P).act ∧ Involutive (c P).act ∧
    Function.Commute (a P).act (c P).act ∧
    (∀ e : Edge P, (aboveEdge e).ncard = 2) ∧
    (∀ x y, reachAll (a P) (b P) (c P) x y) ∧
    (∀ F : Facet P, Nat.card {x : Flag P // x.f = F} = 2 * (verts F).ncard ∧
      ∀ x : Flag P, x.f = F → (∀ y, reach (a P) (b P) x y ↔ y.f = F) ∧
        ((a P).act ∘ (b P).act)^[(verts F).ncard] x = x) ∧
    (∀ v : Vertex P, Nat.card {x : Flag P // x.v = v} = 2 * (through v).ncard ∧
      ∀ x : Flag P, x.v = v → (∀ y, reach (b P) (c P) x y ↔ y.v = v) ∧
        ((b P).act ∘ (c P).act)^[(through v).ncard] x = x) ∧
    (∀ e : Edge P, Nat.card {x : Flag P // x.e = e} = 4 ∧
      ∀ x : Flag P, x.e = e → ∀ y, reach (a P) (c P) x y ↔ y.e = e) ∧
    ∀ v : Vertex P, (∃ H, Separates P.body v.val H) ∧
      ∀ H, Separates P.body v.val H → Figure P.body v.val H := by
  refine ⟨?_, (a P).twice, (b P).twice, (c P).twice, (flags P).commute, covers, ?_,
    orbit lab_f (fun f => (verts f).ncard) at_f, orbit lab_v (fun v => (through v).ncard) at_v,
    fun e => ?_, fun v => ⟨exists_plane P.poly P.three v.property,
      fun _ => every_plane P.poly P.three v.property⟩⟩
  · intro x y
    exact ⟨⟨by rintro rfl; exact ⟨(a P).move x, rfl, rfl⟩,
        fun h => (by_a x y h.2.1 h.2.2).resolve_left h.1⟩,
      ⟨by rintro rfl; exact ⟨(b P).move x, rfl, rfl⟩,
        fun h => (by_b x y h.2.1 h.2.2).resolve_left h.1⟩,
      ⟨by rintro rfl; exact ⟨(c P).move x, rfl, rfl⟩,
        fun h => (by_c x y h.2.1 h.2.2).resolve_left h.1⟩⟩
  · intro x y
    -- Paths.flags joins vertex orbits along the edges of a Balinski path.
    exact ((flags P).connected (reachAll (a P) (b P) (c P) x)
      (holds (fun _ hz => Relation.ReflTransGen.tail hz (.inl rfl)))
      (holds (fun _ hz => Relation.ReflTransGen.tail hz (.inr (.inl rfl))))
      (holds (fun _ hz => Relation.ReflTransGen.tail hz (.inr (.inr rfl)))) x y).mp .refl
  · have h := orbit lab_e (fun _ => 2) at_e e
    exact ⟨h.1, fun x hx => (h.2 x hx).1⟩

end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis3.Flags
