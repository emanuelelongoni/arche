import Arche.Lessons.Polytopes.Balinski
import Arche.Lessons.Polytopes.CubeNumbers
import Arche.Lessons.Polytopes.Cyclic

/-! x.geo.walls.cut-net.solution: the net of the cube falls apart without the neighbours of one
corner, and the net of a cyclic polytope never falls apart. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.CutNet
open Polytopes Polytopes.Shared TwoDescriptions Faces Cube

variable {d : ℕ}

lemma cube_vertex {v : Fin d → ℝ} : v ∈ (cube d).extremePoints ℝ ↔ ∀ i, v i = 0 ∨ v i = 1 := by
  classical
  rw [CubeNumbers.vertices]
  constructor
  · rintro ⟨B, rfl⟩ i
    rw [CubeNumbers.corner_apply]
    split_ifs <;> simp
  · intro h
    refine ⟨Finset.univ.filter fun i => v i = 1, funext fun i => ?_⟩
    rw [CubeNumbers.corner_apply]
    rcases h i with e | e <;> simp [e]

/-- Step 1. Two vertices of the cube are joined exactly if they differ in one coordinate. -/
lemma cube_adj {v w : Fin d → ℝ} (hv : v ∈ (cube d).extremePoints ℝ)
    (hw : w ∈ (cube d).extremePoints ℝ) :
    Adj (cube d) v w ↔ ∃ i, v i ≠ w i ∧ ∀ j, j ≠ i → v j = w j := by
  classical
  constructor
  · rintro ⟨ne, hF⟩
    obtain ⟨A, B, -, e⟩ := face_part hF
    have one := Shared2.dim_segment ne
    rw [e, part_dim, Finset.card_eq_one] at one
    obtain ⟨i, rfl⟩ := one
    have hv' : v ∈ part {i} B := e ▸ left_mem_segment ℝ v w
    have hw' : w ∈ part {i} B := e ▸ right_mem_segment ℝ v w
    have same (j) (hj : j ≠ i) : v j = w j := by
      rw [hv'.2 j (by simpa using hj), hw'.2 j (by simpa using hj)]
    refine ⟨i, fun h => ne (funext fun j => ?_), same⟩
    by_cases hj : j = i
    · exact hj ▸ h
    · exact same j hj
  · rintro ⟨i, ne, same⟩
    have nvw : v ≠ w := fun e => ne (congrFun e i)
    refine ⟨nvw, ?_⟩
    let B : Finset (Fin d) := Finset.univ.filter fun j => v j = 1
    have hF := part_face {i} B
    have mv : v ∈ part {i} B := by
      refine ⟨hv.1, fun j _ => ?_⟩
      rcases cube_vertex.mp hv j with e | e <;> simp [B, e]
    have mw : w ∈ part {i} B := ⟨hw.1, fun j hj => by
      rw [← same j (by simpa using hj)]
      exact mv.2 j hj⟩
    rw [← eq_segment (face_polytope cube_polytope hF) (by rw [part_dim]; simp)
      (by rw [face_vertices hF]; exact ⟨hv, mv⟩) (by rw [face_vertices hF]; exact ⟨hw, mw⟩) nvw]
    exact hF

/-- The vertices of the cube with exactly one coordinate `1`. -/
def ring (d : ℕ) : Set ((cube d).extremePoints ℝ) := {v | ∃! i, (v : Fin d → ℝ) i = 1}

/-- The corner with a constant coordinate `0` or `1`. -/
def const (r : ℝ) (h : r = 0 ∨ r = 1) : (cube d).extremePoints ℝ :=
  ⟨fun _ => r, cube_vertex.mpr fun _ => h⟩

/-- The neighbours of `0` are these vertices. -/
lemma ring_iff (v : (cube d).extremePoints ℝ) :
    v ∈ ring d ↔ (edgeGraph (cube d)).Adj (const 0 (.inl rfl)) v := by
  change _ ↔ Adj (cube d) _ _
  rw [cube_adj (const 0 (.inl rfl)).2 v.2]
  have h := cube_vertex.mp v.2
  constructor
  · rintro ⟨i, hi, only⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · change (0 : ℝ) ≠ _
      rw [hi]
      norm_num
    · exact ((h j).resolve_right fun e => hj (only j e)).symm
  · rintro ⟨i, hi, same⟩
    refine ⟨i, (h i).resolve_left fun e => hi e.symm, fun j hj => ?_⟩
    by_contra ne
    have : (0 : ℝ) = (v : Fin d → ℝ) j := same j ne
    have hj : (v : Fin d → ℝ) j = 1 := hj
    rw [hj] at this
    norm_num at this

lemma ring_card : (ring d).ncard = d := by
  classical
  let f : Fin d → (cube d).extremePoints ℝ := fun i =>
    ⟨Pi.single i 1, cube_vertex.mpr fun j => by by_cases h : j = i <;> simp [h]⟩
  have inj : Function.Injective f := fun i j e => by
    have := congrFun (congrArg Subtype.val e) i
    by_contra ne
    simp [f, ne] at this
  have : ring d = range f := by
    ext v
    constructor
    · rintro ⟨i, hi, only⟩
      refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
      by_cases h : j = i
      · subst h
        simp [f, hi]
      · have := (cube_vertex.mp v.2 j).resolve_right fun e => h (only j e)
        simp [f, h, this]
    · rintro ⟨i, rfl⟩
      refine ⟨i, by simp [f], fun j hj => ?_⟩
      by_contra ne
      simp [f, ne] at hj
  rw [this, ← image_univ, ncard_image_of_injective _ inj, ncard_univ]
  simp

lemma alone {V : Type*} {G : SimpleGraph V} {a b : V} (no : ∀ x, ¬ G.Adj a x)
    (h : G.Reachable a b) : a = b := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons h _ => exact (no _ h).elim

/-- x.geo.walls.cut-net.solution. (a) The rule for the edges of the cube; the `d` vertices with
exactly one coordinate `1` are the neighbours of `0`; without them the corners `0` and `(1, ..., 1)`
are not connected; and fewer than `d` vertices are not enough. (b) A polytope of dimension `4` with
`6` vertices whose net stays connected, whichever vertices are removed. -/
theorem cut_net :
    (∀ d : ℕ, 2 ≤ d → (IsPolytope (cube d) ∧ dim (cube d) = d) ∧
      (∀ v w : (cube d).extremePoints ℝ, (edgeGraph (cube d)).Adj v w ↔
        ∃ i, (v : Fin d → ℝ) i ≠ (w : Fin d → ℝ) i ∧
          ∀ j, j ≠ i → (v : Fin d → ℝ) j = (w : Fin d → ℝ) j) ∧
      (ring d).ncard = d ∧
      (∃ (h0 : const 0 (.inl rfl) ∈ (ring d)ᶜ) (h1 : const 1 (.inr rfl) ∈ (ring d)ᶜ),
        ¬ ((edgeGraph (cube d)).induce (ring d)ᶜ).Reachable ⟨_, h0⟩ ⟨_, h1⟩) ∧
      ¬ ((edgeGraph (cube d)).induce (ring d)ᶜ).Preconnected ∧
      ∀ X : Set ((cube d).extremePoints ℝ), X.ncard ≤ d - 1 →
        ((edgeGraph (cube d)).induce Xᶜ).Preconnected) ∧
    ∃ P : Set (Fin 4 → ℝ), (IsPolytope P ∧ dim P = 4 ∧ (P.extremePoints ℝ).ncard = 6) ∧
      ∀ X : Set (P.extremePoints ℝ), ((edgeGraph P).induce Xᶜ).Preconnected := by
  constructor
  · intro d hd
    have h0 : const 0 (.inl rfl) ∈ (ring d)ᶜ := by
      rintro ⟨i, hi, -⟩
      exact zero_ne_one hi
    have h1 : const 1 (.inr rfl) ∈ (ring d)ᶜ := by
      rintro ⟨i, -, only⟩
      have := (only ⟨0, by omega⟩ rfl).trans (only ⟨1, by omega⟩ rfl).symm
      simp at this
    -- no edge is left at `0`
    have apart : ¬ ((edgeGraph (cube d)).induce (ring d)ᶜ).Reachable ⟨_, h0⟩ ⟨_, h1⟩ := by
      intro r
      have := congrFun (congrArg (fun v => ((v : (cube d).extremePoints ℝ) : Fin d → ℝ))
        (congrArg Subtype.val (alone (fun x a => (x.2 : x.1 ∉ ring d) ((ring_iff _).mpr a)) r))) ⟨0, by omega⟩
      exact zero_ne_one this
    refine ⟨⟨cube_polytope, CubeNumbers.dim_cube⟩, fun v w => cube_adj v.2 w.2, ring_card,
      ⟨h0, h1, apart⟩, fun c => apart (c _ _), fun X hX => ?_⟩
    exact Balinski.balinski cube_polytope (by rw [CubeNumbers.dim_cube]; omega) X
      (by rwa [CubeNumbers.dim_cube])
  · have mono : StrictMono fun i : Fin 6 => (i : ℝ) := fun i j h => Nat.cast_lt.mpr h
    obtain ⟨⟨-, dim, -⟩, ⟨-, vert, inj, adj⟩, -⟩ :=
      Cyclic.cyclicPolytope (d := 4) (by norm_num) (by norm_num) mono
    refine ⟨Cyclic.cyclic 4 fun i : Fin 6 => (i : ℝ), ⟨Shared2.polytope_range _, dim, ?_⟩, ?_⟩
    · rw [vert, ← image_univ, ncard_image_of_injective _ inj, ncard_univ]
      simp
    · rintro X ⟨⟨v, hv⟩, vX⟩ ⟨⟨w, hw⟩, wX⟩
      by_cases e : v = w
      · subst e
        rfl
      · have hv' := hv
        have hw' := hw
        rw [vert] at hv' hw'
        obtain ⟨i, rfl⟩ := hv'
        obtain ⟨j, rfl⟩ := hw'
        refine SimpleGraph.Adj.reachable ?_
        exact adj le_rfl i j fun h => e (h ▸ rfl)

end Arche.Lessons.Next.N10Walls.CutNet
