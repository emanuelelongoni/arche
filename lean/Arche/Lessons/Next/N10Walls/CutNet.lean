import Arche.Lessons.Polytopes.Balinski
import Arche.Lessons.Polytopes.CubeNumbers
import Arche.Lessons.Polytopes.Shared2

/-! x.geo.walls.cut-net.solution: the net of the cube falls apart without the neighbours of one
corner, and the net of the hull of two triangles in `ℝ⁴` never falls apart. -/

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

/-- Step 2. The six points `(p_i, 0)` and `(0, p_i)` of `ℝ⁴`, with `p_1 = (1, 0)`, `p_2 = (0, 1)`,
`p_3 = (-1, -1)`. -/
def six : Fin 6 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, -1]]

/-- The hull of the two triangles. -/
def solid : Set (Fin 4 → ℝ) := convexHull ℝ (range six)

/-- The coefficients of the functions `f_i(x_1, x_2)` and `f_i(x_3, x_4)`. -/
noncomputable def coef : Fin 6 → Fin 4 → ℝ :=
  ![![1, -1/2, 0, 0], ![-1/2, 1, 0, 0], ![-1/2, -1/2, 0, 0],
    ![0, 0, 1, -1/2], ![0, 0, -1/2, 1], ![0, 0, -1/2, -1/2]]

/-- These functions. -/
noncomputable def f (i : Fin 6) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := ∑ j, coef i j • LinearMap.proj j

/-- `f_i` has the value `1` at the point `i`, `-1/2` at the other points of its triangle and `0` on the
other triangle. -/
lemma f_six (i j : Fin 6) : f i (six j) =
    if i = j then 1 else if (i.val < 3 ↔ j.val < 3) then -1/2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [f, coef, six, Fin.sum_univ_four] <;> norm_num

/-- The point `0` is the average of the six points. -/
lemma average : (0 : Fin 4 → ℝ) = ∑ i, (1 / 6 : ℝ) • six i := by
  ext j
  fin_cases j <;> simp [six, Fin.sum_univ_six]

lemma zero_mem : (0 : Fin 4 → ℝ) ∈ solid := by
  rw [average]
  exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) (by simp)
    fun i _ => Shared2.range_sub six i

/-- The points span `ℝ⁴`, so the dimension is `4`. -/
lemma dim_solid : dim solid = 4 := by
  have mem (i) : six i ∈ vectorSpan ℝ solid := by
    have := vsub_mem_vectorSpan ℝ (Shared2.range_sub six i) zero_mem
    rwa [vsub_eq_sub, sub_zero] at this
  have top : vectorSpan ℝ solid = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have e : x = x 0 • six 0 + x 1 • six 1 + x 2 • six 3 + x 3 • six 4 := by
      ext j
      fin_cases j <;> simp [six]
    rw [e]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (mem 0)) (Submodule.smul_mem _ _ (mem 1)))
      (Submodule.smul_mem _ _ (mem 3))) (Submodule.smul_mem _ _ (mem 4))
  rw [dim, top, finrank_top, finrank_fin_fun]

/-- `f_i` is largest only at the point `i`, so all six points are vertices. -/
lemma vertices_solid : solid.extremePoints ℝ = range six :=
  Shared2.extreme_range six fun i => by
    have := Shared2.face_hull six (singleton_nonempty i) (f i) 1
      (by rintro _ rfl; simp [f_six])
      (fun j hj => by
        rw [f_six, ite_eq_right fun e => hj e.symm]
        split_ifs <;> norm_num)
    simpa using this

lemma six_inj : Function.Injective six := fun i j e => by
  by_contra ne
  have := f_six i i
  rw [e, f_six, ite_eq_right ne, ite_eq_left rfl] at this
  split_ifs at this <;> norm_num at this

/-- Any two of the points are joined by an edge: `f_i + f_k` is largest exactly on the segment, with
the value `1/2` for two points of one triangle and `1` for points of different triangles. -/
lemma adj_solid {i k : Fin 6} (ne : i ≠ k) : Adj solid (six i) (six k) := by
  refine ⟨six_inj.ne ne, ?_⟩
  have := Shared2.face_hull six (insert_nonempty i {k}) (f i + f k)
    (if (i.val < 3 ↔ k.val < 3) then 1/2 else 1)
    (by
      intro j hj
      rw [LinearMap.add_apply, f_six, f_six]
      revert ne hj
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp <;> norm_num)
    (by
      intro j hj
      rw [LinearMap.add_apply, f_six, f_six]
      revert ne hj
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp <;> norm_num)
  rwa [image_pair, convexHull_pair] at this

/-- x.geo.walls.cut-net.solution. (a) The rule for the edges of the cube; the `d` vertices with
exactly one coordinate `1` are the neighbours of `0`; without them the corners `0` and `(1, ..., 1)`
are not connected; and fewer than `d` vertices are not enough. (b) The hull of the six points `six i`
is a polytope of dimension `4` with these six vertices. Any two of them are joined by an edge, and
the net stays connected, whichever vertices are removed. -/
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
    (IsPolytope solid ∧ dim solid = 4 ∧ solid.extremePoints ℝ = range six ∧
      (solid.extremePoints ℝ).ncard = 6) ∧
    (∀ v w : solid.extremePoints ℝ, v ≠ w → (edgeGraph solid).Adj v w) ∧
    ∀ X : Set (solid.extremePoints ℝ), ((edgeGraph solid).induce Xᶜ).Preconnected := by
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
  · have join (v w : solid.extremePoints ℝ) (ne : v ≠ w) : (edgeGraph solid).Adj v w := by
      obtain ⟨v, hv⟩ := v
      obtain ⟨w, hw⟩ := w
      have hv' := hv
      have hw' := hw
      rw [vertices_solid] at hv' hw'
      obtain ⟨i, rfl⟩ := hv'
      obtain ⟨j, rfl⟩ := hw'
      exact adj_solid fun e => ne (by subst e; rfl)
    refine ⟨⟨Shared2.polytope_range six, dim_solid, vertices_solid, ?_⟩, join, fun X v w => ?_⟩
    · rw [vertices_solid, ← image_univ, ncard_image_of_injective _ six_inj, ncard_univ]
      simp
    · by_cases e : v = w
      · rw [e]
      · exact SimpleGraph.Adj.reachable (join v.1 w.1 fun k => e (Subtype.ext k))

end Arche.Lessons.Next.N10Walls.CutNet
