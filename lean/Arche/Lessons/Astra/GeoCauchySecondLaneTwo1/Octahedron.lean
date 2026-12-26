import Mathlib

/-! The regular octahedron with its north pole folded onto its south pole. -/
namespace Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Octahedron
open InnerProductGeometry
open scoped RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Vertex := Fin 3 × Bool
abbrev Face := Fin 3 → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1
def X (u : Vertex) : E := EuclideanSpace.single u.1 (sign u.2)
def Y (u : Vertex) : E := X (u.1, if u.1 = 2 then false else u.2)

/-- A face picks one of the two ends of each axis. -/
def On (F : Face) (u : Vertex) := F u.1 = u.2
def normal (F : Face) : E := WithLp.toLp 2 fun i => sign (F i)

/-- The two facets on an edge have their third vertices on the unused axis. -/
def third (u v : Vertex) : Fin 3 := -(u.1 + v.1)
def side (Z : Vertex → E) (u v : Vertex) (b : Bool) : E :=
  Z (third u v, b) - (1/2 : ℝ) • (Z u + Z v)
def θ (Z : Vertex → E) (u v : Vertex) : ℝ :=
  angle (side Z u v true) (side Z u v false)

def Shrinks (u v : Vertex) := u.1 ≠ v.1 ∧ θ Y u v < θ X u v

private lemma axis (u v : Vertex) (h : u.1 ≠ v.1) :
    third u v ≠ u.1 ∧ third u v ≠ v.1 ∧ (third u v = 2 ↔ u.1 ≠ 2 ∧ v.1 ≠ 2) := by
  exact (by decide : ∀ i j : Fin 3, i ≠ j → -(i+j) ≠ i ∧ -(i+j) ≠ j ∧
    (-(i+j) = 2 ↔ i ≠ 2 ∧ j ≠ 2)) _ _ h

private lemma support (F : Face) (u : Vertex) :
    ⟪X u, normal F⟫ ≤ 1 ∧ (⟪X u, normal F⟫ = 1 ↔ On F u) := by
  simp only [X, normal, On, EuclideanSpace.inner_single_left, RCLike.conj_to_real]
  cases h : F u.1 <;> cases k : u.2 <;> norm_num [sign]

/-- The two configurations have the same unit lengths and orthogonal axes. -/
def Axes (Z : Vertex → E) := (∀ u, ⟪Z u, Z u⟫ = 1) ∧
  ∀ u v, u.1 ≠ v.1 → ⟪Z u, Z v⟫ = 0

private lemma axesX : Axes X := by
  constructor
  · intro u
    cases h : u.2 <;> simp [X, h, sign]
  · intro u v h
    simp [X, EuclideanSpace.inner_single_left, h]

private lemma axesY : Axes Y :=
  ⟨fun _ => axesX.1 _, fun _ _ h => axesX.2 _ _ h⟩

private lemma edge (Z : Vertex → E) (a : Axes Z) (u v : Vertex) (h : u.1 ≠ v.1) :
    dist (Z u) (Z v) = Real.sqrt 2 := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_sub_right, a.1, a.1, a.2 u v h, a.2 v u h.symm]
  norm_num

private lemma perp (Z : Vertex → E) (a : Axes Z) (u v : Vertex) (h : u.1 ≠ v.1) (b : Bool) :
    ⟪side Z u v b, Z v - Z u⟫ = 0 := by
  obtain ⟨hu, hv, -⟩ := axis u v h
  simp only [side, inner_sub_left, inner_sub_right, real_inner_smul_left, inner_add_left,
    a.1, a.2 u v h, a.2 v u h.symm, a.2 (third u v, b) u hu, a.2 (third u v, b) v hv]
  ring

private lemma dot (Z : Vertex → E) (a : Axes Z) (u v : Vertex) (h : u.1 ≠ v.1) (b c : Bool) :
    ⟪side Z u v b, side Z u v c⟫ = ⟪Z (third u v, b), Z (third u v, c)⟫ + 1/2 := by
  obtain ⟨hu, hv, -⟩ := axis u v h
  simp only [side, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, a.1, a.2 u v h, a.2 v u h.symm,
    a.2 (third u v, b) u hu, a.2 (third u v, b) v hv,
    a.2 u (third u v, c) hu.symm, a.2 v (third u v, c) hv.symm]
  ring

private lemma opening (Z : Vertex → E) (a : Axes Z) (u v : Vertex) (h : u.1 ≠ v.1) :
    θ Z u v = Real.arccos ((⟪Z (third u v, true), Z (third u v, false)⟫ + 1/2) / (3/2)) := by
  have hn (b : Bool) : ‖side Z u v b‖ = Real.sqrt (3/2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, dot Z a u v h, a.1]
    norm_num
  rw [θ, angle, dot Z a u v h, hn, hn, Real.mul_self_sqrt (by norm_num)]

private lemma opposite (i : Fin 3) : ⟪X (i,true), X (i,false)⟫ = -1 := by
  simp [X, sign, EuclideanSpace.inner_single_left]

private lemma angles (u v : Vertex) (h : u.1 ≠ v.1) :
    θ X u v = Real.arccos (-1/3) ∧
    θ Y u v = if u.1 ≠ 2 ∧ v.1 ≠ 2 then 0 else θ X u v := by
  rw [opening X axesX u v h, opposite, opening Y axesY u v h]
  constructor
  · congr 1; norm_num
  · simp only [← (axis u v h).2.2]
    by_cases he : third u v = 2
    · simp only [Y, he, ↓reduceIte, axesX.1]
      norm_num
    · simp only [Y, he, ↓reduceIte, opposite]

private lemma shrinks (u v : Vertex) :
    Shrinks u v ↔ u.1 ≠ v.1 ∧ u.1 ≠ 2 ∧ v.1 ≠ 2 := by
  unfold Shrinks
  by_cases h : u.1 ≠ v.1
  · obtain ⟨h₁, h₂⟩ := angles u v h
    rw [h₂, h₁]
    have hp : 0 < Real.arccos (-1/3) := Real.arccos_pos.mpr (by norm_num)
    split <;> simp_all
  · simp [h]

private lemma face_dist (F : Face) (u v : Vertex) (hu : On F u) (hv : On F v) :
    dist (Y u) (Y v) = dist (X u) (X v) := by
  by_cases h : u.1 = v.1
  · have e : u = v := Prod.ext h (hu.symm.trans ((congrArg F h).trans hv))
    simp [e]
  · rw [edge Y axesY u v h, edge X axesX u v h]

private lemma noIso : ¬∃ g : E → E, Isometry g ∧ ∀ u, g (X u) = Y u := by
  rintro ⟨g, hg, he⟩
  have h : X (2,true) = X (2,false) := hg.injective (by rw [he, he]; rfl)
  have := opposite 2
  rw [h, axesX.1] at this
  norm_num at this

open scoped Classical in
/-- Each unoriented edge is counted once, with its lower-numbered axis first. -/
def Example : Prop :=
  (∀ F u, ⟪X u, normal F⟫ ≤ 1 ∧ (⟪X u, normal F⟫ = 1 ↔ On F u)) ∧
  (∀ F u v, On F u → On F v → dist (Y u) (Y v) = dist (X u) (X v)) ∧
  (∀ u v : Vertex, u.1 ≠ v.1 →
    (∀ b : Bool, ∃! F : Face, On F u ∧ On F v ∧ On F (third u v, b)) ∧
    dist (X u) (X v) = Real.sqrt 2 ∧
    (∀ b, ⟪side X u v b, X v - X u⟫ = 0 ∧ ⟪side Y u v b, Y v - Y u⟫ = 0) ∧
    θ X u v = Real.arccos (-1/3) ∧
    θ Y u v = if u.1 ≠ 2 ∧ v.1 ≠ 2 then 0 else θ X u v) ∧
  (∀ u v, Shrinks u v ↔ u.1 ≠ v.1 ∧ u.1 ≠ 2 ∧ v.1 ≠ 2) ∧
  (Finset.univ.filter (fun p : Vertex × Vertex => p.1.1 < p.2.1 ∧ Shrinks p.1 p.2)).card = 4 ∧
  (∀ u : Vertex, (Finset.univ.filter (Shrinks u)).card = if u.1 = 2 then 0 else 2) ∧
  (∀ u : Vertex, u.1 ≠ 2 → ¬∃ F : Face, ∀ v, Shrinks u v → On F v) ∧
  ¬∃ g : E → E, Isometry g ∧ ∀ u, g (X u) = Y u

theorem certificate : Example := by
  refine ⟨support, face_dist, fun u v h =>
    ⟨?_, edge X axesX u v h, fun b => ⟨perp X axesX u v h b, perp Y axesY u v h b⟩,
      angles u v h⟩, shrinks, ?_, ?_, ?_, noIso⟩
  · intro b
    obtain ⟨hu, hv, -⟩ := axis u v h
    let F (i : Fin 3) := if i = u.1 then u.2 else if i = v.1 then v.2 else b
    refine ⟨F, ⟨by simp [On, F], by simp [On, F, h.symm], by simp [On, F, hu, hv]⟩, ?_⟩
    rintro G ⟨gu, gv, gb⟩
    funext i
    by_cases hi : i = u.1
    · subst i; simpa [F] using (show G u.1 = u.2 from gu)
    by_cases hj : i = v.1
    · subst i; simpa [F, hi] using (show G v.1 = v.2 from gv)
    have he : i = third u v := (by decide : ∀ i j k : Fin 3, j ≠ k → i ≠ j → i ≠ k →
      i = -(j+k)) i u.1 v.1 h hi hj
    subst i
    simpa [F, hu, hv] using (show G (third u v) = b from gb)
  · simp only [shrinks]
    decide
  · have eq (u : Vertex) : Shrinks u = fun v : Vertex => u.1 ≠ v.1 ∧ u.1 ≠ 2 ∧ v.1 ≠ 2 :=
      funext fun v => propext (shrinks u v)
    simp only [eq]
    decide
  · simp only [shrinks, On]
    decide

end
end Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Octahedron
