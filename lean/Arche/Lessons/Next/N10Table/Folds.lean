import Arche.Lessons.Conics.Reflection
import Mathlib.Geometry.Euclidean.PerpBisector

/-!
# Tangents by folding

Certificate for `geo.table.folds.proof`. The line of all points that have the same distance from `F₁` and `G`
is Mathlib's `AffineSubspace.perpBisector F₁ G`.
-/

namespace Arche.Lessons.Next.N10Table.Folds

open Metric EuclideanGeometry AffineSubspace
open Arche.Lessons.Conics.Focal (Plane ellipse)
open Arche.Lessons.Conics.Reflection (tangent self_mem reflection_ellipse mem_tangent h)

/-- The tangent is a line: it is not the whole plane. -/
lemma tangent_finrank {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {P : Plane} (hP : P ∈ ellipse a b) :
    Module.finrank ℝ (tangent a b P).direction = 1 := by
  have hP' : P 0 ^ 2 / a ^ 2 + P 1 ^ 2 / b ^ 2 = 1 := hP
  -- a vector of the direction, and a vector that is not in it
  have mem (V : Plane) : V ∈ (tangent a b P).direction ↔ P 0 * V 0 / a ^ 2 + P 1 * V 1 / b ^ 2 = 0 := by
    rw [← vadd_mem_iff_mem_direction V (self_mem hP), mem_tangent]
    simp only [h, vadd_eq_add, PiLp.add_apply]
    constructor <;> intro e
    · linear_combination e - hP'
    · linear_combination e + hP'
  have hW : (!₂[-(P 1 / b ^ 2), P 0 / a ^ 2] : Plane) ∈ (tangent a b P).direction := by
    rw [mem]; simp; ring
  have hW0 : (!₂[-(P 1 / b ^ 2), P 0 / a ^ 2] : Plane) ≠ 0 := by
    intro e
    have e0 := congrArg (fun X : Plane => X 0) e
    have e1 := congrArg (fun X : Plane => X 1) e
    simp [ha.ne', hb.ne'] at e0 e1
    rw [e0, e1] at hP'
    norm_num at hP'
  have low : 0 < Module.finrank ℝ (tangent a b P).direction :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, hW⟩, fun e => hW0 (congrArg Subtype.val e)⟩
  have up : Module.finrank ℝ (tangent a b P).direction < 2 := by
    have : (tangent a b P).direction ≠ ⊤ := by
      intro e
      have hPP : P ∈ (tangent a b P).direction := e ▸ Submodule.mem_top
      rw [mem] at hPP
      have : P 0 * P 0 / a ^ 2 + P 1 * P 1 / b ^ 2 = 1 := by rw [← hP']; ring
      linarith
    have := Submodule.finrank_lt this
    rwa [finrank_euclideanSpace_fin] at this
  omega

/-- If `G ≠ F` is the mirror image of `F` in a line `l`, then `l` consists of the points with the same distance
from `F` and `G`. -/
lemma line_eq (l : AffineSubspace ℝ Plane) [Nonempty l] (hl : Module.finrank ℝ l.direction = 1) (F : Plane)
    (ne : reflection l F ≠ F) : l = perpBisector F (reflection l F) := by
  have le : l ≤ perpBisector F (reflection l F) := fun X hX => by
    rw [mem_perpBisector_iff_dist_eq]
    exact (dist_reflection_eq_of_mem l hX F).symm
  refine eq_of_direction_eq_of_nonempty_of_le ?_ ⟨_, (Classical.arbitrary l).2⟩ le
  refine Submodule.eq_of_le_of_finrank_eq (direction_le le) ?_
  rw [hl, direction_perpBisector]
  have h1 := (Submodule.span ℝ {reflection l F -ᵥ F}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (vsub_ne_zero.2 ne), finrank_euclideanSpace_fin] at h1
  omega

/-- The line `ℓ_G` determines `G` as the mirror image of `F₁`. -/
lemma mirror (F G : Plane) : ∃ _ : Nonempty (perpBisector F G), reflection (perpBisector F G) F = G :=
  ⟨⟨⟨_, midpoint_mem_perpBisector F G⟩⟩, reflection_perpBisector_left F G⟩

/-- `geo.table.folds.proof`: first (b), then (a) as in the proof; the last clause says that folding along `ℓ_G`
puts `F₁` on `G`. -/
theorem folds {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    let c := √(a ^ 2 - b ^ 2)
    let F₁ : Plane := !₂[c, 0]
    let F₂ : Plane := !₂[-c, 0]
    (∀ G ∈ sphere F₂ (2 * a),
      (∃! P, P ∈ perpBisector F₁ G ∧ P ∈ segment ℝ F₂ G) ∧
      ∀ P, P ∈ perpBisector F₁ G → P ∈ segment ℝ F₂ G →
        P ∈ ellipse a b ∧ perpBisector F₁ G = tangent a b P) ∧
    (∀ P ∈ ellipse a b, ∃! G, G ∈ sphere F₂ (2 * a) ∧ tangent a b P = perpBisector F₁ G) ∧
    ∀ G, ∃ _ : Nonempty (perpBisector F₁ G), reflection (perpBisector F₁ G) F₁ = G := by
  intro c F₁ F₂
  have ha : 0 < a := hb.trans hab
  have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  have hca : c < a := by nlinarith [mul_pos hb hb]
  have hF : dist F₂ F₁ = 2 * c := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), Arche.Lessons.Conics.Focal.dist_sq]
    simp [F₂]; ring
  -- Step 1.
  have one : ∀ P ∈ ellipse a b, ∃ _ : Nonempty (tangent a b P),
      dist F₂ (reflection (tangent a b P) F₁) = 2 * a ∧
      P ∈ segment ℝ F₂ (reflection (tangent a b P) F₁) ∧
      tangent a b P = perpBisector F₁ (reflection (tangent a b P) F₁) := by
    intro P hP
    obtain ⟨-, inst, seg, len, -⟩ := reflection_ellipse hb hab.le hP
    refine ⟨inst, len, seg, line_eq _ (tangent_finrank ha hb hP) _ fun e => ?_⟩
    have len' : dist F₂ (reflection (tangent a b P) F₁) = 2 * a := len
    rw [e, hF] at len'
    linarith
  refine ⟨fun G hG => ?_, fun P hP => ?_, fun G => mirror F₁ G⟩
  · -- Step 2.
    have hG' : dist F₂ G = 2 * a := by rw [dist_comm]; exact hG
    have F2G : F₂ ≠ G := by
      intro e; rw [e, dist_self] at hG'; linarith
    have F1G : F₁ ≠ G := by
      intro e; rw [← e, hF] at hG'; linarith
    -- `F₂` and `G` are on different sides of the line.
    let φ (X : Plane) : ℝ := dist X G ^ 2 - dist X F₁ ^ 2
    have φ0 (X : Plane) : X ∈ perpBisector F₁ G ↔ φ X = 0 := by
      rw [mem_perpBisector_iff_dist_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg, sub_eq_zero, eq_comm]
    have φline (t : ℝ) : φ (AffineMap.lineMap F₂ G t) = (1 - t) * φ F₂ + t * φ G := by
      simp only [φ, EuclideanSpace.dist_eq]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, AffineMap.lineMap_apply, vsub_eq_sub,
        vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have φ2 : 0 < φ F₂ := by simp only [φ]; rw [hG', hF]; nlinarith
    have φG : φ G < 0 := by
      simp only [φ]; rw [dist_self]
      have := dist_pos.2 F1G.symm
      nlinarith
    have uniq (t : ℝ) : AffineMap.lineMap F₂ G t ∈ perpBisector F₁ G ↔ t = φ F₂ / (φ F₂ - φ G) := by
      rw [φ0, φline, eq_div_iff (by linarith)]
      constructor <;> intro h <;> linarith
    set t₀ := φ F₂ / (φ F₂ - φ G) with ht
    have t0 : 0 < t₀ := div_pos φ2 (by linarith)
    have t1 : t₀ < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
    refine ⟨⟨AffineMap.lineMap F₂ G t₀, ⟨(uniq t₀).2 rfl, ?_⟩, ?_⟩, ?_⟩
    · rw [segment_eq_image_lineMap]; exact ⟨t₀, ⟨t0.le, t1.le⟩, rfl⟩
    · rintro Y ⟨hY, hYs⟩
      rw [segment_eq_image_lineMap] at hYs
      obtain ⟨t, -, rfl⟩ := hYs
      simp only [(uniq t).1 hY]
    intro P hP hPs
    have hPS : P ∈ ellipse a b := by
      apply Arche.Lessons.Conics.Focal.step_two hb hab.le hc2
      have e1 : dist P F₁ = dist P G := mem_perpBisector_iff_dist_eq.1 hP
      change dist P F₁ + dist P F₂ = 2 * a
      rw [e1, add_comm, dist_comm P F₂, dist_add_dist_of_mem_segment hPs, hG']
    refine ⟨hPS, ?_⟩
    obtain ⟨inst, len, seg, line⟩ := one P hPS
    set F' := reflection (tangent a b P) F₁
    -- `F'` and `G` are on the same ray from `F₂`, at the same distance.
    have PF2 : P ≠ F₂ := by
      intro e
      rw [e] at hP
      have := (φ0 _).1 hP
      linarith
    have ray : SameRay ℝ (F' - F₂) (G - F₂) := by
      have r1 := (mem_segment_iff_sameRay.1 seg)
      have r2 := (mem_segment_iff_sameRay.1 hPs)
      have n0 : P - F₂ ≠ 0 := sub_ne_zero.2 PF2
      have s1 : SameRay ℝ (F' - F₂) (P - F₂) := by
        have : F' - F₂ = (P - F₂) + (F' - P) := by abel
        rw [this]; exact (SameRay.refl _).add_left r1.symm
      have s2 : SameRay ℝ (P - F₂) (G - F₂) := by
        have : G - F₂ = (P - F₂) + (G - P) := by abel
        rw [this]; exact (SameRay.refl _).add_right r2
      exact s1.trans s2 fun h => (n0 h).elim
    have eq : F' = G := by
      have : F' - F₂ = G - F₂ := (sameRay_iff_of_norm_eq (by
        rw [← dist_eq_norm, ← dist_eq_norm, dist_comm F', dist_comm G, len, hG'])).1 ray
      exact sub_left_injective this
    rw [line, eq]
  · obtain ⟨inst, len, -, line⟩ := one P hP
    refine ⟨_, ⟨by rw [mem_sphere, dist_comm]; exact len, line⟩, ?_⟩
    rintro G ⟨-, hG⟩
    obtain ⟨_, h1⟩ := mirror F₁ G
    obtain ⟨_, h2⟩ := mirror F₁ (reflection (tangent a b P) F₁)
    rw [← h1, ← h2]
    have : perpBisector F₁ G = perpBisector F₁ (reflection (tangent a b P) F₁) := by rw [← hG, ← line]
    simp only [this]

end Arche.Lessons.Next.N10Table.Folds
