import Arche.Lessons.Polytopes.DehnInvariant

/-! The angle at an edge is the angle between the two faces that meet there. -/

open Set Module Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.Polytopes.DehnEdge
open Shared TwoDescriptions Walls Faces Sections DehnSommerville Shared2 DehnAngle DehnLocal
  DehnInvariant

variable {P : Set Space}

/-- If the directions allowed at `x` are those between two half planes, then the angle at `x` is the
angle between the half planes. -/
lemma angle_wedge {ι : Type} [Finite ι] {a : ι → Space →ₗ[ℝ] ℝ} {b : ι → ℝ} {x : Space}
    (hx : x ∈ poly a b) (A B : Space →ₗ[ℝ] ℝ) {e p q : Space}
    (eq : cone a (tight a b x) = {v | 0 ≤ A v ∧ 0 ≤ B v}) (he : e ≠ 0) (pe : ⟪p, e⟫ = 0)
    (qe : ⟪q, e⟫ = 0) (Ae : A e = 0) (Be : B e = 0) (Ap : A p = 1) (Bp : B p = 0) (Aq : A q = 0)
    (Bq : B q = 1) : angle (poly a b) x = InnerProductGeometry.angle p q := by
  rw [angle_eq (local_angle hx), eq, wedge A B he pe qe Ae Be Ap Bp Aq Bq]
  have := pi_pos
  field_simp

/-- Let `F` and `G` be the two faces of dimension `2` at the edge `e`, and let `x` be an inner point
of `e`. If `x + p` is in `F` and `x + q` in `G`, and `p` and `q` are orthogonal to `e` and not `0`,
then the angle at `e` is the angle between `p` and `q`. -/
theorem edge_angle (h : IsPolytope P) {e F G : Set Space} (he : IsFace P e) (one : dim e = 1)
    (hF : IsFace P F) (dF : dim F = 2) (eF : e ⊆ F) (hG : IsFace P G) (dG : dim G = 2) (eG : e ⊆ G)
    (ne : F ≠ G) {x p q : Space} (hx : x ∈ innerPart P e) (pF : x + p ∈ F) (qG : x + q ∈ G)
    (p0 : p ≠ 0) (q0 : q ≠ 0) (pe : ∀ d ∈ vectorSpan ℝ e, ⟪p, d⟫ = 0)
    (qe : ∀ d ∈ vectorSpan ℝ e, ⟪q, d⟫ = 0) :
    edgeAngle P e = InnerProductGeometry.angle p q := by
  rw [edgeAngle_eq h he hx]
  -- a vector of one face that is orthogonal to `e` does not lie in the other face
  have apart {F G : Set Space} (hF : IsFace P F) (dF : dim F = 2) (eF : e ⊆ F) (hG : IsFace P G)
      (dG : dim G = 2) (eG : e ⊆ G) (ne : F ≠ G) {p : Space} (pF : x + p ∈ F) (p0 : p ≠ 0)
      (pe : ∀ d ∈ vectorSpan ℝ e, ⟪p, d⟫ = 0) : x + p ∉ G := by
    intro pG
    obtain ⟨m, a, b, eq⟩ := walls h
    have hI := (faces h a b eq).1.2.2.1 F G hF hG ⟨x + p, pF, pG⟩
    have lt : vectorSpan ℝ e < vectorSpan ℝ (F ∩ G) := by
      refine lt_of_le_of_ne (vectorSpan_mono ℝ (subset_inter eF eG)) fun k => p0 ?_
      have : p ∈ vectorSpan ℝ e := by
        have := vsub_mem_vectorSpan ℝ (show x + p ∈ F ∩ G from ⟨pF, pG⟩)
          (show x ∈ F ∩ G from ⟨eF hx.1, eG hx.1⟩)
        rwa [vsub_eq_sub, add_sub_cancel_left, ← k] at this
      exact inner_self_eq_zero.mp (pe p this)
    have two : 1 < dim (F ∩ G) := by
      rw [← one]
      exact Submodule.finrank_lt_finrank_of_lt lt
    have h1 := dim_mono (inter_subset_left : F ∩ G ⊆ F)
    have h2 := eq_of_dim h hI hF inter_subset_left (by omega)
    have h3 := eq_of_dim h hI hG inter_subset_right (by omega)
    exact ne (h2.symm.trans h3)
  have pG := apart hF dF eF hG dG eG ne pF p0 pe
  have qF := apart hG dG eG hF dF eF ne.symm qG q0 qe
  obtain ⟨m, a, b, rfl⟩ := walls h
  have xP := he.subset hx.1
  have dir : vectorSpan ℝ e = dirs a (tight a b x) := by
    rw [(mem_innerPart_iff he xP).mp hx, span_wall xP]
  have allowed {F : Set Space} (hF : IsFace (poly a b) F) {p : Space} (pF : x + p ∈ F) :
      p ∈ cone a (tight a b x) := fun i hi => by
    have := hF.subset pF i
    rw [map_add, show a i x = b i from hi] at this
    linarith
  -- the wall of a face as a linear function
  have wall {F : Set Space} (hF : IsFace (poly a b) F) (eF : e ⊆ F) : ∃ c : Space →ₗ[ℝ] ℝ,
      (∀ v ∈ cone a (tight a b x), c v ≤ 0) ∧ (∀ v, x + v ∈ F → c v = 0) ∧
      ∀ v, x + v ∈ poly a b → x + v ∉ F → c v < 0 := by
    obtain ⟨-, c, eq⟩ := hF
    have xF := eF hx.1
    rw [eq] at xF
    refine ⟨c, fun v hv => ?_, fun v hv => ?_, fun v hv n => ?_⟩
    · obtain ⟨ε, pos, st⟩ := step xP hv
      have := xF.2 _ (st ε pos.le le_rfl)
      rw [map_add, map_smul, smul_eq_mul] at this
      exact nonpos_of_mul_nonpos_right (by linarith) pos
    · rw [eq] at hv
      have h1 := hv.2 x xP
      have h2 := xF.2 _ hv.1
      rw [map_add] at h1 h2
      linarith
    · have h2 := xF.2 _ hv
      rw [map_add] at h2
      refine lt_of_le_of_ne (by linarith) fun z => n ?_
      rw [eq]
      refine ⟨hv, fun y hy => ?_⟩
      rw [map_add, z, add_zero]
      exact xF.2 y hy
  obtain ⟨c, c1, c2, c3⟩ := wall hF eF
  obtain ⟨c', c1', c2', c3'⟩ := wall hG eG
  have cp := c3' p (hF.subset pF) pG
  have cq := c3 q (hG.subset qG) qF
  let A := (c' p)⁻¹ • c'
  let B := (c q)⁻¹ • c
  have Ap : A p = 1 := inv_mul_cancel₀ cp.ne
  have Bq : B q = 1 := inv_mul_cancel₀ cq.ne
  have Aq : A q = 0 := by simp [A, c2' q qG]
  have Bp : B p = 0 := by simp [B, c2 p pF]
  -- the direction of the edge
  obtain ⟨d, hd, d0⟩ : ∃ d ∈ vectorSpan ℝ e, d ≠ 0 := by
    refine (Submodule.ne_bot_iff _).mp fun k => ?_
    rw [dim, k, finrank_bot] at one
    exact zero_ne_one one
  have flat {F : Set Space} (eF : e ⊆ F) (c : Space →ₗ[ℝ] ℝ) (c2 : ∀ v, x + v ∈ F → c v = 0) :
      c d = 0 := by
    have : vectorSpan ℝ e ≤ LinearMap.ker c := by
      rw [vectorSpan, Submodule.span_le]
      rintro _ ⟨y, hy, z, hz, rfl⟩
      have h1 := c2 (y - x) (by rw [add_sub_cancel]; exact eF hy)
      have h2 := c2 (z - x) (by rw [add_sub_cancel]; exact eF hz)
      rw [map_sub] at h1 h2
      change c (y - z) = 0
      rw [map_sub]
      linarith
    exact this hd
  have Ad : A d = 0 := by simp [A, flat eG c' c2']
  have Bd : B d = 0 := by simp [B, flat eF c c2]
  refine angle_wedge xP A B ?_ d0 (pe d hd) (qe d hd) Ad Bd Ap Bp Aq Bq
  ext v
  constructor
  · intro hv
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr cp.le) (c1' v hv),
      mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr cq.le) (c1 v hv)⟩
  · rintro ⟨hA, hB⟩ i hi
    -- `v` is a combination of `p`, `q` and `d`
    have li : LinearIndependent ℝ ![p, q, d] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hg
      have g0 : g 0 = 0 := by simpa [Ap, Aq, Ad] using congrArg A hg
      have g1 : g 1 = 0 := by simpa [Bp, Bq, Bd] using congrArg B hg
      have g2 : g 2 = 0 := by simpa [g0, g1, d0] using hg
      intro i
      fin_cases i <;> assumption
    have top := li.span_eq_top_of_card_eq_finrank (by simp)
    have hv : v ∈ Submodule.span ℝ (range ![p, q, d]) := top ▸ Submodule.mem_top
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hg
    have g0 : A v = g 0 := by simp [← hg, Ap, Aq, Ad]
    have g1 : B v = g 1 := by simp [← hg, Bp, Bq, Bd]
    rw [g0] at hA
    rw [g1] at hB
    have dd : a i d = 0 := (dir ▸ hd : d ∈ dirs a (tight a b x)) i hi
    rw [← hg, map_add, map_add, map_smul, map_smul, map_smul, dd, smul_zero, add_zero]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hA (allowed hF pF i hi))
      (mul_nonpos_of_nonneg_of_nonpos hB (allowed hG qG i hi))

/-- The middle of an edge is an inner point. -/
lemma midpoint_inner (h : IsPolytope P) {v w : Space} (he : IsFace P (segment ℝ v w)) :
    midpoint ℝ v w ∈ innerPart P (segment ℝ v w) := by
  refine ⟨midpoint_mem_segment v w, fun G hG sub m => Subset.antisymm sub ?_⟩
  have pG := face_polytope h hG
  have cv : Convex ℝ G := by
    obtain ⟨S, -, e⟩ := pG
    rw [e]
    exact convex_convexHull ℝ S
  have hv := he.subset (left_mem_segment ℝ v w)
  have hw := he.subset (right_mem_segment ℝ v w)
  obtain ⟨-, c, eq⟩ := hG
  rw [eq] at m
  have h1 := m.2 v hv
  have h2 := m.2 w hw
  have mid : c (midpoint ℝ v w) = (c v + c w) / 2 := by
    rw [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul, invOf_eq_inv]
    ring
  rw [mid] at h1 h2
  have top (z) (hz : z ∈ P) (e : c z = (c v + c w) / 2) : z ∈ G := by
    rw [eq]
    exact ⟨hz, fun y hy => (m.2 y hy).trans (by rw [mid, e])⟩
  exact cv.segment_subset (top v hv (by linarith)) (top w hw (by linarith))

end Arche.Lessons.Polytopes.DehnEdge
