import Arche.Lessons.CertFour.LinEuclidean.FollowBasis

namespace Arche.Lessons.CertFour.LinEuclidean.Polarisation
open Shared RightAngle ThreePoints FollowBasis Matrix

/-- Lengths and distances determine dot products, so an isometry fixing `0` keeps dot products. -/
lemma inner_image {s : Plane → Plane} (hs : s ∈ O2) (x y : Plane) :
    inner ℝ (s x) (s y) = inner ℝ x y := by
  have pol (x y : Plane) : inner ℝ x y = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 := by
    rw [expand x y]; ring
  rw [pol, pol, norm_image hs, norm_image hs, hs.1 x y]

/-- A vector is `(w · u₁) u₁ + (w · u₂) u₂` for perpendicular unit vectors `u₁`, `u₂`. -/
lemma expansion {u v : Plane} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) (w : Plane) : w = inner ℝ w u • u + inner ℝ w v • v := by
  have nu : ‖u‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hu
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hu
  have nv : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hv
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hv
  -- `u`, `v` is a basis: two independent vectors in a space of dimension two
  have ind : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    constructor
    · have := congrArg (fun z => inner ℝ z u) h
      simpa [inner_add_left, inner_smul_left, nu, real_inner_comm, huv] using this
    · have := congrArg (fun z => inner ℝ z v) h
      simpa [inner_add_left, inner_smul_left, nv, huv] using this
  have sp : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    ind.span_eq_top_of_card_eq_finrank (by simp)
  have hw : w ∈ Submodule.span ℝ {u, v} := by
    have : w ∈ Submodule.span ℝ (Set.range ![u, v]) := by rw [sp]; trivial
    simpa [Matrix.range_cons, Matrix.range_empty, Set.pair_comm] using this
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hw
  have huv' : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
  simp [inner_add_left, inner_smul_left, nu, nv, huv, huv']

/-- The image of `x` has the coordinates of `x` with respect to the images of `e₁`, `e₂`. -/
lemma coordinates {s : Plane → Plane} (hs : s ∈ O2) (x : Plane) :
    s x = x 0 • s e₁ + x 1 • s e₂ := by
  have h1 : inner ℝ (s e₁) (s e₁) = 1 := by
    rw [inner_image hs, real_inner_self_eq_norm_sq, norm_e₁, one_pow]
  have h2 : inner ℝ (s e₂) (s e₂) = 1 := by
    rw [inner_image hs, real_inner_self_eq_norm_sq, norm_e₂, one_pow]
  have h3 : inner ℝ (s e₁) (s e₂) = 0 := by rw [inner_image hs, inner_e]
  have x1 : inner ℝ x e₁ = x 0 := by rw [inner_coord]; simp [e₁]
  have x2 : inner ℝ x e₂ = x 1 := by rw [inner_coord]; simp [e₂]
  have := expansion h1 h2 h3 (s x)
  rwa [inner_image hs, inner_image hs, x1, x2] at this

/-- grp.linear.o2-rotations-and-reflections.proof-inner-products-are-preserved -/
theorem polarisation (s : Plane → Plane) (hs : ∀ x y, dist (s x) (s y) = dist x y) (h0 : s 0 = 0) :
    IsLinearMap ℝ s ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, s = act A ∧
      ‖column A 0‖ = 1 ∧ ‖column A 1‖ = 1 ∧ inner ℝ (column A 0) (column A 1) = 0) ∧
    ((∃ θ, s = act (Rot θ)) ∨ ∃ φ, s = act (Ref φ)) := by
  have hO : s ∈ O2 := ⟨hs, h0⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := .of fun i j => if j = 0 then s e₁ i else s e₂ i
  have c0 : column A 0 = s e₁ := by ext i; simp [column, A]
  have c1 : column A 1 = s e₂ := by ext i; simp [column, A]
  have e : s = act A := by
    funext x
    rw [coordinates hO x]
    apply plane_ext
    · rw [act_zero_coord]; simp [A, mul_comm]
    · rw [act_one_coord]; simp [A, mul_comm]
  have ortho : OrthoCols A := by
    rw [OrthoCols, c0, c1, norm_image hO, norm_image hO, inner_image hO]
    exact ⟨norm_e₁, norm_e₂, inner_e⟩
  refine ⟨e ▸ act_linear A, ⟨A, e, ortho⟩, ?_⟩
  obtain ⟨θ, h | h⟩ := pair_cases ortho
  · exact .inl ⟨θ, by rw [e, h]⟩
  · exact .inr ⟨θ / 2, by rw [e, h]⟩

end Arche.Lessons.CertFour.LinEuclidean.Polarisation
