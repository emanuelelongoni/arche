import Mathlib
import Arche.Drills.Claims.WhatTensorsMeasure

namespace Arche.Lessons.Astra.ClaimsDevLinTensorsRingsCubeAndTetrahedron1.Prism

open Arche.Drills.Claims.WhatTensorsMeasure EuclideanGeometry Finset
open scoped RealInnerProductSpace TensorProduct NNReal

noncomputable section

/-- The diagonal lies in the corner cones of its two endpoints in any
ordered quadruple of vertices. -/
structure Polygon (n : ℕ) (p : ℕ → Space) : Prop where
  distinct : ∀ i j, i < j → j < n → p i ≠ p j
  cones : ∀ i j k l, i < j → j < k → k < l → l < n →
    p k - p i ∈ Submodule.span ℝ≥0 {p j - p i, p l - p i} ∧
    p i - p k ∈ Submodule.span ℝ≥0 {p j - p k, p l - p k}

/-- A term at each corner, given its predecessor, the corner and its successor. -/
def around {G : Type} [AddCommMonoid G] (n : ℕ) (p : ℕ → Space)
    (f : Space → Space → Space → G) : G :=
  f (p (n-1)) (p 0) (p 1) +
    (∑ j ∈ range (n-2), f (p j) (p (j+1)) (p (j+2))) +
    f (p (n-2)) (p (n-1)) (p 0)

lemma split_corner {a b c d : Space} (ne : c ≠ b)
    (h : c - b ∈ Submodule.span ℝ≥0 {a - b, d - b}) :
    angle a b d = angle a b c + angle c b d :=
  InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span
    (sub_ne_zero.mpr ne) h

theorem sum_angles {n : ℕ} {p : ℕ → Space} (hn : 3 ≤ n) (hp : Polygon n p) :
    around n p angle = ((n:ℝ)-2) * Real.pi := by
  induction n, hn using Nat.le_induction with
  | base =>
    have tri := angle_add_angle_add_angle_eq_pi (p 1) (hp.distinct 0 2 (by decide) (by decide))
    norm_num [around, range_one]
    linarith
  | succ n hn ih =>
    have smaller : Polygon n p :=
      ⟨fun i j h k => hp.distinct i j h (by omega),
       fun i j k l a b c d => hp.cones i j k l a b c (by omega)⟩
    have prev := ih smaller
    have diag := hp.cones 0 1 (n-1) n (by omega) (by omega) (by omega) (by omega)
    have diag' := hp.cones 0 (n-2) (n-1) n (by omega) (by omega) (by omega) (by omega)
    have ne := hp.distinct 0 (n-1) (by omega) (by omega)
    have one := split_corner ne.symm diag.1
    rw [angle_comm (p 1) (p 0) (p n), angle_comm (p 1) (p 0) (p (n-1))] at one
    have two := split_corner ne diag'.2
    have tri := angle_add_angle_add_angle_eq_pi (p n) ne.symm
    rw [angle_comm (p n) (p 0) (p (n-1))] at tri
    unfold around at prev ⊢
    rw [show n+1-2 = n-2+1 by omega, sum_range_succ, show n-2+1 = n-1 by omega,
      show n-2+2 = n by omega, show n+1-1 = n by omega]
    push_cast
    linarith

open Arche.Drills.Claims.WhatTensorsMeasure
open scoped RealInnerProductSpace

private lemma across_normal {p a b : Space} (hb : ⟪a,b⟫ = 0) :
    across p (p+a) (p+b) = ⟪a,a⟫ • b := by
  simp only [across, add_sub_cancel_left, show ⟪b,a⟫ = 0 by rw [real_inner_comm,hb], zero_smul, sub_zero]

theorem section_angle {p a b c : Space} (ha : a ≠ 0) (hb : ⟪a,b⟫ = 0) (hc : ⟪a,c⟫ = 0) :
    dihedral p (p+a) (p+b) (p+c) = InnerProductGeometry.angle b c := by
  have pos : 0 < ⟪a,a⟫ := real_inner_self_pos.mpr ha
  rw [dihedral, across_normal hb, across_normal hc,
    InnerProductGeometry.angle_smul_left_of_pos _ _ pos,
    InnerProductGeometry.angle_smul_right_of_pos _ _ pos]

theorem base_angle {p a b c : Space} (ha : a ≠ 0) (hb : ⟪a,b⟫ = 0) (hc : ⟪b,c⟫ = 0) :
    dihedral p (p+a) (p+b) (p+c) = Real.pi/2 := by
  have pos : 0 < ⟪a,a⟫ := real_inner_self_pos.mpr ha
  rw [dihedral, across_normal hb, InnerProductGeometry.angle_smul_left_of_pos _ _ pos]
  simp only [InnerProductGeometry.angle, across, add_sub_cancel_left, inner_sub_right,
    real_inner_smul_right, hc, show ⟪b,a⟫ = 0 by rw [real_inner_comm,hb], mul_zero, sub_zero, zero_div,
    Real.arccos_zero]


/-- At b count the vertical edge and the two copies of the outgoing side bc. -/
def contribution (v a b c : Space) : ℝ ⊗[ℤ] Angles :=
  edge (dist b (b+v)) (dihedral b (b+v) a c) +
  edge (dist b c) (dihedral b c (b+v) a) +
  edge (dist (b+v) (c+v)) (dihedral (b+v) (c+v) b (a+v))

lemma corner {v a b c : Space} (hv : v ≠ 0) (hne : b ≠ c)
    (h₁ : ⟪v,a-b⟫ = 0) (h₂ : ⟪v,c-b⟫ = 0) :
    dihedral b (b+v) a c = angle a b c ∧
    dihedral b c (b+v) a = Real.pi/2 ∧
    dihedral (b+v) (c+v) b (a+v) = Real.pi/2 ∧
    dist (b+v) (c+v) = dist b c ∧ dist b (b+v) = ‖v‖ ∧
    contribution v a b c = edge ‖v‖ (angle a b c) := by
  have up : dihedral b (b+v) a c = angle a b c := by
    have h := section_angle (p := b) hv h₁ h₂
    rw [add_sub_cancel, add_sub_cancel] at h
    exact h
  have h₂' : ⟪c-b,v⟫ = 0 := by rw [real_inner_comm,h₂]
  have ne := sub_ne_zero.mpr hne.symm
  have low := base_angle (p := b) ne h₂' h₁
  rw [add_sub_cancel, add_sub_cancel] at low
  have top := base_angle (p := b+v) (b := -v) (c := a-b) ne
    (by rw [inner_neg_right,h₂',neg_zero]) (by rw [inner_neg_left,h₁,neg_zero])
  rw [show b+v+(c-b) = c+v by abel, add_neg_cancel_right,
    show b+v+(a-b) = a+v by abel] at top
  have d : dist b (b+v) = ‖v‖ := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  refine ⟨up,low,top,dist_add_right _ _ _,d,?_⟩
  have zero : edge (dist b c) (Real.pi/2) = 0 := by
    rw [show Real.pi/2 = ((1/2:ℚ):ℝ)*Real.pi by push_cast; ring, edge_rational]
  rw [contribution, up, low, top, dist_add_right, d, zero, add_zero, add_zero]

/-- A right prism has vertices p i and p i + v, where v is nonzero and
normal to the plane of the base. Each cyclic triple gives three edges. -/
theorem certificate {n : ℕ} {p : ℕ → Space} (hn : 3 ≤ n) (hp : Polygon n p)
    (v : Space) (hv : v ≠ 0) (normal : ∀ i j, i < n → j < n → ⟪v,p i-p j⟫ = 0) :
    around n p angle = ((n:ℝ)-2) * Real.pi ∧
    around n p (fun a b c => dihedral b (b+v) a c) = ((n:ℝ)-2) * Real.pi ∧
    around n p (contribution v) = 0 := by
  have compare {G : Type} [AddCommMonoid G] (f g : Space → Space → Space → G)
      (eq : ∀ a b c, b ≠ c → ⟪v,a-b⟫ = 0 → ⟪v,c-b⟫ = 0 → f a b c = g a b c) :
      around n p f = around n p g := by
    have first := eq (p (n-1)) (p 0) (p 1) (hp.distinct _ _ (by omega) (by omega))
      (normal _ _ (by omega) (by omega)) (normal _ _ (by omega) (by omega))
    have last := eq (p (n-2)) (p (n-1)) (p 0) (hp.distinct _ _ (by omega) (by omega)).symm
      (normal _ _ (by omega) (by omega)) (normal _ _ (by omega) (by omega))
    unfold around
    rw [first,last]
    congr 2
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    exact eq _ _ _ (hp.distinct _ _ (by omega) (by omega))
      (normal _ _ (by omega) (by omega)) (normal _ _ (by omega) (by omega))
  have sum := sum_angles hn hp
  refine ⟨sum, ?_, ?_⟩
  · rw [← sum]
    exact compare _ _ (fun _ _ _ h x y => (corner hv h x y).1)
  · have eq := compare (contribution v) (fun a b c => edge ‖v‖ (angle a b c))
      (fun _ _ _ h x y => (corner hv h x y).2.2.2.2.2)
    rw [eq, around, edge_sum, ← edge_add, ← edge_add]
    unfold around at sum
    rw [sum, show ((n:ℝ)-2) = ((n-2:ℚ):ℝ) by push_cast; rfl, edge_rational]

-- The three-corner indexing counts exactly three upright and six base edges.
example (p : ℕ → Space) (v : Space) :
    around 3 p (contribution v) =
      contribution v (p 2) (p 0) (p 1) +
      contribution v (p 0) (p 1) (p 2) +
      contribution v (p 1) (p 2) (p 0) := by
  norm_num [around, range_one]

end

end Arche.Lessons.Astra.ClaimsDevLinTensorsRingsCubeAndTetrahedron1.Prism
