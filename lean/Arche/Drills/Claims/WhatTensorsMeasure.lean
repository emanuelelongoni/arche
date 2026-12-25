import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.Niven
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/tensors.yaml` assert or presuppose. -/

namespace Arche.Drills.Claims.WhatTensorsMeasure

open scoped TensorProduct RealInnerProductSpace

/-! ### Which solids can be cut into a cube? -/

section Cut

/-- The group of angles: real numbers, where a multiple of `π` by a whole number counts as `0`. -/
abbrev Angles : Type := ℝ ⧸ AddSubgroup.zmultiples Real.pi

/-- What one edge gives: its length `l` and its angle `θ` as the tensor `l ⊗ θ` over the whole numbers. -/
noncomputable def edge (l θ : ℝ) : ℝ ⊗[ℤ] Angles := l ⊗ₜ[ℤ] (θ : Angles)

theorem edge_add (l θ θ' : ℝ) : edge l (θ + θ') = edge l θ + edge l θ' := by
  simp [edge, TensorProduct.tmul_add]

theorem edge_sum {ι : Type*} (s : Finset ι) (l : ℝ) (θ : ι → ℝ) :
    ∑ i ∈ s, edge l (θ i) = edge l (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [edge]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, edge_add]

theorem nsmul_edge (n : ℕ) (l θ : ℝ) : n • edge l θ = edge l (n * θ) := by
  rw [edge, edge, ← TensorProduct.tmul_smul, ← nsmul_eq_mul]
  rfl

/-- An edge whose angle is a rational multiple of `π` gives `0`, whatever its length is. -/
theorem edge_rational (l : ℝ) (r : ℚ) : edge l (r * Real.pi) = 0 := by
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have h1 : edge l (r * Real.pi) = r.den • ((l / r.den) ⊗ₜ[ℤ] ((r * Real.pi : ℝ) : Angles)) := by
    rw [TensorProduct.smul_tmul', nsmul_eq_mul, mul_div_cancel₀ _ hd]
    rfl
  have h2 : r.den • ((l / r.den) ⊗ₜ[ℤ] ((r * Real.pi : ℝ) : Angles)) =
      edge (l / r.den) (r.den * (r * Real.pi)) := nsmul_edge _ _ _
  have h3 : ((r.den * (r * Real.pi) : ℝ) : Angles) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨r.num, ?_⟩
    have : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    rw [zsmul_eq_mul, ← this]
    ring
  rw [h1, h2, edge, h3, TensorProduct.tmul_zero]

/-- An edge whose length is not `0` and whose angle is not a rational multiple of `π` gives a tensor of which no
multiple `n • (l ⊗ θ)` with `n ≠ 0` is `0`. -/
theorem edge_irrational {l θ : ℝ} (hl : l ≠ 0) (h : ¬ ∃ r : ℚ, θ = r * Real.pi) {n : ℤ} (hn : n ≠ 0) :
    n • edge l θ ≠ 0 := by
  have li : LinearIndependent ℚ ![Real.pi, θ] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    rw [Rat.smul_def, Rat.smul_def] at e
    have ht : t = 0 := by
      by_contra n
      have n' : (t : ℝ) ≠ 0 := by exact_mod_cast n
      refine h ⟨-s / t, ?_⟩
      push_cast
      field_simp
      linarith
    refine ⟨?_, ht⟩
    rw [ht, Rat.cast_zero, zero_mul, add_zero] at e
    exact_mod_cast (mul_eq_zero.mp e).resolve_right Real.pi_ne_zero
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span li).constr ℚ ![(0 : ℚ), 1])
  have val (i : Fin 2) : g (![Real.pi, θ] i) = ![(0 : ℚ), 1] i := by
    have := LinearMap.congr_fun hg (Module.Basis.span li i)
    rwa [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
      Module.Basis.span_apply] at this
  have g0 : g Real.pi = 0 := val 0
  have g1 : g θ = 1 := val 1
  let q : Angles →+ ℝ := QuotientAddGroup.lift _
    (((algebraMap ℚ ℝ).toAddMonoidHom).comp g.toAddMonoidHom) (by
      rw [AddSubgroup.zmultiples_le]
      simp [g0])
  let F : ℝ ⊗[ℤ] Angles →ₗ[ℤ] ℝ :=
    TensorProduct.lift ((LinearMap.mul ℤ ℝ).compl₂ q.toIntLinearMap)
  have hF : F (edge l θ) = l := by
    have : q (θ : Angles) = 1 := by
      change ((g θ : ℚ) : ℝ) = 1
      rw [g1]; norm_num
    change l * q (θ : Angles) = l
    rw [this, mul_one]
  intro e
  have := congrArg F e
  rw [map_zsmul, hF, map_zero, zsmul_eq_mul] at this
  rcases mul_eq_zero.1 this with h | h
  · exact hn (by exact_mod_cast h)
  · exact hl h

/-- Assignment `cut-and-put-together`, part 1. A box with the sides `a, b, c` has four edges of each length, all with
right angles. The sum is `0`. -/
theorem box (a b c : ℝ) :
    4 • edge a (Real.pi / 2) + 4 • edge b (Real.pi / 2) + 4 • edge c (Real.pi / 2) = 0 := by
  have h (l : ℝ) : edge l (Real.pi / 2) = 0 := by
    rw [show Real.pi / 2 = ((1 / 2 : ℚ) : ℝ) * Real.pi by push_cast; ring]; exact edge_rational _ _
  simp [h]

/-- Assignment `cut-and-put-together`, part 1. An upright prism of height `h` on a polygon with `m ≥ 3` corners, with
the sides `a i` and the angles `θ i`, whose sum is `(m - 2)π`: each corner gives an edge `h` with the angle `θ i`,
and each side gives two edges with right angles. The sum is `0`. -/
theorem prism {m : ℕ} (h : ℝ) (a θ : Fin m → ℝ) (hθ : ∑ i, θ i = ((m : ℝ) - 2) * Real.pi) :
    ∑ i, edge h (θ i) + ∑ i, 2 • edge (a i) (Real.pi / 2) = 0 := by
  have h1 (l : ℝ) : edge l (Real.pi / 2) = 0 := by
    rw [show Real.pi / 2 = ((1 / 2 : ℚ) : ℝ) * Real.pi by push_cast; ring]; exact edge_rational _ _
  rw [edge_sum, hθ, show ((m : ℝ) - 2) = ((m - 2 : ℚ) : ℝ) by push_cast; ring, edge_rational]
  simp [h1]

/-- Assignment `cut-and-put-together`, part 5. For a polygon with `m ≥ 3` corners the sum of `1 ⊗ θ` over all corners
is always `0`, since the angles have the sum `(m - 2)π`. -/
theorem polygon {m : ℕ} (θ : Fin m → ℝ) (hθ : ∑ i, θ i = ((m : ℝ) - 2) * Real.pi) :
    ∑ i, edge 1 (θ i) = 0 := by
  simpa [edge] using prism 1 0 θ hθ

/-- The points of space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The part of `r - p` perpendicular to the edge from `p` to `q`, multiplied by the square of the length of the
edge (so that no division is needed). -/
noncomputable def across (p q r : Space) : Space :=
  ⟪q - p, q - p⟫ • (r - p) - ⟪r - p, q - p⟫ • (q - p)

/-- The angle at the edge from `p` to `q` between the half plane through `r` and the half plane through `s`. -/
noncomputable def dihedral (p q r s : Space) : ℝ := InnerProductGeometry.angle (across p q r) (across p q s)

theorem dihedral_eq {p q r s : Space} {c a b m : ℝ} (hc : ⟪across p q r, across p q s⟫ = c)
    (ha : ⟪across p q r, across p q r⟫ = a) (hb : ⟪across p q s, across p q s⟫ = b) (hm : 0 ≤ m)
    (h : m ^ 2 = a * b) : dihedral p q r s = Real.arccos (c / m) := by
  rw [dihedral, InnerProductGeometry.angle, hc]
  congr 2
  rw [real_inner_self_eq_norm_sq] at ha hb
  rw [← abs_of_nonneg (mul_nonneg (norm_nonneg (across p q r)) (norm_nonneg (across p q s))), ← abs_of_nonneg hm]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by rw [mul_pow, ha, hb, h])

theorem inner_three (x y : Space) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- The sum of `length ⊗ angle` over the six edges of the tetrahedron with the corners `a, b, c, d`. -/
noncomputable def D (a b c d : Space) : ℝ ⊗[ℤ] Angles :=
  edge (dist a b) (dihedral a b c d) + edge (dist a c) (dihedral a c b d) + edge (dist a d) (dihedral a d b c) +
  edge (dist b c) (dihedral b c a d) + edge (dist b d) (dihedral b d a c) + edge (dist c d) (dihedral c d a b)

theorem arccos_quarter : Real.arccos (√2 / 2) = Real.pi / 4 := by
  rw [← Real.cos_pi_div_four, Real.arccos_cos] <;> linarith [Real.pi_pos]

theorem arccos_third : Real.arccos (1 / 2) = Real.pi / 3 := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos] <;> linarith [Real.pi_pos]

/-- Assignment `cut-and-put-together`, part 2, and the first check of the note. In the solid with the corners
`(0,0,0), (1,0,0), (1,1,0), (1,1,1)` three of the six angles are right angles, two are `π/4`, and the one at the edge
from `(0,0,0)` to `(1,1,1)` is `π/3`. The sum `D` is `0`. -/
theorem corner_solid :
    let a : Space := !₂[0, 0, 0]
    let b : Space := !₂[1, 0, 0]
    let c : Space := !₂[1, 1, 0]
    let d : Space := !₂[1, 1, 1]
    (dihedral a c b d = Real.pi / 2 ∧ dihedral b c a d = Real.pi / 2 ∧ dihedral b d a c = Real.pi / 2) ∧
    (dihedral a b c d = Real.pi / 4 ∧ dihedral c d a b = Real.pi / 4) ∧ dihedral a d b c = Real.pi / 3 ∧
    D a b c d = 0 := by
  intro a b c d
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : √2 ≠ 0 := by positivity
  have e1 : dihedral a c b d = Real.pi / 2 := by
    rw [dihedral_eq (c := 0) (m := 2 * √2) (a := 2) (b := 4) _ _ _ (by positivity) (by nlinarith)]
    · simp
    all_goals simp only [across, inner_three]; simp [a, b, c, d]
    all_goals norm_num
  have e2 : dihedral b c a d = Real.pi / 2 := by
    rw [dihedral_eq (c := 0) (m := 1) (a := 1) (b := 1) _ _ _ (by positivity) (by norm_num)]
    · simp
    all_goals simp only [across, inner_three]; simp [a, b, c, d]
  have e3 : dihedral b d a c = Real.pi / 2 := by
    rw [dihedral_eq (c := 0) (m := 2 * √2) (a := 4) (b := 2) _ _ _ (by positivity) (by nlinarith)]
    · simp
    all_goals simp only [across, inner_three]; simp [a, b, c, d]
    all_goals norm_num
  have e4 : dihedral a b c d = Real.pi / 4 := by
    rw [dihedral_eq (c := 1) (m := √2) (a := 1) (b := 2) _ _ _ (by positivity) (by nlinarith)]
    · rw [← arccos_quarter]; congr 1; field_simp; nlinarith
    all_goals simp only [across, inner_three]; simp [a, b, c, d]
    norm_num
  have e5 : dihedral c d a b = Real.pi / 4 := by
    rw [dihedral_eq (c := 1) (m := √2) (a := 2) (b := 1) _ _ _ (by positivity) (by nlinarith)]
    · rw [← arccos_quarter]; congr 1; field_simp; nlinarith
    all_goals simp only [across, inner_three]; simp [a, b, c, d]
    norm_num
  have e6 : dihedral a d b c = Real.pi / 3 := by
    rw [dihedral_eq (c := 3) (m := 6) (a := 6) (b := 6) _ _ _ (by positivity) (by norm_num)]
    · rw [← arccos_third]; congr 1; norm_num
    all_goals simp only [across, inner_three]; simp [a, b, c, d]
    all_goals norm_num
  refine ⟨⟨e1, e2, e3⟩, ⟨e4, e5⟩, e6, ?_⟩
  have z (l : ℝ) (n : ℕ) : edge l (Real.pi / n) = 0 := by
    rw [show Real.pi / n = ((1 / n : ℚ) : ℝ) * Real.pi by push_cast; ring]; exact edge_rational _ _
  have z2 (l : ℝ) := z l 2
  have z3 (l : ℝ) := z l 3
  have z4 (l : ℝ) := z l 4
  push_cast at z2 z3 z4
  rw [D, e1, e2, e3, e4, e5, e6]
  simp [z2, z3, z4]

/-- Assignment `cut-and-put-together`, part 2. The six solids `1 ≥ x_σ(1) ≥ x_σ(2) ≥ x_σ(3) ≥ 0`, one for each order of
the coordinates, fill the cube, and two different ones have no point with three different coordinates in common. -/
theorem six_solids : (∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ↔
      ∃ σ : Equiv.Perm (Fin 3), x (σ 0) ≤ 1 ∧ x (σ 1) ≤ x (σ 0) ∧ x (σ 2) ≤ x (σ 1) ∧ 0 ≤ x (σ 2)) ∧
    ∀ x : Fin 3 → ℝ, Function.Injective x → ∀ σ τ : Equiv.Perm (Fin 3),
      x (σ 1) ≤ x (σ 0) → x (σ 2) ≤ x (σ 1) → x (τ 1) ≤ x (τ 0) → x (τ 2) ≤ x (τ 1) → σ = τ := by
  have anti (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (h1 : x (σ 1) ≤ x (σ 0)) (h2 : x (σ 2) ≤ x (σ 1)) :
      Antitone (x ∘ σ) := by
    refine Fin.antitone_iff_succ_le.2 fun i => ?_
    fin_cases i
    exacts [h1, h2]
  constructor
  · intro x
    constructor
    · intro h
      have m := Tuple.monotone_sort (fun i => - x i)
      refine ⟨Tuple.sort (fun i => - x i), (h _).2, ?_, ?_, (h _).1⟩
      · exact neg_le_neg_iff.1 (m (show (0 : Fin 3) ≤ 1 by decide))
      · exact neg_le_neg_iff.1 (m (show (1 : Fin 3) ≤ 2 by decide))
    · rintro ⟨σ, h0, h1, h2, h3⟩ i
      obtain ⟨j, rfl⟩ := σ.surjective i
      have a1 := anti x σ h1 h2 (Fin.zero_le j)
      have a2 := anti x σ h1 h2 (Fin.le_last j)
      exact ⟨h3.trans a2, a1.trans h0⟩
  · intro x hx σ τ h1 h2 h3 h4
    have a := (anti x σ h1 h2).strictAnti_of_injective (hx.comp σ.injective)
    have b := (anti x τ h3 h4).strictAnti_of_injective (hx.comp τ.injective)
    have e : x ∘ σ = x ∘ τ := (StrictAnti.range_inj_of_wellFoundedGT a b).1 (by simp [Set.range_comp])
    exact Equiv.ext fun i => hx (congrFun e i)

/-- The angle of a regular tetrahedron, at the edge from `(1,1,1)` to `(1,-1,-1)` of the one with the corners
`(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)`. (All its edges are alike.) -/
noncomputable def tetrahedronAngle : ℝ := dihedral !₂[1, 1, 1] !₂[1, -1, -1] !₂[-1, 1, -1] !₂[-1, -1, 1]

/-- The angle of a regular octahedron, at the edge from `(1,0,0)` to `(0,1,0)` of the one with the corners
`±(1,0,0), ±(0,1,0), ±(0,0,1)`. -/
noncomputable def octahedronAngle : ℝ := dihedral !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] !₂[0, 0, -1]

/-- The angle of the icosahedron with the corners `(0, ±2, ±(1+√5))` and those that arise by moving the coordinates
round, at the edge from `(0,2,1+√5)` to `(0,-2,1+√5)`. The two faces there
have the third corners `(1+√5,0,2)` and `(-(1+√5),0,2)`. -/
noncomputable def icosahedronAngle : ℝ :=
  dihedral !₂[0, 2, 1 + √5] !₂[0, -2, 1 + √5] !₂[1 + √5, 0, 2] !₂[-(1 + √5), 0, 2]

/-- The angle of the dodecahedron with the corners `(±2, ±2, ±2)`, `(0, ±(√5-1), ±(√5+1))` and those that arise by
moving the coordinates round, at the edge from `(0,√5-1,√5+1)` to `(0,-(√5-1),√5+1)`. The two faces there contain
`(2,2,2)` and `(-2,2,2)`. -/
noncomputable def dodecahedronAngle : ℝ :=
  dihedral !₂[0, √5 - 1, √5 + 1] !₂[0, -(√5 - 1), √5 + 1] !₂[2, 2, 2] !₂[-2, 2, 2]

theorem tetrahedron_angle : tetrahedronAngle = Real.arccos (1 / 3) := by
  rw [tetrahedronAngle, dihedral_eq (c := 128) (m := 384) (a := 384) (b := 384) _ _ _ (by positivity) (by norm_num)]
  · norm_num
  all_goals simp only [across, inner_three]; simp
  all_goals norm_num

theorem octahedron_angle : octahedronAngle = Real.pi - Real.arccos (1 / 3) := by
  rw [octahedronAngle, dihedral_eq (c := -2) (m := 6) (a := 6) (b := 6) _ _ _ (by positivity) (by norm_num),
    ← Real.arccos_neg]
  · norm_num
  all_goals simp only [across, inner_three]; simp
  all_goals norm_num

theorem icosahedron_angle : icosahedronAngle = Real.arccos (-(√5 / 3)) := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [icosahedronAngle, dihedral_eq (c := 256 * (-(4 * √5))) (m := 256 * 12)
    (a := 256 * 12) (b := 256 * 12) _ _ _ (by positivity) (by ring)]
  · congr 1; ring
  · simp only [across, inner_three]; simp; linear_combination (0 : ℝ) * h
  · simp only [across, inner_three]; simp; linear_combination 512 * h
  · simp only [across, inner_three]; simp; linear_combination 512 * h

theorem dodecahedron_angle : dodecahedronAngle = Real.arccos (-(√5 / 5)) := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : 0 < 10 - 2 * √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h2 : √5 - 1 ≠ 0 := by intro e; have : √5 = 1 := by linarith
                             rw [this] at h; norm_num at h
  have h3 : 0 < 16 * (√5 - 1) ^ 4 := by positivity
  rw [dodecahedronAngle, dihedral_eq (c := 16 * (√5 - 1) ^ 4 * (2 - 2 * √5))
    (m := 16 * (√5 - 1) ^ 4 * (10 - 2 * √5)) (a := 16 * (√5 - 1) ^ 4 * (10 - 2 * √5))
    (b := 16 * (√5 - 1) ^ 4 * (10 - 2 * √5)) _ _ _ (by positivity) (by ring)]
  · rw [mul_div_mul_left _ _ h3.ne']
    congr 1
    rw [div_eq_iff h1.ne']
    linear_combination (-2 / 5 : ℝ) * h
  · simp only [across, inner_three]; simp; linear_combination 16 * (√5 - 1) ^ 4 * h
  · simp only [across, inner_three]; simp; linear_combination 16 * (√5 - 1) ^ 4 * h
  · simp only [across, inner_three]; simp; linear_combination 16 * (√5 - 1) ^ 4 * h

/-- The second check of the note: for the edge `1`, the twelve edges of a regular octahedron give `-2` times what the
six edges of a regular tetrahedron give. -/
theorem octahedron_tetrahedron : 12 • edge 1 octahedronAngle = (-2 : ℤ) • (6 • edge 1 tetrahedronAngle) := by
  have h : edge 1 octahedronAngle = - edge 1 tetrahedronAngle := by
    have h0 : edge 1 Real.pi = 0 := by simpa using edge_rational 1 1
    have := edge_add 1 octahedronAngle tetrahedronAngle
    rw [octahedron_angle, tetrahedron_angle, sub_add_cancel, h0] at this
    rw [octahedron_angle, tetrahedron_angle]
    exact eq_neg_of_add_eq_zero_left this.symm
  rw [h]
  module

theorem not_rational {θ : ℝ} (q : ℚ) (h : Real.cos (2 * θ) = q) (h1 : q ≠ -1) (h2 : q ≠ -1 / 2) (h3 : q ≠ 0)
    (h4 : q ≠ 1 / 2) (h5 : q ≠ 1) : ¬ ∃ r : ℚ, θ = r * Real.pi := by
  rintro ⟨r, hr⟩
  have := niven (θ := 2 * θ) ⟨2 * r, by rw [hr]; push_cast; ring⟩ ⟨q, h⟩
  rw [h] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with e | e | e | e | e
  · exact h1 (by exact_mod_cast e)
  · exact h2 (by exact_mod_cast e)
  · exact h3 (by exact_mod_cast e)
  · exact h4 (Rat.cast_injective (α := ℝ) (by push_cast; exact e))
  · exact h5 (by exact_mod_cast e)

/-- Assignment `cut-and-put-together`, part 4. For the regular octahedron (12 edges), icosahedron (30) and
dodecahedron (30) with an edge `l ≠ 0` the sum is not `0`, and neither is it for the tetrahedron (6). That all
edges of one of these solids have the same angle, and how many there are, is used and not proved here. -/
theorem regular_solids {l : ℝ} (hl : l ≠ 0) : 6 • edge l tetrahedronAngle ≠ 0 ∧ 12 • edge l octahedronAngle ≠ 0 ∧
    30 • edge l icosahedronAngle ≠ 0 ∧ 30 • edge l dodecahedronAngle ≠ 0 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s0 := Real.sqrt_nonneg 5
  have s3 : √5 ≤ 3 := by nlinarith
  have key (n : ℕ) (hn : n ≠ 0) (x : ℝ) (q : ℚ) (hx : -1 ≤ x) (hx' : x ≤ 1) (hq : 2 * x ^ 2 - 1 = q)
      (h1 : q ≠ -1) (h2 : q ≠ -1 / 2) (h3 : q ≠ 0) (h4 : q ≠ 1 / 2) (h5 : q ≠ 1) :
      n • edge l (Real.arccos x) ≠ 0 := by
    have := edge_irrational hl (not_rational (θ := Real.arccos x) q
      (by rw [Real.cos_two_mul, Real.cos_arccos hx hx', hq]) h1 h2 h3 h4 h5) (n := n) (by exact_mod_cast hn)
    rwa [natCast_zsmul] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tetrahedron_angle]
    apply key 6 (by norm_num) _ (-7 / 9) <;> norm_num
  · rw [octahedron_angle, ← Real.arccos_neg]
    apply key 12 (by norm_num) _ (-7 / 9) <;> norm_num
  · rw [icosahedron_angle]
    refine key 30 (by norm_num) _ (1 / 9) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
    · push_cast; linear_combination (2 / 9 : ℝ) * h
    all_goals norm_num
  · rw [dodecahedron_angle]
    refine key 30 (by norm_num) _ (-3 / 5) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
    · push_cast; linear_combination (2 / 25 : ℝ) * h
    all_goals norm_num

end Cut

/-! ### Multiplying polynomials with few multiplications -/

section Few

open Polynomial Matrix

/-- Two polynomials with `n` coefficients can be multiplied with `r` products: there are linear functions `f k` and
`g k` of the coefficients (given by the numbers `f k i` and `g k j`) and lists `z k`, for `k < r`, so that the
multiplication is the sum of the `f k ⊗ g k ⊗ z k`. In coordinates: the coefficient number `l` of `X^i X^j` is `1`
for `i + j = l` and `0` otherwise. -/
def Products (K : Type*) [Field K] (n r : ℕ) : Prop :=
  ∃ f g z : Fin r → ℕ → K, ∀ i < n, ∀ j < n, ∀ l, ∑ k, f k i * g k j * z k l = if i + j = l then 1 else 0

variable {K : Type*} [Field K]

/-- What `Products` means for polynomials: every coefficient of `p q` is a fixed combination of the `r` products. -/
theorem products_iff (n r : ℕ) : Products K n r ↔ ∃ f g z : Fin r → ℕ → K,
    ∀ p q : K[X], p.degree < n → q.degree < n → ∀ l, (p * q).coeff l =
      ∑ k, (∑ i ∈ Finset.range n, f k i * p.coeff i) * (∑ j ∈ Finset.range n, g k j * q.coeff j) * z k l := by
  constructor
  · rintro ⟨f, g, z, h⟩
    refine ⟨f, g, z, fun p q hp hq l => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : p = 0 := degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 (by simpa using hp))
      simp [this]
    have hp' := p.as_sum_range_C_mul_X_pow' (n := n) (by
      by_cases h0 : p = 0
      · simpa [h0] using hn
      · exact (natDegree_lt_iff_degree_lt h0).2 hp)
    have hq' := q.as_sum_range_C_mul_X_pow' (n := n) (by
      by_cases h0 : q = 0
      · simpa [h0] using hn
      · exact (natDegree_lt_iff_degree_lt h0).2 hq)
    have e : (p * q).coeff l = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        p.coeff i * q.coeff j * (if i + j = l then 1 else 0) := by
      conv_lhs => rw [hp', hq']
      rw [Finset.sum_mul_sum, finsetSum_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [finsetSum_coeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show C (p.coeff i) * X ^ i * (C (q.coeff j) * X ^ j) = C (p.coeff i * q.coeff j) * X ^ (i + j) by
        rw [C_mul]; ring, coeff_C_mul, coeff_X_pow]
      simp [eq_comm]
    rw [e]
    symm
    simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← h i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rintro ⟨f, g, z, h⟩
    refine ⟨f, g, z, fun i hi j hj l => ?_⟩
    have := h (X ^ i) (X ^ j) (by rw [degree_X_pow]; exact_mod_cast hi) (by rw [degree_X_pow]; exact_mod_cast hj) l
    rw [← pow_add, coeff_X_pow] at this
    simp only [coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, hi, hj, ite_true]
      at this
    rw [← this]
    simp [eq_comm]

/-- Note, first check: the product of two polynomials with `n ≥ 1` coefficients has its coefficients at the powers
`0, …, 2n - 2`, these are `2n - 1`, and all of them can be different from `0`. -/
theorem coefficients {n : ℕ} (hn : 1 ≤ n) : (∀ p q : ℝ[X], p.degree < n → q.degree < n →
      ∀ l, 2 * n - 1 ≤ l → (p * q).coeff l = 0) ∧
    ∃ p q : ℝ[X], p.degree < n ∧ q.degree < n ∧ ∀ l < 2 * n - 1, (p * q).coeff l ≠ 0 := by
  constructor
  · intro p q hp hq l hl
    by_cases h0 : p = 0
    · simp [h0]
    by_cases h1 : q = 0
    · simp [h1]
    have a := (natDegree_lt_iff_degree_lt h0).2 hp
    have b := (natDegree_lt_iff_degree_lt h1).2 hq
    exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  · have hd : (∑ i ∈ Finset.range n, X ^ i : ℝ[X]).degree < n := by
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i hi => ?_)
      rw [degree_X_pow]; exact Nat.cast_lt.2 (Finset.mem_range.1 hi)
    refine ⟨_, _, hd, hd, fun l hl => ne_of_gt ?_⟩
    rw [Finset.sum_mul_sum, finsetSum_coeff]
    simp_rw [finsetSum_coeff, ← pow_add, coeff_X_pow]
    have h0 (i j : ℕ) : (0 : ℝ) ≤ if l = i + j then 1 else 0 := by split_ifs <;> norm_num
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => h0 i j)
      ⟨min l (n - 1), Finset.mem_range.2 (by omega), Finset.sum_pos' (fun j _ => h0 _ j)
        ⟨l - min l (n - 1), Finset.mem_range.2 (by omega), ?_⟩⟩
    rw [ite_eq_left (by omega)]; norm_num

/-- Assignment `few-multiplications`, part 4. Fewer than `2n - 1` products are never enough. Here `P k i j` is the
value of the `k`-th product for the two polynomials `X^i` and `X^j`. Nothing at all is supposed about the `P k`, so
the bound does not only hold for products of the form `f(x) g(y)`. -/
theorem at_least {n r : ℕ} (hn : 1 ≤ n) (P : Fin r → ℕ → ℕ → K) (z : Fin r → ℕ → K)
    (h : ∀ i < n, ∀ j < n, ∀ l < 2 * n - 1, ∑ k, P k i j * z k l = if i + j = l then 1 else 0) :
    2 * n - 1 ≤ r := by
  let A : Matrix (Fin (2 * n - 1)) (Fin r) K := fun m k => P k (min (m : ℕ) (n - 1)) ((m : ℕ) - min (m : ℕ) (n - 1))
  let Z : Matrix (Fin r) (Fin (2 * n - 1)) K := fun k l => z k l
  have e : A * Z = 1 := by
    ext m l
    have hm := m.2
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (h _ (by omega) _ (by omega) l l.2).trans ?_
    congr 1
    rw [Fin.ext_iff, eq_iff_iff]
    omega
  have h1 := A.rank_mul_le_left Z
  rw [e, Matrix.rank_one, Fintype.card_fin] at h1
  exact h1.trans A.rank_le_width

/-- Assignment `few-multiplications`, parts 2 to 4, over every field with at least `2n - 1` elements, and so over the
real numbers: `r` products are enough exactly if `r ≥ 2n - 1`. In particular five are enough for `n = 3`. -/
theorem least {n r : ℕ} (hn : 1 ≤ n) (t : Fin (2 * n - 1) → K) (ht : Function.Injective t) :
    Products K n r ↔ 2 * n - 1 ≤ r := by
  constructor
  · rintro ⟨f, g, z, h⟩
    exact at_least hn (fun k i j => f k i * g k j) z fun i hi j hj l _ => h i hi j hj l
  · intro hr
    let V := Matrix.vandermonde t
    have hV : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.2 ht).isUnit
    let f : Fin r → ℕ → K := fun k i => if h : (k : ℕ) < 2 * n - 1 then t ⟨k, h⟩ ^ i else 0
    let z : Fin r → ℕ → K := fun k l =>
      if h : (k : ℕ) < 2 * n - 1 ∧ l < 2 * n - 1 then V⁻¹ ⟨l, h.2⟩ ⟨k, h.1⟩ else 0
    refine ⟨f, f, z, fun i hi j hj l => ?_⟩
    have s : ∑ k, f k i * f k j * z k l = ∑ k : Fin (2 * n - 1), t k ^ (i + j) *
        (if h : l < 2 * n - 1 then V⁻¹ ⟨l, h⟩ k else 0) := by
      symm
      refine Finset.sum_of_injOn (Fin.castLE hr) (Fin.castLE_injective hr).injOn (by simp) ?_ ?_
      · intro k _ hk
        have : ¬ (k : ℕ) < 2 * n - 1 := fun h => hk ⟨⟨k, h⟩, by simp, rfl⟩
        simp [f, this]
      · intro k _
        simp [f, z, pow_add]
    rw [s]
    by_cases hl : l < 2 * n - 1
    · have := congrFun (congrFun (Matrix.nonsing_inv_mul V hV) ⟨l, hl⟩) ⟨i + j, by omega⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simp only [hl, dite_true, Fin.mk.injEq] at this ⊢
      rw [show (if i + j = l then (1 : K) else 0) = if l = i + j then 1 else 0 by simp [eq_comm], ← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · simp [hl, show i + j ≠ l by omega]

theorem least_real {n r : ℕ} (hn : 1 ≤ n) : Products ℝ n r ↔ 2 * n - 1 ≤ r :=
  least hn (fun k => ((k : ℕ) : ℝ)) fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h)

theorem of_fintype {n r : ℕ} {ι : Type*} [Fintype ι] (hι : Fintype.card ι = r) (f g z : ι → ℕ → K)
    (h : ∀ i < n, ∀ j < n, ∀ l, ∑ k, f k i * g k j * z k l = if i + j = l then 1 else 0) : Products K n r := by
  let e := (Fintype.equivFinOfCardEq hι).symm
  exact ⟨f ∘ e, g ∘ e, z ∘ e, fun i hi j hj l => (Equiv.sum_comp e _).trans (h i hi j hj l)⟩

/-- Assignment `few-multiplications`, one step of part 6, over every field. Cut both polynomials into two halves and
use the three products `ac`, `bd` and `(a + b)(c + d)` of the halves. From `r` products for `n` coefficients one gets
`3r` products for `2n`. -/
theorem halves {n r : ℕ} (h : Products K n r) : Products K (2 * n) (3 * r) := by
  obtain ⟨f, g, z, h⟩ := h
  let A : Fin 3 → ℕ → K := fun c e => if (c = 0 ∧ e = 1) ∨ (c = 1 ∧ e = 0) then 0 else 1
  let w : ℕ → Fin r → ℕ → K := fun m k l => if m * n ≤ l then z k (l - m * n) else 0
  let B : Fin 3 → Fin r → ℕ → K := fun c k l =>
    if c = 0 then w 0 k l - w 1 k l else if c = 1 then w 2 k l - w 1 k l else w 1 k l
  refine of_fintype (ι := Fin 3 × Fin r) (by simp) (fun k i => A k.1 (i / n) * f k.2 (i % n))
    (fun k i => A k.1 (i / n) * g k.2 (i % n)) (fun k l => B k.1 k.2 l) fun i hi j hj l => ?_
  have hn : 0 < n := by omega
  have S (m : ℕ) : ∑ k, f k (i % n) * g k (j % n) * w m k l = if i % n + j % n + m * n = l then 1 else 0 := by
    by_cases hm : m * n ≤ l
    · simp only [w, hm, ite_true]
      rw [h _ (Nat.mod_lt _ hn) _ (Nat.mod_lt _ hn)]
      congr 1
      rw [eq_iff_iff]; omega
    · simp only [w, hm, ite_false, mul_zero, Finset.sum_const_zero]
      rw [ite_eq_right (by omega)]
  have di := Nat.div_add_mod i n
  have dj := Nat.div_add_mod j n
  have hi' : i / n < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hj' : j / n < 2 := Nat.div_lt_of_lt_mul (by omega)
  have key : ∑ k : Fin 3 × Fin r, A k.1 (i / n) * f k.2 (i % n) * (A k.1 (j / n) * g k.2 (j % n)) * B k.1 k.2 l =
      if i % n + j % n + (i / n + j / n) * n = l then 1 else 0 := by
    rw [← S, Fintype.sum_prod_type, Fin.sum_univ_three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    generalize i / n = a at hi' ⊢
    generalize j / n = b at hj' ⊢
    interval_cases a <;> interval_cases b <;> simp [A, B] <;> ring
  rw [key]
  congr 1
  rw [eq_iff_iff]
  have : (i / n + j / n) * n = n * (i / n) + n * (j / n) := by ring
  omega

/-- Assignment `few-multiplications`, part 6: this way takes `3^k` products for `n = 2^k`, over every field. -/
theorem powers_of_two (k : ℕ) : Products K (2 ^ k) (3 ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ l => if l = 0 then 1 else 0, fun i hi j hj l => ?_⟩
    have : i = 0 := by simpa using hi
    have : j = 0 := by simpa using hj
    subst i j
    simp [eq_comm]
  | succ k ih => rw [pow_succ', pow_succ']; exact halves ih

/-- Note, second check: for `n = 4` the way of part 6 takes `9` products. But `9` is not the least number for real
polynomials: `7` are enough, and fewer are not. -/
theorem nine : Products ℝ 4 9 ∧ Products ℝ 4 7 ∧ ¬ Products ℝ 4 6 := by
  refine ⟨powers_of_two 2, (least_real (by norm_num)).2 (by norm_num), fun h => ?_⟩
  have := (least_real (by norm_num)).1 h
  omega

/-- Assignment `few-multiplications`, part 5, for `n = 2`: over every field, also the one with two elements, three
products are enough, and two are not. -/
theorem two_coefficients : Products K 2 3 ∧ ¬ Products K 2 2 := by
  refine ⟨powers_of_two 1, ?_⟩
  rintro ⟨f, g, z, h⟩
  have := at_least (by norm_num) (fun k i j => f k i * g k j) z fun i hi j hj l _ => h i hi j hj l
  omega

/-- Over every field six products are enough for `n = 3`. -/
theorem six (K : Type*) [Field K] : Products K 3 6 := by
  let F : Matrix (Fin 6) (Fin 3) K := !![1, 0, 0; 0, 1, 0; 0, 0, 1; 1, 1, 0; 1, 0, 1; 0, 1, 1]
  let Z : Matrix (Fin 6) (Fin 5) K :=
    !![1, -1, -1, 0, 0; 0, -1, 1, -1, 0; 0, 0, -1, -1, 1; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0]
  refine ⟨fun k i => if h : i < 3 then F k ⟨i, h⟩ else 0, fun k i => if h : i < 3 then F k ⟨i, h⟩ else 0,
    fun k l => if h : l < 5 then Z k ⟨l, h⟩ else 0, fun i hi j hj l => ?_⟩
  by_cases hl : l < 5
  · interval_cases i <;> interval_cases j <;> interval_cases l <;> simp [F, Z, Fin.sum_univ_succ]
  · simp [hl, show i + j ≠ l by omega]

/-- Assignment `few-multiplications`, part 5, for `n = 3`: over the field with two elements five products are not
enough, though they are over the real numbers. The least number is six. -/
theorem two_elements : ¬ Products (ZMod 2) 3 5 ∧ Products (ZMod 2) 3 6 := by
  refine ⟨?_, six _⟩
  rintro ⟨f, g, z, h⟩
  let A : Matrix (Fin 5) (Fin 5) (ZMod 2) := fun m k => f k (min (m : ℕ) 2) * g k ((m : ℕ) - min (m : ℕ) 2)
  let Z : Matrix (Fin 5) (Fin 5) (ZMod 2) := fun k l => z k l
  have e : A * Z = 1 := by
    ext m l
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (h _ (by omega) _ (by omega) l).trans ?_
    congr 1
    rw [Fin.ext_iff, eq_iff_iff]
    omega
  have e' : Z * A = 1 := mul_eq_one_comm.1 e
  have p (i j : Fin 3) (k : Fin 5) : f k i * g k j = A ⟨i + j, by omega⟩ k := by
    have a : (fun k => f k i * g k j) ᵥ* Z = (Pi.single ⟨i + j, by omega⟩ 1 : Fin 5 → ZMod 2) := by
      ext l
      refine (h i i.2 j j.2 l).trans ?_
      simp [Pi.single_apply, Fin.ext_iff, eq_comm]
    have b := congrArg (· ᵥ* A) a
    simp only [Matrix.vecMul_vecMul, e', Matrix.vecMul_one, Matrix.single_one_vecMul] at b
    exact congrFun b k
  have three : ∀ u v : Fin 3 → ZMod 2, u 0 * v 1 = u 1 * v 0 → u 0 * v 2 = u 1 * v 1 → u 0 * v 2 = u 2 * v 0 →
      u 1 * v 2 = u 2 * v 1 → (![u 0 * v 0, u 0 * v 1, u 0 * v 2, u 1 * v 2, u 2 * v 2] : Fin 5 → ZMod 2) ∈
      ({0, ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![1, 1, 1, 1, 1]} : Finset (Fin 5 → ZMod 2)) := by decide
  have col (k : Fin 5) : A.transpose k ∈
      ({![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![1, 1, 1, 1, 1]} : Finset (Fin 5 → ZMod 2)) := by
    have q : A.transpose k = ![f k 0 * g k 0, f k 0 * g k 1, f k 0 * g k 2, f k 1 * g k 2, f k 2 * g k 2] := by
      ext m
      fin_cases m
      exacts [(p 0 0 k).symm, (p 0 1 k).symm, (p 0 2 k).symm, (p 1 2 k).symm, (p 2 2 k).symm]
    have m := three (fun i => f k i) (fun i => g k i) ((p 0 1 k).trans (p 1 0 k).symm)
      ((p 0 2 k).trans (p 1 1 k).symm) ((p 0 2 k).trans (p 2 0 k).symm) ((p 1 2 k).trans (p 2 1 k).symm)
    replace m : A.transpose k ∈
        ({0, ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![1, 1, 1, 1, 1]} : Finset (Fin 5 → ZMod 2)) := by rw [q]; exact m
    refine (Finset.mem_insert.1 m).resolve_left fun h0 => ?_
    have d := congrFun (congrFun e' k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero] at d
    · exact zero_ne_one d
    · intro m _
      rw [show A m k = 0 from congrFun h0 m, mul_zero]
  have inj : Function.Injective A.transpose := by
    intro k k' hk
    by_contra hne
    have d := congrFun (congrFun e' k) k'
    have d' := congrFun (congrFun e' k) k
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at d
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at d'
    refine zero_ne_one (d.symm.trans (Eq.trans (Finset.sum_congr rfl fun m _ => ?_) d'))
    rw [show A m k' = A m k from (congrFun hk m).symm]
  have c := Finset.card_le_card_of_injOn (s := Finset.univ) A.transpose (fun k _ => col k) inj.injOn
  have c' := c.trans Finset.card_le_three
  simp at c'

end Few

/-! ### Exchange the factors -/

section Exchange

open Module TensorProduct

variable (U : Type*) [AddCommGroup U] [Module ℂ U]

/-- Assignment `exchange-the-factors`: the operator `τ` on `U ⊗ U` with `τ(u ⊗ v) = v ⊗ u`. -/
noncomputable def tau : End ℂ (U ⊗[ℂ] U) := (TensorProduct.comm ℂ U U).toLinearMap

/-- Assignment `exchange-the-factors`, part 1: `τ` exists, there is only one, and `τ² = 1`. -/
theorem tau_exists : (∃! t : End ℂ (U ⊗[ℂ] U), ∀ u v : U, t (u ⊗ₜ v) = v ⊗ₜ u) ∧ tau U * tau U = 1 := by
  refine ⟨⟨tau U, fun _ _ => rfl, fun t h => TensorProduct.ext' fun u v => h u v⟩, ?_⟩
  exact TensorProduct.ext' fun _ _ => rfl

variable {U}

/-- Assignment `exchange-the-factors`, part 2: `f ⊗ f` commutes with `τ`, so it keeps both eigenspaces. -/
theorem map_comm (f : End ℂ U) : map f f * tau U = tau U * map f f :=
  TensorProduct.ext' fun _ _ => rfl

theorem map_mem (f : End ℂ U) (e : ℂ) :
    ∀ t ∈ (tau U).eigenspace e, map f f t ∈ (tau U).eigenspace e := by
  intro t ht
  rw [End.mem_eigenspace_iff] at ht ⊢
  have := LinearMap.congr_fun (map_comm f) t
  simp only [mul_apply_eq_comp] at this
  rw [← this, ht, map_smul]

/-- Assignment `exchange-the-factors`, part 2: from eigenvectors `u` and `v` of `f` with the eigenvalues `λ` and `μ`
one gets `u ⊗ v + v ⊗ u` in the first eigenspace of `τ` and `u ⊗ v - v ⊗ u` in the second, and `f ⊗ f` multiplies
both by `λμ`. -/
theorem pair_eigen (f : End ℂ U) {u v : U} {a b : ℂ} (hu : f u = a • u) (hv : f v = b • v) :
    tau U (u ⊗ₜ v + v ⊗ₜ u) = u ⊗ₜ v + v ⊗ₜ u ∧ tau U (u ⊗ₜ v - v ⊗ₜ u) = -(u ⊗ₜ v - v ⊗ₜ u) ∧
    map f f (u ⊗ₜ v + v ⊗ₜ u) = (a * b) • (u ⊗ₜ v + v ⊗ₜ u) ∧
    map f f (u ⊗ₜ v - v ⊗ₜ u) = (a * b) • (u ⊗ₜ v - v ⊗ₜ u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [tau, add_comm]
  · simp [tau]
  · simp only [map_add, map_tmul, hu, hv, smul_tmul_smul, smul_add, mul_comm b a]
  · simp only [map_sub, map_tmul, hu, hv, smul_tmul_smul, smul_sub, mul_comm b a]

variable [FiniteDimensional ℂ U]

/-- Assignment `exchange-the-factors`, part 3: the trace of `τ(f ⊗ f)` is the trace of `f²`, for every operator `f`. -/
theorem trace_tau_map (f : End ℂ U) :
    LinearMap.trace ℂ _ (tau U * map f f) = LinearMap.trace ℂ _ (f * f) := by
  let b := finBasis ℂ U
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.tensorProduct b), LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.toMatrix_mul b f f, Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Basis.tensorProduct_apply, mul_apply_eq_comp, map_tmul]
  change (b.tensorProduct b).repr (f (b j) ⊗ₜ f (b i)) (i, j) = _
  rw [Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

/-- The trace of `τ` is `n = dim U`; for `n = 2` this is the first check of the note. -/
theorem trace_tau : LinearMap.trace ℂ _ (tau U) = (finrank ℂ U : ℂ) := by
  have := trace_tau_map (1 : End ℂ U)
  rwa [show map (1 : End ℂ U) 1 = (1 : End ℂ (U ⊗[ℂ] U)) from TensorProduct.map_id, mul_one, mul_one,
    LinearMap.trace_one] at this

theorem trace_tau_two (h : finrank ℂ U = 2) : LinearMap.trace ℂ _ (tau U) = 2 := by
  rw [trace_tau, h]; norm_num

/-- Assignment `exchange-the-factors`, part 3. For `e = 1` and `e = -1` the trace of `f ⊗ f` on the eigenspace of `τ`
for `e` is half of `(tr f)² + e tr(f²)`, for every operator `f`. -/
theorem trace_part (f : End ℂ U) {e : ℂ} (he : e * e = 1) :
    LinearMap.trace ℂ _ ((map f f).restrict (map_mem f e)) =
      ((LinearMap.trace ℂ _ f) ^ 2 + e * LinearMap.trace ℂ _ (f * f)) / 2 := by
  let P : End ℂ (U ⊗[ℂ] U) := (1 / 2 : ℂ) • (1 + e • tau U)
  have h2 (t) : tau U (tau U t) = t := LinearMap.congr_fun (tau_exists U).2 t
  have hP (t) : P t ∈ (tau U).eigenspace e := by
    rw [End.mem_eigenspace_iff]
    simp only [P, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, map_smul, map_add, h2, smul_smul,
      smul_add]
    rw [show e * (1 / 2 * e) = 1 / 2 by linear_combination (1 / 2 : ℂ) * he, mul_comm e, add_comm]
  have hi (t) (ht : t ∈ (tau U).eigenspace e) : P t = t := by
    rw [End.mem_eigenspace_iff] at ht
    simp only [P, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, ht, smul_smul, he, one_smul]
    module
  have hQ (t) : (map f f * P) t ∈ (tau U).eigenspace e := map_mem f e _ (hP t)
  have a := LinearMap.trace_restrict_eq_of_forall_mem _ (map f f * P) hQ
  have b : (map f f * P).restrict (fun t _ => hQ t) = (map f f).restrict (map_mem f e) := by
    ext t
    simp [LinearMap.restrict_apply, hi t t.2]
  rw [← b, a]
  have c : map f f * P = (1 / 2 : ℂ) • (map f f + e • (tau U * map f f)) := by
    simp only [P, mul_smul_comm, mul_add, mul_one, map_comm]
  rw [c, map_smul, map_add, map_smul, trace_tau_map, LinearMap.trace_tensorProduct', smul_eq_mul, smul_eq_mul]
  ring

/-- Assignment `exchange-the-factors`, part 1: the dimensions of the two eigenspaces. -/
theorem dimensions : finrank ℂ ((tau U).eigenspace 1) = finrank ℂ U * (finrank ℂ U + 1) / 2 ∧
    finrank ℂ ((tau U).eigenspace (-1)) = finrank ℂ U * (finrank ℂ U - 1) / 2 := by
  have key (e : ℂ) (he : e * e = 1) : (finrank ℂ ((tau U).eigenspace e) : ℂ) =
      ((finrank ℂ U : ℂ) ^ 2 + e * finrank ℂ U) / 2 := by
    have := trace_part (1 : End ℂ U) he
    rw [mul_one, LinearMap.trace_one] at this
    rw [← this, ← LinearMap.trace_one]
    congr 1
    ext t
    simp [LinearMap.restrict_apply, show map (1 : End ℂ U) 1 = (1 : End ℂ (U ⊗[ℂ] U)) from TensorProduct.map_id]
  constructor
  · have h := key 1 (by norm_num)
    have : 2 * finrank ℂ ((tau U).eigenspace 1) = finrank ℂ U * (finrank ℂ U + 1) := by
      have : (2 * finrank ℂ ((tau U).eigenspace 1) : ℂ) = finrank ℂ U * (finrank ℂ U + 1) := by rw [h]; ring
      exact_mod_cast this
    omega
  · have h := key (-1) (by norm_num)
    have : 2 * finrank ℂ ((tau U).eigenspace (-1)) + finrank ℂ U = finrank ℂ U * finrank ℂ U := by
      have : (2 * finrank ℂ ((tau U).eigenspace (-1)) + finrank ℂ U : ℂ) = finrank ℂ U * finrank ℂ U := by
        rw [h]; ring
      exact_mod_cast this
    rw [Nat.mul_sub_one]
    omega

/-- Assignment `exchange-the-factors`, part 1: which eigenvalues `τ` has. For `n ≥ 2` they are `1` and `-1`. For
`n = 1` there is only the eigenvalue `1`. -/
theorem eigenvalues (hn : 1 ≤ finrank ℂ U) (e : ℂ) :
    (tau U).HasEigenvalue e ↔ e = 1 ∨ (e = -1 ∧ 2 ≤ finrank ℂ U) := by
  have pos (e : ℂ) : (tau U).HasEigenvalue e ↔ 0 < finrank ℂ ((tau U).eigenspace e) := by
    rw [End.hasEigenvalue_iff, ← Submodule.one_le_finrank_iff]; rfl
  obtain ⟨d1, d2⟩ := dimensions (U := U)
  have p1 : (tau U).HasEigenvalue 1 := by
    rw [pos, d1]; exact Nat.div_pos (by nlinarith) (by norm_num)
  have p2 : (tau U).HasEigenvalue (-1) ↔ 2 ≤ finrank ℂ U := by
    rw [pos, d2]
    constructor
    · intro h
      by_contra hc
      have : finrank ℂ U = 1 := by omega
      simp [this] at h
    · intro h
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
      rw [hm]
      exact Nat.div_pos (by rw [show 2 + m - 1 = 1 + m by omega]; nlinarith) (by norm_num)
  constructor
  · intro h
    obtain ⟨t, ht, h0⟩ := h.exists_hasEigenvector
    rw [End.mem_eigenspace_iff] at ht
    have h2 : tau U (tau U t) = t := LinearMap.congr_fun (tau_exists U).2 t
    rw [ht, map_smul, ht, smul_smul] at h2
    have h3 : (e * e - 1) • t = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    have h4 : (e - 1) * (e + 1) = 0 := by linear_combination (smul_eq_zero.1 h3).resolve_right h0
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Or.inl (sub_eq_zero.1 h5)
    · have : e = -1 := eq_neg_of_add_eq_zero_left h5
      subst this
      exact Or.inr ⟨rfl, p2.1 h⟩
  · rintro (rfl | ⟨rfl, h⟩)
    exacts [p1, p2.2 h]

/-- Assignment `exchange-the-factors`, part 4. For `n = 2` the eigenspace for `-1` has the dimension `1`, and there
`f ⊗ f` multiplies by the determinant of `f`. -/
theorem determinant (h : finrank ℂ U = 2) (f : End ℂ U) : finrank ℂ ((tau U).eigenspace (-1)) = 1 ∧
    ∀ t : U ⊗[ℂ] U, tau U t = -t → map f f t = LinearMap.det f • t := by
  have h1 : finrank ℂ ((tau U).eigenspace (-1)) = 1 := by rw [dimensions.2, h]
  refine ⟨h1, fun t ht => ?_⟩
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h1
  let R := (map f f).restrict (map_mem f (-1))
  obtain ⟨c, hc⟩ := hv (R v)
  have hR : R = c • 1 := by
    ext w
    obtain ⟨d, rfl⟩ := hv w
    rw [map_smul, ← hc, smul_comm]
    rfl
  have tr := trace_part f (e := -1) (by norm_num)
  change LinearMap.trace ℂ _ R = _ at tr
  rw [hR, map_smul, LinearMap.trace_one, h1] at tr
  have hd : LinearMap.det f = c := by
    let b := finBasisOfFinrankEq ℂ U h
    rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul,
      Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at tr
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [smul_eq_mul, Nat.cast_one, mul_one] at tr
    rw [tr]; ring
  have := congrArg Subtype.val (LinearMap.congr_fun hR ⟨t, by rw [End.mem_eigenspace_iff, ht]; simp⟩)
  rw [hd]
  exact this

/-- A tensor in `U ⊗ U ⊗ U` in coordinates: a basis `e 0, …, e (n-1)` of `U` is chosen, and `t x` is the coefficient
of `e (x 0) ⊗ e (x 1) ⊗ e (x 2)`. Permuting the three factors permutes the three places of `x`. -/
abbrev Three (n : ℕ) : Type := (Fin 3 → Fin n) → ℂ

/-- The tensors with three factors that no permutation changes. -/
def symmetric (n : ℕ) : Submodule ℂ (Three n) where
  carrier := {t | ∀ (s : Equiv.Perm (Fin 3)) x, t (x ∘ s) = t x}
  add_mem' ha hb s x := by simp [ha s x, hb s x]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha s x := by simp [ha s x]

/-- The tensors with three factors that each permutation multiplies by its sign. -/
def alternating (n : ℕ) : Submodule ℂ (Three n) where
  carrier := {t | ∀ (s : Equiv.Perm (Fin 3)) x, t (x ∘ s) = ((Equiv.Perm.sign s : ℤ) : ℂ) * t x}
  add_mem' ha hb s x := by simp [ha s x, hb s x, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' c _ ha s x := by simp [ha s x]; ring

/-- The three entries of `x` without their order. -/
def entries {n : ℕ} (x : Fin 3 → Fin n) : Sym (Fin n) 3 := ⟨Finset.univ.val.map x, by simp⟩

theorem entries_comp {n : ℕ} (x : Fin 3 → Fin n) (s : Equiv.Perm (Fin 3)) : entries (x ∘ s) = entries x := by
  apply Subtype.ext
  change Finset.univ.val.map (x ∘ s) = Finset.univ.val.map x
  rw [← Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv s)

theorem entries_eq {n : ℕ} {x y : Fin 3 → Fin n} (h : entries x = entries y) :
    ∃ s : Equiv.Perm (Fin 3), y = x ∘ s := by
  have h' : entries (x ∘ Tuple.sort x) = entries (y ∘ Tuple.sort y) := by rw [entries_comp, entries_comp, h]
  have e : x ∘ Tuple.sort x = y ∘ Tuple.sort y := by
    have h1 := congrArg Subtype.val h'
    simp only [entries, Fin.univ_val_map, Multiset.coe_eq_coe] at h1
    exact List.ofFn_injective
      (h1.eq_of_sortedLE (Tuple.monotone_sort x).sortedLE_ofFn (Tuple.monotone_sort y).sortedLE_ofFn)
  refine ⟨(Tuple.sort y).symm.trans (Tuple.sort x), ?_⟩
  funext i
  have := congrFun e ((Tuple.sort y).symm i)
  simpa using this.symm

theorem entries_surjective {n : ℕ} : Function.Surjective (entries (n := n)) := by
  rintro ⟨m, hm⟩
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hl : l.length = 3 := hm
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hl
  exact ⟨![a, b, c], Subtype.ext rfl⟩

/-- Assignment `exchange-the-factors`, part 5: the tensors that no permutation changes have the dimension
`n(n+1)(n+2)/6`. -/
theorem finrank_symmetric (n : ℕ) : finrank ℂ (symmetric n) = (n + 2).choose 3 := by
  let F : (Sym (Fin n) 3 → ℂ) →ₗ[ℂ] symmetric n :=
    { toFun := fun h => ⟨fun x => h (entries x), fun s x => by simp only [entries_comp]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : Function.Bijective F := by
    constructor
    · intro h h' e
      funext m
      obtain ⟨x, rfl⟩ := entries_surjective m
      exact congrFun (congrArg Subtype.val e) x
    · intro t
      refine ⟨fun m => t.1 (Function.surjInv entries_surjective m), Subtype.ext (funext fun x => ?_)⟩
      obtain ⟨s, hs⟩ := entries_eq (Function.surjInv_eq entries_surjective (entries x))
      change t.1 _ = t.1 x
      conv_rhs => rw [hs]
      exact (t.2 s _).symm
  rw [← (LinearEquiv.ofBijective F hF).finrank_eq, finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose,
    Fintype.card_fin]
  rfl

/-- The second check of the note: for `n = 2` the dimension is `4`. -/
theorem finrank_symmetric_two : finrank ℂ (symmetric 2) = 4 := by
  rw [finrank_symmetric]; rfl

/-- Assignment `exchange-the-factors`, part 5: the tensors that change by the sign have the dimension
`n(n-1)(n-2)/6`. For `n = 1` and `n = 2` this is `0`. -/
theorem finrank_alternating (n : ℕ) : finrank ℂ (alternating n) = n.choose 3 := by
  classical
  let F : alternating n →ₗ[ℂ] ((Fin 3 ↪o Fin n) → ℂ) :=
    { toFun := fun t s => t.1 s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : Function.Bijective F := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro t ht
      apply Subtype.ext
      funext x
      by_cases hx : Function.Injective x
      · have m := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
        have a : t.1 (x ∘ Tuple.sort x) = 0 := congrFun ht (OrderEmbedding.ofStrictMono _ m)
        rw [t.2] at a
        refine (mul_eq_zero.1 a).resolve_left ?_
        exact_mod_cast (Equiv.Perm.sign (Tuple.sort x)).ne_zero
      · obtain ⟨i, j, hij, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by simpa [Function.Injective] using hx
        have a := t.2 (Equiv.swap i j) x
        have b : x ∘ Equiv.swap i j = x := by
          funext k
          by_cases h1 : k = i
          · subst h1; simp [hij]
          by_cases h2 : k = j
          · subst h2; simp [hij]
          simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [b, Equiv.Perm.sign_swap hne] at a
        push_cast at a
        change t.1 x = 0
        linear_combination a / 2
    · intro h
      let G : (Fin 3 ↪o Fin n) → Three n := fun s x => (Matrix.of fun i j => if x i = s j then (1 : ℂ) else 0).det
      have hG (s) : G s ∈ alternating n := fun p x => by
        change (Matrix.det ((Matrix.of fun i j => if x i = s j then (1 : ℂ) else 0).submatrix p id)) = _
        rw [Matrix.det_permute]
      refine ⟨∑ s, h s • ⟨G s, hG s⟩, ?_⟩
      funext s'
      have v (s : Fin 3 ↪o Fin n) : G s s' = if s = s' then 1 else 0 := by
        split_ifs with e
        · subst e
          change Matrix.det _ = _
          rw [← Matrix.det_one (n := Fin 3) (R := ℂ)]
          congr 1
          ext i j
          simp [Matrix.one_apply]
        · have : ∃ j, ∀ i, s' i ≠ s j := by
            by_contra hc
            push Not at hc
            refine e ?_
            have r : Set.range s ⊆ Set.range s' := by
              rintro _ ⟨j, rfl⟩
              exact hc j
            have r' : Set.range s = Set.range s' := Set.eq_of_subset_of_card_le r (by
              rw [Set.card_range_of_injective s.injective, Set.card_range_of_injective s'.injective])
            exact DFunLike.coe_injective ((StrictMono.range_inj_of_wellFoundedLT s.strictMono s'.strictMono).1 r')
          obtain ⟨j, hj⟩ := this
          exact Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp [hj i]
      rw [map_sum, Finset.sum_apply]
      simp_rw [map_smul]
      change ∑ s, h s * G s s' = h s'
      simp [v]
  rw [(LinearEquiv.ofBijective F hF).finrank_eq, finrank_fintype_fun_eq_card,
    Fintype.card_congr (Set.powersetCard.ofFinEmbEquiv (n := 3) (I := Fin n)), ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, Nat.card_fin]

/-- Assignment `exchange-the-factors`, part 5: what the two kinds leave over has the dimension `2n(n² - 1)/3`, which
is not `0` for `n ≥ 2`; the equation is multiplied by `3`. -/
theorem rest (n : ℕ) : 3 * (finrank ℂ (symmetric n) + finrank ℂ (alternating n)) + 2 * n * (n ^ 2 - 1) = 3 * n ^ 3 := by
  have c (m : ℕ) : 6 * (m + 2).choose 3 = (m + 2) * (m + 1) * m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]; rfl
      rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.choose_succ_succ' (m + 2) 2, mul_add, ih]
      linear_combination 3 * h2
  rw [finrank_symmetric, finrank_alternating]
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    have h1 := c m
    have h2 := c (m + 2)
    have h3 : (m + 2) ^ 2 - 1 = m ^ 2 + 4 * m + 3 := by
      rw [show (m + 2) ^ 2 = m ^ 2 + 4 * m + 3 + 1 by ring, Nat.add_sub_cancel]
    rw [h3]
    nlinarith

end Exchange

end Arche.Drills.Claims.WhatTensorsMeasure
