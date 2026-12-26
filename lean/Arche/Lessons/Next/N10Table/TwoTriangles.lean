import Arche.Lessons.Next.N10Table.PascalConverse
import Arche.Lessons.PlaneCurves.PascalCubics
import Arche.Lessons.Conics.PascalProjection
import Arche.Lessons.ProjectivePlanes.FivePoints

/-!
geo.table.two-triangles.proof: Pascal's theorem for six points of a conic, and its converse for the
six sides of the two triangles as points of the dual plane.
-/

namespace Arche.Lessons.Next.N10Table.TwoTriangles
open MvPolynomial Matrix
open Arche.Lessons.PlaneCurves
open Basic Lines Conics Rules SharedC PascalConverse
open scoped Classical
noncomputable section

/-- The set `Γ_M` of the points `x` with `xᵀ M x = 0`. -/
def Γ (M : Matrix (Fin 3) (Fin 3) ℝ) : Set (Plane ℝ) := {P | P.rep ⬝ᵥ M *ᵥ P.rep = 0}

/-- The tangent at `x`, the line of the points `y` with `xᵀ M y = 0`. -/
def tangent (M : Matrix (Fin 3) (Fin 3) ℝ) (P : Plane ℝ) : Set (Plane ℝ) :=
  {R | P.rep ⬝ᵥ M *ᵥ R.rep = 0}

/-- The line through two points. -/
def line (P Q : Plane ℝ) : Set (Plane ℝ) := {R | On (side P Q) R}

/-- The set `l` of points is a tangent of `Γ_M`. -/
def IsTangent (M : Matrix (Fin 3) (Fin 3) ℝ) (l : Set (Plane ℝ)) : Prop :=
  ∃ P ∈ Γ M, l = tangent M P

/-! ### Bilinear algebra -/

section algebra
variable {M : Matrix (Fin 3) (Fin 3) ℝ}

lemma symm_dot (hM : M.IsSymm) (x y : Fin 3 → ℝ) : x ⬝ᵥ M *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq]

lemma symm_swap (hM : M.IsSymm) (x y : Fin 3 → ℝ) : x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [symm_dot hM, dotProduct_comm]

/-- The form determines the symmetric matrix. -/
lemma form_ext {S T : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) (hT : T.IsSymm)
    (h : ∀ x, x ⬝ᵥ S *ᵥ x = x ⬝ᵥ T *ᵥ x) : S = T := by
  have pol (x y : Fin 3 → ℝ) : x ⬝ᵥ S *ᵥ y = x ⬝ᵥ T *ᵥ y := by
    have := h (x + y)
    simp only [mulVec_add, dotProduct_add, add_dotProduct] at this
    linarith [h x, h y, symm_swap hS x y, symm_swap hT x y]
  ext i j
  simpa using pol (Pi.single i 1) (Pi.single j 1)

lemma form_smul (c : ℝ) (x : Fin 3 → ℝ) : (c • x) ⬝ᵥ M *ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ M *ᵥ x) := by
  simp [mulVec_smul]; ring

lemma mem_mk {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ Γ M ↔ v ⬝ᵥ M *ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  change _ ⬝ᵥ _ = _ ↔ _
  rw [← hc, Units.smul_def, form_smul, mul_eq_zero, or_iff_right (pow_ne_zero 2 c.ne_zero)]

end algebra

/-- Two equal lines have proportional coefficients. -/
lemma coeff_of_eq {u v : Fin 3 → ℝ} (hv : v ≠ 0) (h : ∀ R, On v R → On u R) :
    ∃ c : ℝ, u = c • v := by
  have key (e : Fin 3 → ℝ) : u ⬝ᵥ v ⨯₃ e = 0 := by
    by_cases h0 : v ⨯₃ e = 0
    · rw [h0, dotProduct_zero]
    · exact (on_mk h0).1 (h _ ((on_mk h0).2 (by simp)))
  refine parallel hv ?_
  have a := key ![1, 0, 0]
  have b := key ![0, 1, 0]
  have c := key ![0, 0, 1]
  simp [cross_apply, dotProduct, Fin.sum_univ_three] at a b c
  ext i; fin_cases i <;> simp [cross_apply] <;> linarith

/-- Step 1. The line with the coefficients `u` is a tangent of `Γ_N` exactly if `uᵀ N⁻¹ u = 0`. -/
lemma step_one {N : Matrix (Fin 3) (Fin 3) ℝ} (hN : N.IsSymm) (uN : IsUnit N.det)
    {u : Fin 3 → ℝ} (hu : u ≠ 0) :
    IsTangent N {R | On u R} ↔ u ⬝ᵥ N⁻¹ *ᵥ u = 0 := by
  have tan (P : Plane ℝ) (R : Plane ℝ) : R ∈ tangent N P ↔ On (N *ᵥ P.rep) R := by
    rw [on_iff, ← symm_dot hN]; rfl
  constructor
  · rintro ⟨P, hP, e⟩
    have nz : N *ᵥ P.rep ≠ 0 := mulVec_ne_zero uN P.rep_ne_zero
    obtain ⟨c, rfl⟩ := coeff_of_eq nz fun R hR => by
      have : R ∈ {R | On u R} := e ▸ (tan P R).2 hR
      exact this
    have hP' : P.rep ⬝ᵥ N *ᵥ P.rep = 0 := hP
    rw [form_smul, mulVec_mulVec, nonsing_inv_mul _ uN, one_mulVec, dotProduct_comm, hP', mul_zero]
  · intro h
    have uN' : IsUnit N⁻¹.det := isUnit_nonsing_inv_det N uN
    have nz : N⁻¹ *ᵥ u ≠ 0 := mulVec_ne_zero uN' hu
    have back : N *ᵥ (N⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv _ uN, one_mulVec]
    refine ⟨Projectivization.mk ℝ _ nz, (mem_mk nz).2 ?_, ?_⟩
    · rw [back, dotProduct_comm, h]
    · ext R
      rw [tan]
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ _ nz
      rw [← hc, Units.smul_def, mulVec_smul, back, on_iff, smul_dotProduct, smul_eq_mul, mul_eq_zero,
        or_iff_right c.ne_zero, ← on_iff]
      rfl

/-- Step 2, the first half. No line contains three points of `Γ_M`. -/
lemma no_three {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (uM : IsUnit M.det)
    {P Q R : Plane ℝ} (hP : P ∈ Γ M) (hQ : Q ∈ Γ M) (hR : R ∈ Γ M) (PQ : P ≠ Q) (PR : P ≠ R)
    (QR : Q ≠ R) {a : Fin 3 → ℝ} (ha : a ≠ 0) : ¬ (On a P ∧ On a Q ∧ On a R) := by
  rintro ⟨aP, aQ, aR⟩
  have cr : P.rep ⨯₃ Q.rep ≠ 0 := side_ne PQ
  have hP : P.rep ⬝ᵥ M *ᵥ P.rep = 0 := hP
  have hQ : Q.rep ⬝ᵥ M *ᵥ Q.rep = 0 := hQ
  have hR : R.rep ⬝ᵥ M *ᵥ R.rep = 0 := hR
  -- the third zero is a combination of the two others, with coefficients different from zero
  obtain ⟨α, β, e⟩ := (Arche.Lessons.Conics.NormalForm.join_iff cr R.rep).2
    (on_iff.1 (On.of_same PQ ha (on_left _ _) (on_right _ _) aP aQ aR))
  have nα : α ≠ 0 := by
    rintro rfl
    apply QR
    rw [← Q.mk_rep, ← R.mk_rep, eq_comm, Projectivization.mk_eq_mk_iff']
    exact ⟨β, by rw [e, zero_smul, zero_add]⟩
  have nβ : β ≠ 0 := by
    rintro rfl
    apply PR
    rw [← P.mk_rep, ← R.mk_rep, eq_comm, Projectivization.mk_eq_mk_iff']
    exact ⟨α, by rw [e, zero_smul, add_zero]⟩
  -- so the form is zero on the plane `W` that belongs to the line
  have hPQ : P.rep ⬝ᵥ M *ᵥ Q.rep = 0 := by
    rw [e] at hR
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hP, hQ, symm_swap hM Q.rep P.rep] at hR
    have : α * β * (P.rep ⬝ᵥ M *ᵥ Q.rep) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero nα nβ)
  -- and `M` carries `W` into the line perpendicular to `W`
  obtain ⟨r, hr⟩ := Arche.Lessons.Conics.PascalProjection.common cr cr (by simp) (by simp) hP (by rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]; exact hPQ)
  obtain ⟨s, hs⟩ := Arche.Lessons.Conics.PascalProjection.common cr cr (by simp) (by simp) hPQ hQ
  have nr : r ≠ 0 := by
    rintro rfl
    exact mulVec_ne_zero uM P.rep_ne_zero (by rw [hr, zero_smul])
  have : M *ᵥ (Q.rep - (s / r) • P.rep) = 0 := by
    rw [mulVec_sub, mulVec_smul, hr, hs, smul_smul, div_mul_cancel₀ _ nr, sub_self]
  have z : Q.rep - (s / r) • P.rep = 0 := by
    by_contra h; exact mulVec_ne_zero uM h this
  exact cr (by rw [sub_eq_zero.1 z]; simp)

/-- Of six objects in two classes three are in the same class. -/
lemma six_two {H G : Fin 6 → Prop} (h : ∀ i, H i ∨ G i) :
    (∃ i j l, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ H i ∧ H j ∧ H l) ∨
      ∃ i j l, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧ G i ∧ G j ∧ G l := by
  have c := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) H
  simp only [Finset.card_univ, Fintype.card_fin] at c
  rcases (by omega : 2 < (Finset.univ.filter H).card ∨
    2 < (Finset.univ.filter fun i => ¬ H i).card) with h' | h'
  · obtain ⟨i, hi, j, hj, l, hl, a, b, c⟩ := Finset.two_lt_card.1 h'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hl
    exact .inl ⟨i, j, l, a, c, b, hi, hj, hl⟩
  · obtain ⟨i, hi, j, hj, l, hl, a, b, c⟩ := Finset.two_lt_card.1 h'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hl
    exact .inr ⟨i, j, l, a, c, b, (h i).resolve_left hi, (h j).resolve_left hj,
      (h l).resolve_left hl⟩

/-! ### The six sides, as points of the dual plane -/

/-- The corners are numbered `A, B, C, A', B', C'`, and the sides are
`AB, BC, C'A', B'C', A'B', CA`. These are the first and the second corner of each side. -/
def e₁ : Fin 6 → Fin 6 := ![0, 1, 5, 4, 3, 2]
/-- The second corners. -/
def e₂ : Fin 6 → Fin 6 := ![1, 2, 3, 5, 4, 0]

section sides
variable {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (uM : IsUnit M.det)
  {c : Fin 6 → Plane ℝ} (cinj : Function.Injective c) (cM : ∀ i, c i ∈ Γ M)

lemma e_ne (i : Fin 6) : e₁ i ≠ e₂ i := by revert i; decide

/-- The sides as points of the dual plane. -/
def dualSide (cinj : Function.Injective c) (i : Fin 6) : Plane ℝ :=
  Projectivization.mk ℝ (side (c (e₁ i)) (c (e₂ i))) (side_ne (cinj.ne (e_ne i)))

/-- A line of the dual plane is a point `W`, and it contains the sides that pass through `W`. -/
lemma on_dual {a : Fin 3 → ℝ} (ha : a ≠ 0) (i : Fin 6) : On a (dualSide cinj i) ↔
    On (side (c (e₁ i)) (c (e₂ i))) (Projectivization.mk ℝ a ha) := by
  rw [dualSide, on_mk, on_mk, dotProduct_comm]

lemma on_dual_rep (W : Plane ℝ) (i : Fin 6) : On W.rep (dualSide cinj i) ↔
    On (side (c (e₁ i)) (c (e₂ i))) W := by
  rw [on_dual cinj W.rep_ne_zero, W.mk_rep]

/-- The corner `y` belongs to the side `i`. -/
abbrev Of (y i : Fin 6) : Prop := y = e₁ i ∨ y = e₂ i

lemma on_of {y i : Fin 6} (h : Of y i) : On (side (c (e₁ i)) (c (e₂ i))) (c y) := by
  rcases h with rfl | rfl
  exacts [on_left _ _, on_right _ _]

/-- By the first step a side is a tangent of `Γ_N` exactly if it is a zero of `uᵀ N⁻¹ u`. -/
lemma dual_tangent {N : Matrix (Fin 3) (Fin 3) ℝ} (hN : N.IsSymm) (uN : IsUnit N.det) (i : Fin 6) :
    dualSide cinj i ∈ Γ N⁻¹ ↔ IsTangent N (line (c (e₁ i)) (c (e₂ i))) :=
  (mem_mk _).trans (step_one hN uN (side_ne (cinj.ne (e_ne i)))).symm

include hM uM cinj cM

/-- A side contains only two of the six points. -/
lemma only_two {y i : Fin 6} (h : ¬ Of y i) : ¬ On (side (c (e₁ i)) (c (e₂ i))) (c y) := by
  rw [not_or] at h
  exact fun h' => no_three hM uM (cM _) (cM _) (cM y) (cinj.ne (e_ne i)) (cinj.ne (Ne.symm h.1))
    (cinj.ne (Ne.symm h.2)) (side_ne (cinj.ne (e_ne i))) ⟨on_left _ _, on_right _ _, h'⟩

/-- Two sides of the same triangle meet only in the common corner. -/
lemma meet_corner {y i j : Fin 6} (ij : i ≠ j) (hi : Of y i) (hj : Of y j) {W : Plane ℝ}
    (wi : On (side (c (e₁ i)) (c (e₂ i))) W) (wj : On (side (c (e₁ j)) (c (e₂ j))) W) : W = c y := by
  by_contra h
  obtain ⟨z, hz, nz⟩ : ∃ z, Of z j ∧ ¬ Of z i :=
    (by decide : ∀ i j : Fin 6, i ≠ j → ∃ z, Of z j ∧ ¬ Of z i) i j ij
  exact only_two hM uM cinj cM nz
    (On.of_same h (side_ne (cinj.ne (e_ne j))) wi (on_of hi) wj (on_of hj) (on_of hz))

/-- Step 2, the second half. No three of the six sides pass through one point. -/
lemma step_two : NoThree (dualSide cinj) := by
  intro a ha i j l ij jl il ⟨h1, h2, h3⟩
  rw [on_dual cinj ha] at h1 h2 h3
  -- two of the sides belong to the same triangle, and the third does not contain their corner
  obtain ⟨y, h⟩ := (by decide : ∀ i j l : Fin 6, i ≠ j → j ≠ l → i ≠ l → ∃ y,
    (Of y i ∧ Of y j ∧ ¬ Of y l) ∨ (Of y j ∧ Of y l ∧ ¬ Of y i) ∨ (Of y i ∧ Of y l ∧ ¬ Of y j))
      i j l ij jl il
  rcases h with ⟨u, v, n⟩ | ⟨u, v, n⟩ | ⟨u, v, n⟩
  · exact only_two hM uM cinj cM n (meet_corner hM uM cinj cM ij u v h1 h2 ▸ h3)
  · exact only_two hM uM cinj cM n (meet_corner hM uM cinj cM jl u v h2 h3 ▸ h1)
  · exact only_two hM uM cinj cM n (meet_corner hM uM cinj cM il u v h1 h3 ▸ h2)

/-- Step 3. The common point `U` of `BC` and `C'A'`, the common point `V` of `CA` and `A'B'` and the
common point `W` of `AC'` and `B'B` lie on one line, by Pascal's theorem for `B, C, A, C', A', B'`. -/
lemma step_three : ∃ U V W : Plane ℝ, U ≠ V ∧
    (On (side (c 1) (c 2)) U ∧ On (side (c 5) (c 3)) U) ∧
    (On (side (c 2) (c 0)) V ∧ On (side (c 3) (c 4)) V) ∧
    (On (side (c 0) (c 5)) W ∧ On (side (c 4) (c 1)) W) ∧
    ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ On a U ∧ On a V ∧ On a W := by
  let Q : Hom ℝ := ∑ i, X i * lin (M i)
  have ev (x : Fin 3 → ℝ) : eval x Q = x ⬝ᵥ M *ᵥ x := by
    simp only [Q, map_sum, map_mul, eval_X, eval_lin]; rfl
  have hQ : Q.IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (lin_homogeneous _)
  -- `Q` is not a product of two linear forms: one of them would be zero at three of the points
  have irr : ¬ ∃ L N : Hom ℝ, L.IsHomogeneous 1 ∧ N.IsHomogeneous 1 ∧ Q = L * N := by
    rintro ⟨L, N, hL, hN, eQ⟩
    obtain ⟨a, rfl⟩ := exists_lin hL
    obtain ⟨b, rfl⟩ := exists_lin hN
    have nz : lin a * lin b ≠ 0 := by
      intro h0
      have : M = 0 := form_ext hM (by simp [IsSymm]) fun x => by
        rw [← ev, eQ, h0]; simp
      rw [this] at uM
      simp at uM
    have na : a ≠ 0 := by rintro rfl; simp [lin_zero] at nz
    have nb : b ≠ 0 := by rintro rfl; simp [lin_zero] at nz
    have two (i : Fin 6) : On a (c i) ∨ On b (c i) := by
      apply vanishes_mul.1
      rw [← eQ, Vanishes, ev]; exact cM i
    rcases six_two two with ⟨i, j, l, ij, jl, il, h⟩ | ⟨i, j, l, ij, jl, il, h⟩
    · exact no_three hM uM (cM i) (cM j) (cM l) (cinj.ne ij) (cinj.ne il) (cinj.ne jl) na h
    · exact no_three hM uM (cM i) (cM j) (cM l) (cinj.ne ij) (cinj.ne il) (cinj.ne jl) nb h
  let σ : Fin 6 → Fin 6 := ![1, 2, 0, 5, 3, 4]
  have σi : Function.Injective σ := by decide
  have pin : Function.Injective (c ∘ σ) := cinj.comp σi
  have onQ (i : Fin 6) : Vanishes Q ((c ∘ σ) i) := by rw [Vanishes, ev]; exact cM _
  obtain ⟨U, hU, -⟩ := exists_meet (PascalCubics.sides_cross hQ irr pin onQ
    (i := 0) (j := 1) (l := 3) (m := 4) (by decide) (by decide) (by decide))
  obtain ⟨V, hV, -⟩ := exists_meet (PascalCubics.sides_cross hQ irr pin onQ
    (i := 1) (j := 2) (l := 4) (m := 5) (by decide) (by decide) (by decide))
  obtain ⟨W, hW, -⟩ := exists_meet (PascalCubics.sides_cross hQ irr pin onQ
    (i := 2) (j := 3) (l := 5) (m := 0) (by decide) (by decide) (by decide))
  refine ⟨U, V, W, ?_, hU, hV, hW, PascalCubics.collinear hQ irr pin onQ hU hV hW⟩
  -- a common value would lie on three of the sides
  rintro rfl
  refine step_two hM uM cinj cM U.rep U.rep_ne_zero 1 5 2 (by decide) (by decide) (by decide) ?_
  simp only [on_dual_rep]
  exact ⟨hU.1, hV.1, hU.2⟩

end sides

/-! ### Step 4 -/

/-- A form of degree two has a symmetric matrix. -/
lemma to_matrix {Q : Hom ℝ} (hQ : Q.IsHomogeneous 2) :
    ∃ S : Matrix (Fin 3) (Fin 3) ℝ, S.IsSymm ∧ ∀ x, x ⬝ᵥ S *ᵥ x = eval x Q := by
  choose a ha using fun i => exists_lin (hQ.pderiv (i := i))
  refine ⟨of fun i j => (a i j + a j i) / 4, by ext i j; simp [add_comm], fun x => ?_⟩
  have e := congrArg (eval x) hQ.sum_X_mul_pderiv
  rw [two_nsmul] at e
  simp only [ha, map_add, map_mul, eval_X, eval_lin, dotProduct, Fin.sum_univ_three] at e
  simp only [mulVec, dotProduct, Fin.sum_univ_three, of_apply]
  linarith

/-- If the matrix were not invertible, the zeros would lie on two lines, or on one. -/
lemma invertible {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) (nS : S ≠ 0) {t : Fin 6 → Plane ℝ}
    (gen : NoThree t) (zero : ∀ i, t i ∈ Γ S) : IsUnit S.det := by
  rw [isUnit_iff_ne_zero]
  intro d
  obtain ⟨v, hv, kv⟩ := exists_mulVec_eq_zero_iff.2 d
  have zero (i) : (t i).rep ⬝ᵥ S *ᵥ (t i).rep = 0 := zero i
  by_cases h : ∃ i j, (v ⨯₃ (t i).rep) ⬝ᵥ (t j).rep ≠ 0
  · obtain ⟨i, j, hd⟩ := h
    set x := (t i).rep
    set y := (t j).rep
    set D := (v ⨯₃ x) ⬝ᵥ y with hD
    -- the coordinates of `w` in the basis `v, x, y`
    have cramer (w : Fin 3 → ℝ) : D • w = ((x ⨯₃ y) ⬝ᵥ w) • v + ((y ⨯₃ v) ⬝ᵥ w) • x
        + ((v ⨯₃ x) ⬝ᵥ w) • y := by
      ext l; fin_cases l <;> simp [hD, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    have form (w : Fin 3 → ℝ) : D ^ 2 * (w ⬝ᵥ S *ᵥ w) =
        2 * (((y ⨯₃ v) ⬝ᵥ w) * ((v ⨯₃ x) ⬝ᵥ w)) * (x ⬝ᵥ S *ᵥ y) := by
      have kv' (w : Fin 3 → ℝ) : v ⬝ᵥ S *ᵥ w = 0 := by rw [symm_swap hS, kv, dotProduct_zero]
      rw [← form_smul, cramer]
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, kv, kv', dotProduct_zero, symm_swap hS y x,
        show x ⬝ᵥ S *ᵥ x = 0 from zero i, show y ⬝ᵥ S *ᵥ y = 0 from zero j]
      ring
    have nxy : x ⬝ᵥ S *ᵥ y ≠ 0 := by
      intro h0
      apply nS
      refine form_ext hS (by simp [IsSymm]) fun w => ?_
      have := form w
      rw [h0, mul_zero] at this
      rw [(mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hd)]; simp
    have two (l : Fin 6) : On (y ⨯₃ v) (t l) ∨ On (v ⨯₃ x) (t l) := by
      have := form (t l).rep
      rw [zero l, mul_zero, eq_comm, mul_eq_zero, or_iff_left nxy, mul_eq_zero,
        or_iff_right two_ne_zero, mul_eq_zero] at this
      simpa only [on_iff] using this
    have n1 : v ⨯₃ x ≠ 0 := by intro h; rw [hD, h, zero_dotProduct] at hd; exact hd rfl
    have n2 : y ⨯₃ v ≠ 0 := by
      intro h
      apply hd
      have : D = (y ⨯₃ v) ⬝ᵥ x := by
        rw [hD]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [this, h, zero_dotProduct]
    rcases six_two two with ⟨i, j, l, ij, jl, il, h⟩ | ⟨i, j, l, ij, jl, il, h⟩
    · exact gen _ n2 i j l ij jl il h
    · exact gen _ n1 i j l ij jl il h
  · push Not at h
    have : ∃ i, v ⨯₃ (t i).rep ≠ 0 := by
      by_contra h'
      push Not at h'
      have hh (i) : ∃ r : ℝ, v = r • (t i).rep := parallel (t i).rep_ne_zero (h' i)
      obtain ⟨r, hr⟩ := hh 0
      obtain ⟨s, hs⟩ := hh 1
      have ns : s ≠ 0 := by rintro rfl; exact hv (by rw [hs, zero_smul])
      have nr : r ≠ 0 := by rintro rfl; exact hv (by rw [hr, zero_smul])
      refine (inj gen).ne (show (0 : Fin 6) ≠ 1 by decide) ?_
      rw [← (t 0).mk_rep, ← (t 1).mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨r⁻¹ * s, by rw [mul_smul, ← hs, hr, inv_smul_smul₀ nr]⟩
    obtain ⟨i, hi⟩ := this
    exact gen _ hi 0 1 2 (by decide) (by decide) (by decide)
      ⟨on_iff.2 (h i 0), on_iff.2 (h i 1), on_iff.2 (h i 2)⟩

open Arche.Lessons.ProjectivePlanes in
/-- The uniqueness in geo.projective.five-points, for symmetric matrices. -/
lemma five_points {S T : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) (hT : T.IsSymm) (nS : S ≠ 0)
    (nT : T ≠ 0) (s : Finset (Plane ℝ)) (card : s.card = 5)
    (four : ∀ a : Fin 3 → ℝ, a ≠ 0 → ∀ P ∈ s, ∀ Q ∈ s, ∀ R ∈ s, ∀ O ∈ s, [P, Q, R, O].Nodup →
      ¬ (On a P ∧ On a Q ∧ On a R ∧ On a O))
    (zS : ∀ P ∈ s, P ∈ Γ S) (zT : ∀ P ∈ s, P ∈ Γ T) : ∃ r : ℝ, T = r • S := by
  have rinj : Function.Injective (Projectivization.rep : Plane ℝ → Fin 3 → ℝ) := fun P Q h => by
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨1, by rw [h, one_smul]⟩
  have ord {a b c d e : Fin 3 → ℝ} (o : FivePoints.order (s.image Projectivization.rep) a b c d e) :
      ∃ P ∈ s, ∃ Q ∈ s, ∃ R ∈ s, ∃ O ∈ s, [P, Q, R, O].Nodup ∧
        P.rep = a ∧ Q.rep = b ∧ R.rep = c ∧ O.rep = d := by
    unfold FivePoints.order at o
    have cd : ([a, b, c, d, e].toFinset).card = [a, b, c, d, e].length := by
      have : [a, b, c, d, e].toFinset = {a, b, c, d, e} := by simp
      rw [this, ← o, Finset.card_image_of_injective _ rinj, card]; rfl
    have nd : [a, b, c, d, e].Nodup := Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 cd)
    have mem {x} (h : x ∈ ({a, b, c, d, e} : Finset (Fin 3 → ℝ))) : ∃ P ∈ s, P.rep = x := by
      rw [← o] at h; simpa using h
    obtain ⟨P, hP, rfl⟩ := mem (x := a) (by simp)
    obtain ⟨Q, hQ, rfl⟩ := mem (x := b) (by simp)
    obtain ⟨R, hR, rfl⟩ := mem (x := c) (by simp)
    obtain ⟨O, hO, rfl⟩ := mem (x := d) (by simp)
    refine ⟨P, hP, Q, hQ, R, hR, O, hO, ?_, rfl, rfl, rfl, rfl⟩
    refine List.Nodup.of_map Projectivization.rep ?_
    exact nd.sublist (by simp)
  have on {P Q R : Plane ℝ} (h : FivePoints.On P.rep Q.rep R.rep) : On (side P Q) R := by
    obtain ⟨i, j, h⟩ := h
    rw [on_iff, h, side]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  obtain ⟨F, -, uniq⟩ := FivePoints.arbitrary (s.image Projectivization.rep)
    (by rw [Finset.card_image_of_injective _ rinj, card])
    (by simp only [Finset.mem_image]; rintro _ ⟨P, -, rfl⟩; exact P.rep_ne_zero)
    (by
      intro a b c d e o k h
      obtain ⟨P, -, Q, -, R, -, O, -, nd, rfl, rfl, rfl, rfl⟩ := ord o
      have : P ≠ Q := by simp at nd; tauto
      apply this
      rw [← P.mk_rep, ← Q.mk_rep, eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨k, h.symm⟩)
    (by
      intro a b c d e o h h'
      obtain ⟨P, hP, Q, hQ, R, hR, O, hO, nd, rfl, rfl, rfl, rfl⟩ := ord o
      have : P ≠ Q := by simp at nd; tauto
      exact four _ (side_ne this) P hP Q hQ R hR O hO nd ⟨on_left _ _, on_right _ _, on h', on h⟩)
  -- the six coefficients in the frame `F`
  let b (i : Fin 3) : Fin 3 → ℝ := F.symm (Pi.single i 1)
  let co (N : Matrix (Fin 3) (Fin 3) ℝ) : FivePoints.Quad ℝ :=
    ![b 0 ⬝ᵥ N *ᵥ b 0, b 1 ⬝ᵥ N *ᵥ b 1, b 2 ⬝ᵥ N *ᵥ b 2, 2 * (b 0 ⬝ᵥ N *ᵥ b 1),
      2 * (b 0 ⬝ᵥ N *ᵥ b 2), 2 * (b 1 ⬝ᵥ N *ᵥ b 2)]
  have val {N : Matrix (Fin 3) (Fin 3) ℝ} (hN : N.IsSymm) (x : Fin 3 → ℝ) :
      FivePoints.eval (F x 0) (F x 1) (F x 2) (co N) = x ⬝ᵥ N *ᵥ x := by
    have e : x = F x 0 • b 0 + F x 1 • b 1 + F x 2 • b 2 := by
      apply F.injective
      simp only [map_add, map_smul, b, LinearEquiv.apply_symm_apply]
      ext i; fin_cases i <;> simp
    conv_rhs => rw [e]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, symm_swap hN (b 1) (b 0), symm_swap hN (b 2) (b 0),
      symm_swap hN (b 2) (b 1)]
    simp [FivePoints.eval, co]; ring
  have ne {N : Matrix (Fin 3) (Fin 3) ℝ} (hN : N.IsSymm) (nN : N ≠ 0) : co N ≠ 0 := fun h => nN (by
    refine form_ext hN (by simp [IsSymm]) fun x => ?_
    rw [← val hN, h]; simp [FivePoints.eval])
  have fits {N : Matrix (Fin 3) (Fin 3) ℝ} (hN : N.IsSymm) (z : ∀ P ∈ s, P ∈ Γ N) :
      FivePoints.Fits (s.image Projectivization.rep) F (co N) := by
    intro p hp
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hp
    rw [val hN]; exact z P hP
  obtain ⟨r, hr⟩ := uniq _ _ (ne hS nS) (ne hT nT) (fits hS zS) (fits hT zT)
  refine ⟨r, form_ext hT (hS.smul r) fun x => ?_⟩
  rw [← val hT, hr, smul_mulVec, dotProduct_smul, ← val hS]
  simp [FivePoints.eval]; ring

/-- Two invertible symmetric matrices with five common zeros are proportional: no four of the zeros
lie on one line, since no three do. -/
lemma five_common {S T : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) (hT : T.IsSymm)
    (uS : IsUnit S.det) (uT : IsUnit T.det) (s : Finset (Plane ℝ)) (card : s.card = 5)
    (zS : ∀ P ∈ s, P ∈ Γ S) (zT : ∀ P ∈ s, P ∈ Γ T) : ∃ r : ℝ, r ≠ 0 ∧ T = r • S := by
  have nz {N : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit N.det) : N ≠ 0 := by rintro rfl; simp at h
  obtain ⟨r, hr⟩ := five_points hS hT (nz uS) (nz uT) s card (by
    intro a ha P hP Q hQ R hR O hO nd h
    simp at nd
    exact no_three hS uS (zS P hP) (zS Q hQ) (zS R hR) nd.1.1 nd.1.2.1 nd.2.1.1 ha
      ⟨h.1, h.2.1, h.2.2.1⟩) zS zT
  exact ⟨r, by rintro rfl; exact nz uT (by rw [hr, zero_smul]), hr⟩

/-- All six sides of the triangles `ABC` and `A'B'C'` are tangents of `Γ_N`. -/
def SidesTouch (N : Matrix (Fin 3) (Fin 3) ℝ) (A B C A' B' C' : Plane ℝ) : Prop :=
  IsTangent N (line A B) ∧ IsTangent N (line B C) ∧ IsTangent N (line C A) ∧
  IsTangent N (line A' B') ∧ IsTangent N (line B' C') ∧ IsTangent N (line C' A')

/-- geo.table.two-triangles.proof. For six different points of `Γ_M` there is an invertible symmetric
matrix `N`, unique up to a factor, such that the six sides are tangents of `Γ_N`. -/
theorem two_triangles {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (uM : IsUnit M.det)
    {A B C A' B' C' : Plane ℝ} (nd : [A, B, C, A', B', C'].Nodup)
    (on : ∀ P ∈ [A, B, C, A', B', C'], P ∈ Γ M) :
    ∃ N : Matrix (Fin 3) (Fin 3) ℝ, N.IsSymm ∧ IsUnit N.det ∧ SidesTouch N A B C A' B' C' ∧
      ∀ N' : Matrix (Fin 3) (Fin 3) ℝ, N'.IsSymm → IsUnit N'.det → SidesTouch N' A B C A' B' C' →
        ∃ r : ℝ, r ≠ 0 ∧ N' = r • N := by
  let c : Fin 6 → Plane ℝ := ![A, B, C, A', B', C']
  have cinj : Function.Injective c := List.nodup_ofFn.1 (by simpa [c, List.ofFn_succ] using nd)
  have cM (i) : c i ∈ Γ M := on _ (by fin_cases i <;> simp [c])
  let t := dualSide cinj
  have gen : NoThree t := step_two hM uM cinj cM
  have tinj := inj gen
  -- tangents of `Γ_N`, by the first step
  have touch {N : Matrix (Fin 3) (Fin 3) ℝ} (hN : N.IsSymm) (uN : IsUnit N.det) :
      SidesTouch N A B C A' B' C' ↔ ∀ i, t i ∈ Γ N⁻¹ := by
    simp only [t, dual_tangent cinj hN uN]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩ i
      fin_cases i
      exacts [h1, h2, h6, h5, h4, h3]
    · intro h
      exact ⟨h 0, h 1, h 5, h 4, h 3, h 2⟩
  obtain ⟨U, V, W, -, hU, hV, hW, a, ha, aU, aV, aW⟩ := step_three hM uM cinj cM
  -- three points of the dual plane: the lines `BB'`, `UV` and `AC'`
  let X := Projectivization.mk ℝ (side (c 4) (c 1)) (side_ne (cinj.ne (by decide)))
  let Y := Projectivization.mk ℝ a ha
  let Z := Projectivization.mk ℝ (side (c 0) (c 5)) (side_ne (cinj.ne (by decide)))
  have flip {b : Fin 3 → ℝ} (hb : b ≠ 0) {R : Plane ℝ} (h : On b R) :
      On R.rep (Projectivization.mk ℝ b hb) := by
    rw [on_mk, dotProduct_comm]; exact on_iff.1 h
  have pass {i j : Fin 6} (ij : i ≠ j) {R T : Plane ℝ} (h1 : On (side (c (e₁ i)) (c (e₂ i))) R)
      (h2 : On (side (c (e₁ j)) (c (e₂ j))) R) (h3 : On R.rep T) : On (side (t i) (t j)) T :=
    On.of_same (tinj.ne ij) R.rep_ne_zero (on_left _ _) (on_right _ _)
      ((on_dual_rep cinj R i).2 h1) ((on_dual_rep cinj R j).2 h2) h3
  obtain ⟨Q, nQ, hQ, zQ⟩ := pascal_converse t gen X Y Z
    ⟨pass (R := c 1) (by decide) (on_right _ _) (on_left _ _) (flip _ (on_right _ _)),
      pass (R := c 4) (by decide) (on_left _ _) (on_right _ _) (flip _ (on_left _ _))⟩
    ⟨pass (R := U) (by decide) hU.1 hU.2 (flip _ aU), pass (R := V) (by decide) hV.2 hV.1 (flip _ aV)⟩
    ⟨pass (R := c 5) (by decide) (on_left _ _) (on_right _ _) (flip _ (on_right _ _)),
      pass (R := c 0) (by decide) (on_right _ _) (on_left _ _) (flip _ (on_left _ _))⟩
    ⟨W.rep, W.rep_ne_zero, flip _ hW.2, flip _ aW, flip _ hW.1⟩
  obtain ⟨S, hS, eS⟩ := to_matrix hQ
  have nS : S ≠ 0 := by
    rintro rfl
    exact nQ (MvPolynomial.funext fun x => by rw [← eS]; simp)
  have zS (i) : t i ∈ Γ S := (eS _).trans (zQ i)
  have uS := invertible hS nS gen zS
  have inv2 : S⁻¹⁻¹ = S := nonsing_inv_nonsing_inv S uS
  have uN := isUnit_nonsing_inv_det S uS
  refine ⟨S⁻¹, hS.inv, uN, (touch hS.inv uN).2 (by rwa [inv2]), fun N' hN' uN' h' => ?_⟩
  obtain ⟨r, nr, hr⟩ := five_common hS hN'.inv uS (isUnit_nonsing_inv_det N' uN')
    ((Finset.univ.erase (5 : Fin 6)).image t)
    (by rw [Finset.card_image_of_injective _ tinj]; simp)
    (by simp only [Finset.mem_image]; rintro _ ⟨i, -, rfl⟩; exact zS i)
    (by simp only [Finset.mem_image]; rintro _ ⟨i, -, rfl⟩; exact (touch hN' uN').1 h' i)
  refine ⟨r⁻¹, inv_ne_zero nr, ?_⟩
  rw [← nonsing_inv_nonsing_inv N' uN', hr]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, inv_mul_cancel₀ nr, nonsing_inv_mul _ uS, one_smul]

end
end Arche.Lessons.Next.N10Table.TwoTriangles
