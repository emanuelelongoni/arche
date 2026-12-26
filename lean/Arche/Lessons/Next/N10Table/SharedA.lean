import Arche.Lessons.Conics.Dandelin
import Arche.Lessons.Conics.Focal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Planes in space as copies of the coordinate plane

Shared lemmas for the certificates of the cone: a plane in space is the image of `ℝ²` under a map that
keeps distances, and two given points of it can be put on the first axis, symmetric to the origin.
-/

namespace Arche.Lessons.Next.N10Table.SharedA

open Real Metric
open Arche.Lessons.Conics.Dandelin (Space plane)
open Arche.Lessons.Conics.Focal (Plane)
open scoped RealInnerProductSpace

/-- In space there is a unit vector that is orthogonal to two given vectors. -/
theorem exists_unit_orth (a b : Space) : ∃ v : Space, ‖v‖ = 1 ∧ ⟪v, a⟫ = 0 ∧ ⟪v, b⟫ = 0 := by
  let W : Submodule ℝ Space := Submodule.span ℝ {a, b}
  have hW : Module.finrank ℝ W ≤ 2 := by
    have := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset Space)
    have c : ({a, b} : Finset Space).card ≤ 2 := Finset.card_le_two
    simp only [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans c
  have hsum := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : Wᗮ)
  have v0 : v ≠ 0 := fun h => hne (Subtype.ext h)
  have key : ∀ x ∈ W, ⟪v, x⟫ = 0 := fun x hx => Submodule.inner_left_of_mem_orthogonal hx hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v0)]
  · rw [real_inner_smul_left, key a (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_left, key b (Submodule.subset_span (by simp)), mul_zero]

/-- Three unit vectors in space, each orthogonal to the others. -/
structure Frame (m u v : Space) : Prop where
  mm : ⟪m, m⟫ = 1
  uu : ⟪u, u⟫ = 1
  vv : ⟪v, v⟫ = 1
  mu : ⟪m, u⟫ = 0
  mv : ⟪m, v⟫ = 0
  uv : ⟪u, v⟫ = 0

theorem inner_self_one {x : Space} (h : ‖x‖ = 1) : ⟪x, x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, h]; norm_num

/-- Every vector is the sum of its three components. -/
theorem Frame.expand {m u v : Space} (h : Frame m u v) (X : Space) :
    X = ⟪X, m⟫ • m + ⟪X, u⟫ • u + ⟪X, v⟫ • v := by
  have on : Orthonormal ℝ ![m, u, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h.mm, h.uu, h.vv, h.mu, h.mv, h.uv, real_inner_comm, -inner_self_eq_norm_sq_to_K]
  let b : OrthonormalBasis (Fin 3) ℝ Space :=
    (basisOfOrthonormalOfCardEqFinrank on (by simp)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact on)
  have e := b.sum_repr X
  rw [Fin.sum_univ_three] at e
  have bi : ∀ i, b i = ![m, u, v] i := by intro i; simp [b]
  simp only [b.repr_apply_apply, bi] at e
  simpa [real_inner_comm] using e.symm

/-- A unit vector is the first vector of a frame, and the second one can be chosen in the direction of a
given vector orthogonal to it. -/
theorem exists_frame {m d : Space} (hm : ‖m‖ = 1) (hd : ⟪d, m⟫ = 0) :
    ∃ u v, Frame m u v ∧ d = ‖d‖ • u := by
  obtain ⟨u, hu, hum, hdu⟩ : ∃ u : Space, ‖u‖ = 1 ∧ ⟪u, m⟫ = 0 ∧ d = ‖d‖ • u := by
    by_cases h0 : d = 0
    · obtain ⟨u, a, b, -⟩ := exists_unit_orth m m
      exact ⟨u, a, b, by simp [h0]⟩
    · have n0 := norm_ne_zero_iff.2 h0
      refine ⟨‖d‖⁻¹ • d, ?_, by rw [real_inner_smul_left, hd, mul_zero], ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
      · rw [smul_smul, mul_inv_cancel₀ n0, one_smul]
  obtain ⟨v, hv, hvm, hvu⟩ := exists_unit_orth m u
  exact ⟨u, v, ⟨inner_self_one hm, inner_self_one hu, inner_self_one hv,
    (real_inner_comm _ _).trans hum, (real_inner_comm _ _).trans hvm,
    (real_inner_comm _ _).trans hvu⟩, hdu⟩

/-- The point `p + xu + yv`. -/
noncomputable def emb (p u v : Space) (X : Plane) : Space := p + X 0 • u + X 1 • v

theorem Frame.isometry {m u v : Space} (h : Frame m u v) (p : Space) : Isometry (emb p u v) := by
  refine Isometry.of_dist_eq fun X Y => ?_
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, EuclideanSpace.dist_eq,
    sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq]
  have : emb p u v X - emb p u v Y = (X 0 - Y 0) • u + (X 1 - Y 1) • v := by
    simp only [emb]; module
  rw [this]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h.uu,
    h.vv, h.uv, (real_inner_comm u v).trans h.uv, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring

theorem Frame.range {m u v : Space} (h : Frame m u v) {p : Space} {δ : ℝ} (hp : p ∈ plane m δ) :
    Set.range (emb p u v) = plane m δ := by
  have hp' : ⟪p, m⟫ = δ := hp
  have um := (real_inner_comm m u).trans h.mu
  have vm := (real_inner_comm m v).trans h.mv
  ext X
  constructor
  · rintro ⟨Y, rfl⟩
    change ⟪_, m⟫ = δ
    simp [emb, inner_add_left, real_inner_smul_left, hp', um, vm]
  · intro hX
    have hX' : ⟪X, m⟫ = δ := hX
    refine ⟨!₂[⟪X - p, u⟫, ⟪X - p, v⟫], ?_⟩
    have e := h.expand (X - p)
    rw [inner_sub_left, hX', hp', sub_self, zero_smul, zero_add] at e
    simp only [emb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_assoc, ← e]; abel

/-- Two points `F₁`, `F₂` of a plane with the distance `2c` are the images of `(c, 0)` and `(-c, 0)`
under a map from the coordinate plane onto this plane that keeps distances. -/
theorem exists_coordinates {m F₁ F₂ : Space} {δ c : ℝ} (hm : ‖m‖ = 1) (h₁ : F₁ ∈ plane m δ)
    (h₂ : F₂ ∈ plane m δ) (hc : dist F₁ F₂ = 2 * c) :
    ∃ g : Plane → Space, Isometry g ∧ Set.range g = plane m δ ∧
      g !₂[c, 0] = F₁ ∧ g !₂[-c, 0] = F₂ := by
  have h₁' : ⟪F₁, m⟫ = δ := h₁
  have h₂' : ⟪F₂, m⟫ = δ := h₂
  obtain ⟨u, v, fr, hd⟩ := exists_frame (d := F₁ - F₂) hm (by rw [inner_sub_left, h₁', h₂', sub_self])
  rw [← dist_eq_norm, hc] at hd
  have hp : (1 / 2 : ℝ) • (F₁ + F₂) ∈ plane m δ := by
    change ⟪_, m⟫ = δ
    rw [real_inner_smul_left, inner_add_left, h₁', h₂']; ring
  have e : F₁ = F₂ + (2 * c) • u := by rw [← hd]; abel
  refine ⟨_, fr.isometry _, fr.range hp, ?_, ?_⟩
  · simp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e]; module
  · simp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e]; module

/-- A set of points of a plane that is described by the distances from `F₁` and `F₂` is the image of the
set that is described in the same way in coordinates. -/
theorem image_eq {m F₁ F₂ : Space} {δ c : ℝ} {g : Plane → Space} (hg : Isometry g)
    (hr : Set.range g = plane m δ) (e₁ : g !₂[c, 0] = F₁) (e₂ : g !₂[-c, 0] = F₂)
    {S : Set Space} {T : Set Plane} (R : ℝ → ℝ → Prop)
    (hS : ∀ X ∈ plane m δ, X ∈ S ↔ R (dist X F₁) (dist X F₂))
    (hT : ∀ P, P ∈ T ↔ R (dist P !₂[c, 0]) (dist P !₂[-c, 0])) :
    g '' T = plane m δ ∩ S := by
  have key (P : Plane) : g P ∈ S ↔ P ∈ T := by
    rw [hS _ (hr ▸ ⟨P, rfl⟩), hT, ← e₁, ← e₂, hg.dist_eq, hg.dist_eq]
  ext X
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨hr ▸ ⟨P, rfl⟩, (key P).2 hP⟩
  · rintro ⟨hX, hXS⟩
    obtain ⟨P, rfl⟩ := hr ▸ hX
    exact ⟨P, (key P).1 hXS, rfl⟩

/-- A sphere that has exactly one point in common with a plane: the distance of the centre from the plane is
the radius. -/
theorem touch_plane {m c : Space} {δ r : ℝ} (hm : ‖m‖ = 1) (h : ∃ F, sphere c r ∩ plane m δ = {F}) :
    |⟪c, m⟫ - δ| = r := by
  obtain ⟨F, hF⟩ := h
  have hFm : F ∈ sphere c r ∩ plane m δ := by rw [hF]; rfl
  obtain ⟨hS, hE⟩ := hFm
  have hE' : ⟪F, m⟫ = δ := hE
  have r0 : 0 ≤ r := (mem_sphere.1 hS) ▸ dist_nonneg
  -- The point `F'` opposite to `F` in the plane is also a common point.
  let F' : Space := (2 : ℝ) • (c - (⟪c, m⟫ - δ) • m) - F
  have hF' : F' ∈ sphere c r ∩ plane m δ := by
    constructor
    · rw [mem_sphere, dist_eq_norm] at hS ⊢
      rw [← hS, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have e : F' - c = -(F - c) - (2 * (⟪c, m⟫ - δ)) • m := by simp only [F']; module
      rw [e, norm_sub_sq_real, norm_neg, inner_neg_left, real_inner_smul_right, inner_sub_left, hE',
        norm_smul, hm, mul_one, norm_eq_abs, sq_abs]
      ring
    · change ⟪F', m⟫ = δ
      simp only [F', inner_sub_left, real_inner_smul_left, inner_self_one hm, hE']; ring
  have e : F' = F := by rw [hF] at hF'; exact hF'
  have hFe : F - c = (-(⟪c, m⟫ - δ)) • m := by
    have : (2 : ℝ) • (F - c) = (2 : ℝ) • ((-(⟪c, m⟫ - δ)) • m) := by
      nth_rewrite 1 [two_smul]
      nth_rewrite 1 [← e]
      simp only [F']; module
    exact smul_right_injective _ (two_ne_zero) this
  rw [mem_sphere, dist_eq_norm, hFe, norm_smul, hm, mul_one, norm_neg, norm_eq_abs] at hS
  exact hS

end Arche.Lessons.Next.N10Table.SharedA
