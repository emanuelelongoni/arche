import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-! # Surfaces in space

The definitions of `geo.surfaces.patch`: a patch `X` on an open set `U` of the parameter plane,
its unit normal, its two fundamental forms and its tangent plane, with the facts about them that
hold for every patch. All functions of a point have the point as last argument. -/

noncomputable section
open Topology Filter
open scoped RealInnerProductSpace
namespace Arche.Lessons.Surfaces.Patch

abbrev W := EuclideanSpace ℝ (Fin 3)
abbrev Q := ℝ × ℝ

/-- The derivative of `f` at `p` in the direction `v`. -/
def part {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (v : Q) (f : Q → B) (p : Q) : B :=
  fderiv ℝ f p v

/-- The partial derivatives in `u` and in `v`. -/
abbrev du {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Q → B) : Q → B := part (1,0) f
abbrev dv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Q → B) : Q → B := part (0,1) f

abbrev Xu (X : Q → W) : Q → W := du X
abbrev Xv (X : Q → W) : Q → W := dv X

/-- geo.surfaces.patch: three continuous derivatives, and independent partial derivatives. -/
structure IsPatch (U : Set Q) (X : Q → W) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ 3 X U
  regular : ∀ p ∈ U, LinearIndependent ℝ ![Xu X p, Xv X p]

/-- The cross product of `ℝ³`. -/
def cross (a b : W) : W := WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

/-- The unit normal. -/
def N (X : Q → W) (p : Q) : W := ‖cross (Xu X p) (Xv X p)‖⁻¹ • cross (Xu X p) (Xv X p)

/-- The first fundamental form. -/
def E (X : Q → W) (p : Q) : ℝ := ⟪Xu X p,Xu X p⟫
def F (X : Q → W) (p : Q) : ℝ := ⟪Xu X p,Xv X p⟫
def G (X : Q → W) (p : Q) : ℝ := ⟪Xv X p,Xv X p⟫

/-- The second fundamental form. `X_uv` is the derivative of `X_u` in `v`. -/
def L (X : Q → W) (p : Q) : ℝ := ⟪du (Xu X) p,N X p⟫
def M (X : Q → W) (p : Q) : ℝ := ⟪dv (Xu X) p,N X p⟫
def P (X : Q → W) (p : Q) : ℝ := ⟪dv (Xv X) p,N X p⟫

/-- The tangent plane. -/
def tangent (X : Q → W) (p : Q) : Submodule ℝ W := Submodule.span ℝ {Xu X p,Xv X p}

lemma part_comb {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Q → B) (p w : Q) :
    fderiv ℝ f p w = w.1 • du f p + w.2 • dv f p := by
  have h : w = w.1 • ((1,0) : Q) + w.2 • ((0,1) : Q) := by ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  rfl

lemma part_smooth {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : Q → B} {p : Q}
    {m n : WithTop ℕ∞} (h : ContDiffAt ℝ n f p) (hm : m + 1 ≤ n) (v : Q) :
    ContDiffAt ℝ m (part v f) p :=
  (h.fderiv_right hm).clm_apply contDiffAt_const

/-- Second partial derivatives commute. -/
lemma part_comm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : Q → B} {p : Q}
    (h : ContDiffAt ℝ 2 f p) (v w : Q) : part v (part w f) p = part w (part v f) p := by
  have d : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e (v w : Q) : part v (part w f) p = fderiv ℝ (fderiv ℝ f) p v w := by
    unfold part
    rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv]
    simp
  rw [e,e]
  exact h.isSymmSndFDerivAt (by simp) _ _

lemma inner_cross_left (a b : W) : ⟪a,cross a b⟫ = 0 := by
  simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma inner_cross_right (a b : W) : ⟪b,cross a b⟫ = 0 := by
  simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma norm_cross_sq (a b : W) : ‖cross a b‖^2 = ⟪a,a⟫ * ⟪b,b⟫ - ⟪a,b⟫^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross, crossProduct]
  ring

lemma cross_ne_zero {a b : W} (h : LinearIndependent ℝ ![a,b]) : cross a b ≠ 0 := by
  have k : LinearIndependent ℝ ![a.ofLp,b.ofLp] := by
    have := h.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    ext i
    fin_cases i <;> rfl
  intro z
  exact crossProduct_ne_zero_iff_linearIndependent.mpr k (congrArg WithLp.ofLp z)

lemma cross_smooth {f g : Q → W} {p : Q} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f p)
    (hg : ContDiffAt ℝ n g p) : ContDiffAt ℝ n (fun q => cross (f q) (g q)) p := by
  rw [contDiffAt_piLp] at *
  intro i
  fin_cases i <;> simp only [cross, cross_apply]
  · exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
  · exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
  · exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

namespace IsPatch
variable {U : Set Q} {X : Q → W} (h : IsPatch U X) {p : Q} (hp : p ∈ U)
include h hp

lemma near : ∀ᶠ q in 𝓝 p, q ∈ U := h.isOpen.mem_nhds hp
lemma at_point : ContDiffAt ℝ 3 X p := h.smooth.contDiffAt (h.isOpen.mem_nhds hp)
lemma smooth_part (v : Q) : ContDiffAt ℝ 2 (part v X) p :=
  part_smooth (h.at_point hp) (by norm_num) v
lemma mixed : du (Xv X) p = dv (Xu X) p :=
  part_comm ((h.at_point hp).of_le (by norm_num)) _ _

lemma cross_ne : cross (Xu X p) (Xv X p) ≠ 0 := cross_ne_zero (h.regular p hp)

/-- `EG - F² > 0`. -/
lemma gram_pos : 0 < E X p * G X p - F X p^2 := by
  have := norm_pos_iff.mpr (h.cross_ne hp)
  rw [E,G,F,← norm_cross_sq]
  positivity

lemma E_pos : 0 < E X p := real_inner_self_pos.mpr ((h.regular p hp).ne_zero 0)
lemma G_pos : 0 < G X p := real_inner_self_pos.mpr ((h.regular p hp).ne_zero 1)

lemma normal_unit : ‖N X p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (h.cross_ne hp)

omit h hp in
lemma _root_.Arche.Lessons.Surfaces.Patch.inner_Xu_N (X : Q → W) (p : Q) :
    ⟪Xu X p,N X p⟫ = 0 := by rw [N, real_inner_smul_right, inner_cross_left, mul_zero]
omit h hp in
lemma _root_.Arche.Lessons.Surfaces.Patch.inner_Xv_N (X : Q → W) (p : Q) :
    ⟪Xv X p,N X p⟫ = 0 := by rw [N, real_inner_smul_right, inner_cross_right, mul_zero]

/-- The unit normal is a field with two continuous derivatives. -/
lemma normal_smooth : ContDiffAt ℝ 2 (N X) p := by
  have c := cross_smooth (h.smooth_part hp (1,0)) (h.smooth_part hp (0,1))
  exact ((c.norm ℝ (h.cross_ne hp)).inv (norm_ne_zero_iff.mpr (h.cross_ne hp))).smul c

/-- The basis `X_u, X_v` of the tangent plane. -/
def basis : Module.Basis (Fin 2) ℝ (tangent X p) :=
  (Module.Basis.span (h.regular p hp)).map
    (LinearEquiv.ofEq _ _ (by simp [tangent, Matrix.range_cons, Set.pair_comm]))

@[simp] lemma basis_zero : (h.basis hp 0 : W) = Xu X p := by
  simp [basis, Module.Basis.span_apply]
  rfl
@[simp] lemma basis_one : (h.basis hp 1 : W) = Xv X p := by
  simp [basis, Module.Basis.span_apply]
  rfl

lemma finrank_tangent : Module.finrank ℝ (tangent X p) = 2 := by
  simp [Module.finrank_eq_card_basis (h.basis hp)]

/-- The tangent plane consists of the vectors perpendicular to the unit normal. -/
lemma mem_tangent {w : W} : w ∈ tangent X p ↔ ⟪w,N X p⟫ = 0 := by
  have n0 : N X p ≠ 0 := norm_ne_zero_iff.mp (by simp [h.normal_unit hp])
  have : Fact (Module.finrank ℝ W = 2+1) := ⟨by simp⟩
  have le : tangent X p ≤ (Submodule.span ℝ {N X p})ᗮ := by
    rw [tangent, Submodule.span_le]
    rintro w (rfl | rfl) <;> rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exacts [inner_Xu_N X p, inner_Xv_N X p]
  have eq := Submodule.eq_of_le_of_finrank_eq le (by
    rw [h.finrank_tangent hp, Submodule.finrank_orthogonal_span_singleton (n := 2) n0])
  rw [eq, Submodule.mem_orthogonal_singleton_iff_inner_left]

end IsPatch
end Arche.Lessons.Surfaces.Patch
