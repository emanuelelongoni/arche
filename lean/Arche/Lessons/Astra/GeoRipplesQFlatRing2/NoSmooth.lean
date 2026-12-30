import Arche.Lessons.Surfaces.Compact
import Arche.Lessons.Surfaces.Egregium

namespace Arche.Lessons.Astra.GeoRipplesQFlatRing2.NoSmooth

open Set Filter
open scoped RealInnerProductSpace
open Arche.Lessons.Surfaces
open Arche.Lessons.Surfaces.Patch

noncomputable section

def integerVector (u v : ℤ) : Q := ((u : ℝ), (v : ℝ))

def Periodic (X : Q → W) : Prop :=
  ∀ x u v, X (x + integerVector u v) = X x

def NoCross (X : Q → W) : Prop :=
  ∀ x y, X x = X y → ∃ u v : ℤ, x - y = integerVector u v

def Flat (X : Q → W) : Prop :=
  ∀ x, E X x = 1 ∧ F X x = 0 ∧ G X x = 1

lemma compact_image {X : Q → W} (h : Continuous X) (periodic : Periodic X) :
    IsCompact (range X) := by
  let S : Set Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have eq : X '' S = range X := by
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨x, rfl⟩
    let y : Q := (Int.fract x.1, Int.fract x.2)
    have hy : y ∈ S := ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
    refine ⟨y, hy, ?_⟩
    have e : y + integerVector ⌊x.1⌋ ⌊x.2⌋ = x := by
      exact Prod.ext (Int.fract_add_floor x.1) (Int.fract_add_floor x.2)
    rw [← e, periodic]
  rw [← eq]
  exact hc.image h

def recenter (X : Q → W) (x : Q) : Q → W := fun y => X (x + y)

lemma recenter_smooth {X : Q → W} (h : ContDiff ℝ 3 X) (x : Q) :
    ContDiff ℝ 3 (recenter X x) := h.comp (contDiff_const.add contDiff_id)

lemma recenter_deriv {X : Q → W} (h : ContDiff ℝ 3 X) (x y : Q) :
    fderiv ℝ (recenter X x) y = fderiv ℝ X (x + y) := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) y).const_add x
  have hx := (h.differentiable (by norm_num) (x + y)).hasFDerivAt
  unfold recenter
  simpa [Function.comp_def] using (hx.comp y ht).fderiv

lemma recenter_flat {X : Q → W} (h : ContDiff ℝ 3 X) (hf : Flat X) (x : Q) :
    Flat (recenter X x) := by
  intro y
  simpa only [E, F, G, part, recenter_deriv h] using hf (x + y)

lemma is_patch {Y : Q → W} (h : ContDiff ℝ 3 Y) (flat : Flat Y) : IsPatch univ Y := by
  refine ⟨isOpen_univ, h.contDiffOn, fun p _ => ?_⟩
  have hp := flat p
  apply Orthonormal.linearIndependent (𝕜 := ℝ)
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact hp.1
  · exact hp.2.1
  · exact (real_inner_comm _ _).trans hp.2.1
  · exact hp.2.2

def axis (i : Fin 2) : Q := Module.Basis.finTwoProd ℝ i

@[simp] lemma axis_zero : axis 0 = (1, 0) := by simp [axis]
@[simp] lemma axis_one : axis 1 = (0, 1) := by simp [axis]

variable {Y : Q → W} (patch : IsPatch univ Y)

def tangent_equiv : tangent Y 0 ≃ₗ[ℝ] Compact.T (N Y 0) :=
  LinearEquiv.ofEq _ _ (by
    ext w
    rw [patch.mem_tangent (mem_univ 0), LinearMap.mem_ker]
    change ⟪w, N Y 0⟫ = 0 ↔ ⟪N Y 0, w⟫ = 0
    rw [real_inner_comm])

def tangent_frame : Q ≃ₗ[ℝ] Compact.T (N Y 0) :=
  ((Module.Basis.finTwoProd ℝ).equiv (patch.basis (mem_univ 0)) (Equiv.refl _)).trans
    (tangent_equiv patch)

lemma frame_axis (i : Fin 2) :
    tangent_frame patch (axis i) = tangent_equiv patch (patch.basis (mem_univ 0) i) := by
  simp [tangent_frame, axis]

lemma frame_deriv (w : Q) : (tangent_frame patch w : W) = fderiv ℝ Y 0 w := by
  have e : w = w.1 • axis 0 + w.2 • axis 1 := by ext <;> simp
  conv_lhs => rw [e, map_add, map_smul, map_smul, frame_axis, frame_axis]
  rw [part_comb]
  change w.1 • (patch.basis (mem_univ 0) 0 : W) +
    w.2 • (patch.basis (mem_univ 0) 1 : W) = _
  rw [patch.basis_zero (mem_univ 0), patch.basis_one (mem_univ 0)]

def compact_patch {A : Set W} {p : W} (h : Y 0 = p) (inside : ∀ t, Y t ∈ A) :
    Compact.Patch A p where
  X := Y
  point := h
  inside := Eventually.of_forall inside
  smooth := (patch.at_point (mem_univ 0)).of_le (by norm_num)
  n := N Y 0
  unit := patch.normal_unit (mem_univ 0)
  frame := tangent_frame patch
  tangent := frame_deriv patch

include patch in
lemma hessian_part (v w : Q) :
    fderiv ℝ (fderiv ℝ Y) 0 v w = part v (part w Y) 0 := by
  have d := ((patch.at_point (mem_univ 0)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero
  unfold part
  rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const w 0)).fderiv]
  simp

lemma curvature_zero (flat : Flat Y) {A : Set W} {p : W} (h : Y 0 = p) (inside : ∀ t, Y t ∈ A) :
    (compact_patch patch h inside).K = 0 := by
  let s := compact_patch patch h inside
  let b : Module.Basis (Fin 2) ℝ (Compact.T s.n) :=
    (patch.basis (mem_univ 0)).map (tangent_equiv patch)
  have bf (i : Fin 2) : b i = s.frame (axis i) := by
    change (tangent_equiv patch) (patch.basis (mem_univ 0) i) = tangent_frame patch (axis i)
    exact (frame_axis patch i).symm
  have back (i : Fin 2) : s.back (b i) = axis i := by
    rw [bf]
    exact s.frame.symm_apply_apply _
  have gram (i j : Fin 2) : ⟪b i, b j⟫ = if i = j then 1 else 0 := by
    have hp := flat 0
    have v (k : Fin 2) : (b k : W) = fderiv ℝ Y 0 (axis k) :=
      congrArg Subtype.val (bf k) |>.trans (frame_deriv patch _)
    rw [Submodule.coe_inner, v, v]
    fin_cases i <;> fin_cases j
    · simpa [E, part] using hp.1
    · simpa [F, part] using hp.2.1
    · rw [real_inner_comm]
      simpa [F, part] using hp.2.1
    · simpa [G, part] using hp.2.2
  have coord (i j : Fin 2) :
      LinearMap.toMatrix b b s.shape i j = ⟪N Y 0, part (axis j) (part (axis i) Y) 0⟫ := by
    have e : ⟪s.shape (b j), b i⟫ = LinearMap.toMatrix b b s.shape i j := by
      have h := Curvature.coordinate b s.shape i j
      simp only [gram] at h
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl <;> simpa using h
    calc
      _ = ⟪s.shape (b j), b i⟫ := e.symm
      _ = _ := by
        rw [s.shapeForm, back, back]
        exact congrArg (inner ℝ (N Y 0)) (hessian_part patch _ _)
  have e := (Egregium.egregium patch).1 0 (mem_univ 0)
  have fE : E Y = fun _ => 1 := funext fun x => (flat x).1
  have fF : F Y = fun _ => 0 := funext fun x => (flat x).2.1
  have fG : G Y = fun _ => 1 := funext fun x => (flat x).2.2
  have zero : Curvature.K Y 0 = 0 := by
    rw [e, fE, fF, fG]
    have constDeriv (v : Q) (c : ℝ) : part v (fun _ : Q => c) = fun _ => 0 := by
      funext q
      simp [part]
    simp only [Egregium.jet, constDeriv]
    norm_num [Egregium.Jet.curvature, Egregium.Jet.pair]
  have formula := (Curvature.formulas patch (mem_univ 0)).1
  rw [zero, (flat 0).1, (flat 0).2.1, (flat 0).2.2] at formula
  have hu := patch.mixed (mem_univ 0)
  change s.K = 0
  rw [Compact.Patch.K, ← LinearMap.det_toMatrix b, Matrix.det_fin_two, coord, coord, coord, coord]
  simp only [axis_zero, axis_one, hu]
  have u : ⟪N Y 0, du (Xu Y) 0⟫ = L Y 0 := real_inner_comm _ _
  have v : ⟪N Y 0, dv (Xv Y) 0⟫ = P Y 0 := real_inner_comm _ _
  have m : ⟪N Y 0, dv (Xu Y) 0⟫ = M Y 0 := real_inner_comm _ _
  simp only [u, v, m]
  simpa [pow_two] using formula.symm

/-- geo.ripples.no-smooth.proof. Positive curvature on the compact image contradicts flatness. -/
theorem certificate (X : Q → W) (smooth : ContDiff ℝ 3 X)
    (periodic : Periodic X) (_embedded : NoCross X) : ¬ Flat X := by
  intro hflat
  let A := range X
  have hc : IsCompact A := compact_image smooth.continuous periodic
  have hn : A.Nonempty := ⟨X 0, mem_range_self 0⟩
  let chart (p : W) (hp : p ∈ A) : Compact.Patch A p :=
    let x := Classical.choose hp
    let Y := recenter X x
    let hy := is_patch (recenter_smooth smooth x) (recenter_flat smooth hflat x)
    compact_patch hy (by simpa [Y, recenter] using Classical.choose_spec hp)
      (fun t => ⟨x + t, rfl⟩)
  obtain ⟨p, hp, positive, _⟩ := Compact.farthest A hc hn chart
  have hzero : (chart p hp).K = 0 := by
    dsimp only [chart]
    apply curvature_zero
    exact recenter_flat smooth hflat _
  exact positive.ne' hzero

end
end Arche.Lessons.Astra.GeoRipplesQFlatRing2.NoSmooth
