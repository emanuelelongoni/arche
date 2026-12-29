import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Nodes
import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Polynomial
open Nodes Shared Set Filter MeasureTheory Arche.Lessons.Astra.AnaPiecesComputation1.Shared
  Arche.Lessons.GeoPlane.Shared Arche.Lessons.GeoPlane.Lipschitz
open scoped Topology RealInnerProductSpace
noncomputable section

def funP (p : Poly) (x : P) := ev p (x 0,x 1)

lemma smooth (p : Poly) : ContDiff ℝ 1 (funP p) := by
  induction p with
  | nil => exact contDiff_const (c := (0:ℝ))
  | cons t p ih =>
    change ContDiff ℝ 1 (fun x : P =>
      (t.1 : ℝ) * (2*x 0-1)^t.2.1 * (2*x 1-1)^t.2.2 + funP p x)
    exact ContDiff.add (by fun_prop) ih

lemma grad (p : Poly) (x : P) :
    gradient (funP p) x = !₂[funP (dx p) x, funP (dy p) x] := by
  have d (i : Fin 2) : HasFDerivAt (fun y : P => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : P →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : P →L[ℝ] ℝ).hasFDerivAt
  refine ext_inner_left ℝ fun v => ?_
  rw [real_inner_comm]
  refine (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).trans ?_
  induction p with
  | nil =>
    rw [show funP [] = fun _ => 0 by rfl, fderiv_const_apply]
    simp [dx, dy, funP, ev, PiLp.inner_apply, Fin.sum_univ_two]
  | cons t p ih =>
    obtain ⟨a,i,j⟩ := t
    have h := (((((d 0).const_mul 2).sub_const 1).pow i).const_mul (a : ℝ)).mul
      ((((d 1).const_mul 2).sub_const 1).pow j)
    have H : HasFDerivAt (funP ((a,i,j)::p)) _ x :=
      h.add (((smooth p).differentiable (by simp) x).hasFDerivAt)
    rw [H.fderiv]
    simp [ih]
    simp [dx, dy, funP, ev, PiLp.inner_apply, Fin.sum_univ_two]
    ring

theorem rep (o : IsOpen square) (b : Bornology.IsBounded square)
    (p : Poly) (hp : zeroTrace p) : Rep square (funP p) (gradient (funP p)) := by
  have zero (x : P) (hx : x ∈ frontier square) : funP p x = 0 := by
    have cl (i : Fin 2) (h : ∀ y ∈ square, y i ∈ Ioo (0:ℝ) 1) : x i ∈ Icc (0:ℝ) 1 :=
      closure_minimal (s := square) (t := (fun y : P => y i) ⁻¹' Icc (0:ℝ) 1)
        (fun y hy => Ioo_subset_Icc_self (h y hy)) (isClosed_Icc.preimage (by fun_prop)) hx.1
    have a := cl 0 (fun _ hy => hy.1)
    have d := cl 1 (fun _ hy => hy.2)
    apply hp
    dsimp
    by_contra! e
    apply hx.2
    rw [o.interior_eq]
    exact ⟨⟨a.1.lt_of_ne e.1.symm, a.2.lt_of_ne e.2.1⟩,
      ⟨d.1.lt_of_ne e.2.2.1.symm, d.2.lt_of_ne e.2.2.2⟩⟩
  obtain ⟨K,hK⟩ := (smooth p).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    b.isCompact_closure
  have cross (x y : P) (hx : x ∈ square) (hy : y ∉ square) :
      dist (funP p x) 0 ≤ (K:ℝ) * dist x y := by
    obtain ⟨z,hz,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
      (fun e => hy (e.symm ▸ mem_univ y))
    have k := hK.dist_le_mul x (subset_closure hx) z hz.1
    rw [zero z hz, ← he] at k
    exact k.trans (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem
      (show y ∈ squareᶜ from hy)) K.coe_nonneg)
  let f := square.indicator (funP p)
  have lip : LipschitzWith K f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    unfold f
    by_cases hx : x ∈ square <;> by_cases hy : y ∈ square
    · simpa [hx,hy] using hK.dist_le_mul x (subset_closure hx) y (subset_closure hy)
    · simpa [hx,hy] using cross x y hx hy
    · rw [dist_comm, dist_comm x y]
      simpa [hx,hy] using cross y x hy hx
    · simp [hx,hy, mul_nonneg, dist_nonneg]
  obtain ⟨q,hq,a,d⟩ := lipschitz_rep b o lip (fun _ hx => indicator_of_notMem hx _)
  have eq (x : P) (hx : x ∈ square) : f =ᶠ[𝓝 x] funP p := by
    filter_upwards [o.mem_nhds hx] with y hy using indicator_of_mem hy _
  refine ⟨q,hq,a.trans ?_, d.trans ?_⟩
  · filter_upwards [ae_restrict_mem o.measurableSet] with x hx using (eq x hx).eq_of_nhds
  · filter_upwards [ae_restrict_mem o.measurableSet] with x hx using (eq x hx).gradient_eq
end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Polynomial
