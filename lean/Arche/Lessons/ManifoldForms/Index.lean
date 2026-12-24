import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Geometry.Manifold.Instances.Real
import Arche.Lessons.ManifoldForms.Morse
import Arche.Lessons.ManifoldForms.Lower

/-! Nondegenerate critical points, their index and the coordinates of Morse's lemma around them. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace Arche.Lessons.ManifoldForms.Index
open Arche.Lessons.Manifolds.ChartFields Descend Lower Morse

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (V m) M] [IsManifold (𝓡 m) ∞ M]
  [IsManifold (𝓡 m) 1 M] [T2Space M] [SecondCountableTopology M]

/-- The matrix of the second derivatives of `f` in the chart `φ` at `p`. -/
def hess (f : M → ℝ) (φ : Chart (𝓡 m) M (V m)) (p : M) : Matrix (Fin m) (Fin m) ℝ :=
  .of fun i j => fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ p) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- `p` is a nondegenerate critical point with the index `k`: in a chart around it the matrix of the
second derivatives is invertible and has `k` negative eigenvalues, counted with multiplicity. -/
def Nondeg (f : M → ℝ) (p : M) (k : ℕ) : Prop :=
  Crit (𝓡 m) f p ∧ ∃ φ : Chart (𝓡 m) M (V m), p ∈ φ.source ∧ (hess f φ p).det ≠ 0 ∧
    Multiset.card ((hess f φ p).charpoly.roots.filter (· < 0)) = k

/-- The operator of a symmetric form, diagonalised. -/
lemma diagonal {B : V m →L[ℝ] V m →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, A i j = B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (hd : A.det ≠ 0)
    {k : ℕ} (hk : Multiset.card (A.charpoly.roots.filter (· < 0)) = k) :
    IsUnit (op B) ∧ ∃ l, k + l = m ∧ ∃ L : V m ≃L[ℝ] P k l,
        ∀ z, (1 / 2) * ⟪op B z, z⟫ = -‖(L z).1‖ ^ 2 + ‖(L z).2‖ ^ 2 := by
  classical
  let T : V m →ₗ[ℝ] V m := (op B).toLinearMap
  have hT : T.IsSymmetric := fun u v => by
    change ⟪op B u, v⟫ = ⟪u, op B v⟫
    rw [op_inner, real_inner_comm, op_inner, hB]
  let b0 := (EuclideanSpace.basisFun (Fin m) ℝ)
  have mT : LinearMap.toMatrix b0.toBasis b0.toBasis T = A := by
    ext i j
    rw [LinearMap.toMatrix_apply, hA]
    change (op B (b0.toBasis j)) i = _
    have h1 : (op B (EuclideanSpace.single j 1)) i = ⟪op B (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫ := by
      simp [EuclideanSpace.inner_single_right]
    have h2 : b0.toBasis j = EuclideanSpace.single j 1 := by simp [b0]
    rw [h2, h1, op_inner, hB]
  have dT : LinearMap.det T = A.det := by rw [← mT, LinearMap.det_toMatrix]
  have cT : T.charpoly = A.charpoly := by rw [← mT, LinearMap.charpoly_toMatrix]
  have unit : IsUnit (op B) := by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact (LinearMap.equivOfDetNeZero T (by rw [dT]; exact hd)).bijective
  refine ⟨unit, ?_⟩
  have fr : Module.finrank ℝ (V m) = m := finrank_euclideanSpace_fin
  let lam := hT.eigenvalues fr
  let b := hT.eigenvectorBasis fr
  have ln0 (i) : lam i ≠ 0 := by
    intro h
    have h1 := hT.apply_eigenvectorBasis fr i
    rw [show hT.eigenvalues fr i = 0 from h] at h1
    have h2 : T (b i) = 0 := h1.trans (zero_smul ℝ _)
    have h3 : b i = 0 := (LinearMap.equivOfDetNeZero T (by rw [dT]; exact hd)).injective (h2.trans (map_zero T).symm)
    have := b.orthonormal.1 i
    rw [h3, norm_zero] at this; exact zero_ne_one this
  have card : Fintype.card {i // lam i < 0} = k := by
    rw [← hk, ← cT, hT.roots_charpoly_eq_eigenvalues fr, Multiset.filter_map, Multiset.card_map,
      Fintype.card_subtype]
    rfl
  let e1 := Fintype.equivFinOfCardEq card
  let l := Fintype.card {i // ¬ lam i < 0}
  let e2 := Fintype.equivFin {i // ¬ lam i < 0}
  have kl : k + l = m := by
    have := Fintype.card_subtype_compl (fun i => lam i < 0)
    have h2 := Fintype.card_subtype_le (fun i => lam i < 0)
    rw [Fintype.card_fin] at this h2
    omega
  let Λ : V m →ₗ[ℝ] P k l :=
    { toFun := fun z => (WithLp.toLp 2 fun i => √(-lam (e1.symm i) / 2) * b.repr z (e1.symm i),
        WithLp.toLp 2 fun i => √(lam (e2.symm i) / 2) * b.repr z (e2.symm i))
      map_add' := fun u v => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> simp [mul_add]
      map_smul' := fun c v => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> simp <;> ring }
  have val (z) : (1 / 2) * ⟪op B z, z⟫ = -‖(Λ z).1‖ ^ 2 + ‖(Λ z).2‖ ^ 2 := by
    have s0 : ⟪op B z, z⟫ = ∑ i, lam i * b.repr z i ^ 2 := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hT.eigenvectorBasis_apply_self_apply fr z i
      change ⟪b.repr (T z) i, b.repr z i⟫ = _
      rw [this]; simp; ring
    have s1 : ‖(Λ z).1‖ ^ 2 = ∑ i : {i // lam i < 0}, (-lam i / 2) * b.repr z i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← e1.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖√_ * _‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by linarith [(e1.symm i).2])]
    have s2 : ‖(Λ z).2‖ ^ 2 = ∑ i : {i // ¬ lam i < 0}, (lam i / 2) * b.repr z i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← e2.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖√_ * _‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by linarith [not_lt.1 (e2.symm i).2])]
    rw [s0, s1, s2, ← Fintype.sum_subtype_add_sum_subtype (fun i => lam i < 0), mul_add, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
  have inj : Injective Λ := by
    refine (injective_iff_map_eq_zero Λ).2 fun z hz => ?_
    refine b.repr.injective (PiLp.ext fun i => ?_)
    rw [map_zero]
    by_cases hi : lam i < 0
    · have := congrArg (fun w : P k l => w.1 (e1 ⟨i, hi⟩)) hz
      change √(-lam (e1.symm (e1 ⟨i, hi⟩)) / 2) * b.repr z (e1.symm (e1 ⟨i, hi⟩)) = 0 at this
      rw [e1.symm_apply_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (Real.sqrt_pos.2 (by simp only; linarith)).ne'
    · have := congrArg (fun w : P k l => w.2 (e2 ⟨i, hi⟩)) hz
      change √(lam (e2.symm (e2 ⟨i, hi⟩)) / 2) * b.repr z (e2.symm (e2 ⟨i, hi⟩)) = 0 at this
      rw [e2.symm_apply_apply] at this
      have h3 := lt_of_le_of_ne (not_lt.1 hi) (Ne.symm (ln0 i))
      exact (mul_eq_zero.1 this).resolve_left (Real.sqrt_pos.2 (by simp only; linarith)).ne'
  refine ⟨l, kl, (LinearEquiv.ofInjectiveOfFinrankEq Λ inj (by simp [kl])).toContinuousLinearEquiv, val⟩

/-- Morse's lemma around a nondegenerate critical point. -/
theorem exists_form {f : M → ℝ} (hf : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ f) {p : M} {k : ℕ} (hp : Nondeg (m := m) f p k) :
    ∃ l, k + l = m ∧ Nonempty (Form (𝓡 m) f (f p) p k l) := by
  obtain ⟨hc, φ, pφ, hd, hk⟩ := hp
  have ut := mem_target φ pφ
  set u := φ p with hu
  have gs : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn φ.contMDiffOn_invFun)
  -- the function in the chart, moved to the origin and cut off
  let g0 (x : V m) : ℝ := f (φ.symm (u + x))
  let O : Set (V m) := (fun x => u + x) ⁻¹' φ.target
  have oO : IsOpen O := φ.open_target.preimage (by fun_prop)
  have g0s : ContDiffOn ℝ ∞ g0 O := gs.comp (g := f ∘ φ.symm) (f := fun x => u + x) (by fun_prop) fun x hx => hx
  have O0 : (0 : V m) ∈ O := by change u + 0 ∈ φ.target; rw [add_zero]; exact ut
  obtain ⟨r, r0, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (oO.mem_nhds O0)
  let β : ContDiffBump (0 : V m) := ⟨r / 2, r, by linarith, by linarith⟩
  let g (x : V m) : ℝ := β x * g0 x
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ O
    · exact (β.contDiff.contDiffAt).mul (g0s.contDiffAt (oO.mem_nhds hx))
    · have h1 : x ∉ tsupport β := fun h => hx (hr (by rwa [β.tsupport_eq] at h))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with y hy
      change β y * _ = 0; rw [hy]; exact zero_mul _
  have near : ∀ x ∈ Metric.ball (0 : V m) (r / 2), g x = g0 x := fun x hx => by
    change β x * _ = _
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]
  have near' : g =ᶠ[𝓝 0] g0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : V m) (half_pos r0)] with x hx using near x hx
  have shift (h : V m → ℝ) : fderiv ℝ (fun x => h (u + x)) = fun x => fderiv ℝ h (u + x) :=
    funext fun x => fderiv_comp_add_left u
  have f1 : fderiv ℝ g0 = fun x => fderiv ℝ (f ∘ φ.symm) (u + x) := shift (f ∘ φ.symm)
  have d1 : fderiv ℝ g 0 = 0 := by
    rw [near'.fderiv_eq, f1]
    change fderiv ℝ (f ∘ φ.symm) (u + 0) = 0
    rw [add_zero]
    ext v
    rw [← df_e hf φ ut, hu, left_inv φ pφ, show df (𝓡 m) f p = 0 from hc]; rfl
  have d2 : fderiv ℝ (fderiv ℝ g) 0 = fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) u := by
    rw [near'.fderiv.fderiv_eq, f1]
    have := fderiv_comp_add_left (𝕜 := ℝ) (f := fderiv ℝ (f ∘ φ.symm)) (x := (0 : V m)) u
    rw [add_zero] at this; exact this
  obtain ⟨un, l, kl, L, hL⟩ := diagonal (B := fderiv ℝ (fderiv ℝ g) 0)
    (fun a b => (hg.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) a b) (A := hess f φ p)
    (fun i j => by rw [d2]; rfl) hd hk
  obtain ⟨U, U1, U2, z, z1, z2, z3, z4⟩ := constant_form hg d1 un
  -- the new coordinates
  let W : Set (V m) := φ.target ∩ (fun y => y - u) ⁻¹' (U ∩ Metric.ball 0 (r / 2))
  have oW : IsOpen W := φ.open_target.inter ((U1.inter Metric.isOpen_ball).preimage (by fun_prop))
  have uW : u ∈ W := ⟨ut, by change u - u ∈ U ∩ Metric.ball 0 (r / 2); rw [sub_self]; exact ⟨U2, Metric.mem_ball_self (half_pos r0)⟩⟩
  let ζ (y : V m) : P k l := L (z (y - u))
  have sζ : ContDiffOn ℝ ∞ ζ W := L.contDiff.comp_contDiffOn (z1.comp (by fun_prop) fun y hy => hy.2.1)
  have dζ : HasFDerivAt ζ (L : V m →L[ℝ] P k l) u := by
    have h1 : HasFDerivAt (fun y : V m => y - u) (.id ℝ (V m)) u := (hasFDerivAt_id u).sub_const u
    have h2 := HasFDerivAt.comp (g := z) (f := fun y : V m => y - u) u (by rw [sub_self]; exact z3 : HasFDerivAt z (.id ℝ (V m)) (u - u)) h1
    exact L.hasFDerivAt.comp u h2
  obtain ⟨Θ, t1, t2, t3, t4⟩ := ift oW sζ uW L dζ
  let Ψ : PartialDiffeomorph 𝓘(ℝ, V m) 𝓘(ℝ, P k l) (V m) (P k l) ∞ :=
    { toPartialEquiv := Θ.toPartialEquiv
      open_source := Θ.open_source
      open_target := Θ.open_target
      contMDiffOn_toFun := by
        have : ContDiffOn ℝ ∞ Θ Θ.source := by rw [t3]; exact sζ.mono t2
        exact this.contMDiffOn
      contMDiffOn_invFun := t4.contMDiffOn }
  have Ψv (y) : Ψ y = L (z (y - u)) := congrFun t3 y
  refine ⟨l, kl, ⟨⟨φ.trans Ψ, ⟨pφ, t1⟩, ?_, ?_⟩⟩⟩
  · change Ψ (φ p) = 0
    rw [Ψv, ← hu, sub_self, z2, map_zero]
  · rintro q ⟨q1, q2⟩
    have q3 := t2 q2
    change f q = f p - ‖(Ψ (φ q)).1‖ ^ 2 + ‖(Ψ (φ q)).2‖ ^ 2
    have h1 := z4 _ q3.2.1
    rw [near _ q3.2.2, near'.self_of_nhds, hL] at h1
    change f (φ.symm (u + (φ q - u))) = f (φ.symm (u + 0)) + _ at h1
    rw [add_sub_cancel, add_zero, left_inv φ q1, hu, left_inv φ pφ] at h1
    have h2 : f q = f p + (-‖(L (z (φ q - φ p))).1‖ ^ 2 + ‖(L (z (φ q - φ p))).2‖ ^ 2) := h1
    rw [Ψv, hu]
    exact h2.trans (by ring)

end Arche.Lessons.ManifoldForms.Index
