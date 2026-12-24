import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic
import Arche.Lessons.HyperbolicDynamics.Splitting
import Arche.Lessons.HyperbolicDynamics.Global
import Arche.Lessons.HyperbolicDynamics.Toral

namespace Arche.Lessons.HyperbolicDynamics.Structural
open Function Filter Topology Set Matrix
open Toral Splitting
noncomputable section

variable {n : ℕ}

lemma pr_quotient : IsOpenQuotientMap (pr : V n → T n) :=
  IsOpenQuotientMap.piMap (f := fun (_ : Fin n) (x : ℝ) => (x : UnitAddCircle))
    fun _ => QuotientAddGroup.isOpenQuotientMap_mk

/-- A continuous map of `ℝⁿ` that respects the classes modulo `ℤⁿ` induces a continuous map of the
torus. -/
lemma induce (K : V n → V n) (hK : Continuous K)
    (eq : ∀ x (m : Fin n → ℤ), ∃ m' : Fin n → ℤ, K (x + ι m) = K x + ι m') :
    ∃ k : T n → T n, Continuous k ∧ ∀ x, k (pr x) = pr (K x) := by
  let k (t : T n) : T n := pr (K (surjInv pr_surjective t))
  have hk (x : V n) : k (pr x) = pr (K x) := by
    obtain ⟨m,hm⟩ := pr_eq_iff.mp (surjInv_eq pr_surjective (pr x))
    obtain ⟨m',hm'⟩ := eq x m
    exact pr_eq_iff.mpr ⟨m', by rw [hm, hm']⟩
  refine ⟨k, ?_, hk⟩
  rw [pr_quotient.isQuotientMap.continuous_iff, show k ∘ pr = pr ∘ K from funext hk]
  exact pr_continuous.comp hK

lemma pr_dist (x v : V n) : dist (pr (x+v)) (pr x) ≤ ‖v‖ := by
  rw [dist_pi_le_iff (norm_nonneg _)]
  intro i
  rw [dist_eq_norm]
  change ‖((x i + v i : ℝ) : UnitAddCircle) - (x i : ℝ)‖ ≤ _
  rw [← AddCircle.coe_sub, add_sub_cancel_left]
  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1:ℝ)) (m := v i)).trans
    (norm_le_pi_norm v i)

/-- The bijection `m ↦ A m` of `ℤⁿ`. -/
def zmap (A : Matrix (Fin n) (Fin n) ℤ) (hd : A.det = 1 ∨ A.det = -1) :
    (Fin n → ℤ) ≃ (Fin n → ℤ) where
  toFun m := A *ᵥ m
  invFun m := A⁻¹ *ᵥ m
  left_inv m := by
    change A⁻¹ *ᵥ (A *ᵥ m) = m
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (Int.isUnit_iff.mpr hd), one_mulVec]
  right_inv m := by
    change A *ᵥ (A⁻¹ *ᵥ m) = m
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Int.isUnit_iff.mpr hd), one_mulVec]

/-- Steps 1 and 2 in `ℝⁿ`: the change of coordinates `H = id + U` commutes with the translations by
integral vectors. The space `F` is a copy of `ℝⁿ` whose norm is the adapted norm. -/
lemma lifted {A : Matrix (Fin n) (Fin n) ℤ} {hd : A.det = 1 ∨ A.det = -1}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (e : V n ≃L[ℝ] F)
    {lam ε : ℝ} (h : Adapted ((e.symm.trans (lin A hd)).trans e) lam) (he : 0 < ε)
    (h1 : lam + ε < 1) (h2 : ε * ‖(((e.symm.trans (lin A hd)).trans e).symm : F →L[ℝ] F)‖ < 1)
    (φ : V n → V n) (hφ : ContDiff ℝ 1 φ) (per : ∀ x (m : Fin n → ℤ), φ (x + ι m) = φ x)
    (small : ∀ x, ‖e (φ x)‖ ≤ ε) (dsmall : ∀ x v, ‖e (fderiv ℝ φ x v)‖ ≤ ε * ‖e v‖) :
    ∃ (U : V n → V n) (K : V n ≃ₜ V n), (∀ x, K x = x + U x) ∧
      (∀ x, K (lin A hd x + φ x) = lin A hd (K x)) ∧
      (∀ x (m : Fin n → ℤ), K (x + ι m) = K x + ι m) ∧ ∀ x, ‖e (U x)‖ ≤ ε / (1 - lam - ε) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  set AF := (e.symm.trans (lin A hd)).trans e with hAF
  have AFe (x : V n) : AF (e x) = e (lin A hd x) := by simp [hAF]
  let ψ (y : F) : F := e (φ (e.symm y))
  -- Step 1: the mean value inequality
  have lip (x y : F) : ‖ψ x - ψ y‖ ≤ ε * ‖x - y‖ := by
    have der (y : F) : HasFDerivAt ψ
        ((e : V n →L[ℝ] F).comp ((fderiv ℝ φ (e.symm y)).comp (e.symm : F →L[ℝ] V n))) y :=
      (e : V n →L[ℝ] F).hasFDerivAt.comp y
        (((hφ.differentiable (by norm_num)) (e.symm y)).hasFDerivAt.comp y
          (e.symm : F →L[ℝ] V n).hasFDerivAt)
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (der z).hasFDerivWithinAt) (fun z _ => ?_) convex_univ (mem_univ y) (mem_univ x)
    refine ContinuousLinearMap.opNorm_le_bound _ he.le fun v => ?_
    simpa using dsmall (e.symm z) (e.symm v)
  obtain ⟨hf, -, u, ⟨⟨C,hC⟩,hu⟩, -, hh, hb⟩ := Global.global h he h1 h2 ψ (fun _ => 0)
    ⟨ε, fun x => small _⟩ ⟨0, by simp⟩ lip (by simp; intro x y; positivity)
  have ub (x : F) : ‖u x‖ ≤ ε / (1 - lam - ε) := by
    refine (hb x).trans ?_
    have : 0 < 1 - lam - ε := by linarith
    rw [one_div, div_eq_inv_mul]
    gcongr
    exact ciSup_le fun y => by simpa using small (e.symm y)
  -- the equation `u (f x) = A u(x) - φ(x)`
  have eq (x : V n) : u (e (lin A hd x + φ x)) = AF (u (e x)) - e (φ x) := by
    have := congrFun hu (e x)
    simp only [Function.comp_apply, ψ, e.symm_apply_apply, add_zero, map_add] at this
    rw [map_add, ← AFe]
    rw [add_assoc, add_right_inj] at this
    rw [← this]; abel
  -- Step 2: the periodicity
  let fV (x : V n) : V n := lin A hd x + φ x
  have fb : Bijective fV := by
    have : e ∘ fV = (fun x => AF x + ψ x) ∘ e := by
      funext x; simp [fV, ψ, AFe]
    have b : Bijective (e ∘ fV) := by rw [this]; exact hf.bijective.comp e.bijective
    exact (Bijective.of_comp_iff' e.bijective fV).mp b
  have fper (x : V n) (m : Fin n → ℤ) : fV (x + ι m) = fV x + ι (A *ᵥ m) := by
    simp only [fV, per, map_add]
    rw [lin_apply hd (ι m), R_ι]; abel
  have uper (x : V n) (m : Fin n → ℤ) : u (e (x + ι m)) = u (e x) := by
    have := h.bound ((Equiv.ofBijective fV fb).prodCongr (zmap A hd)) (ε := 0) (δ := 0) le_rfl
      (by linarith) (fun i : V n × (Fin n → ℤ) => u (e (i.1 + ι i.2)) - u (e i.1)) (fun _ => 0)
      ⟨C + C, fun i => (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))⟩ (by simp)
      (fun i => by
        change u (e (fV i.1 + ι (A *ᵥ i.2))) - u (e (fV i.1)) = _
        rw [← fper, eq, eq, per, map_sub]; abel) (x,m)
    rw [zero_div] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  let U (x : V n) : V n := e.symm (u (e x))
  let K : V n ≃ₜ V n := (e.toHomeomorph.trans hh.homeomorph).trans e.symm.toHomeomorph
  have hK (x : V n) : K x = x + U x := by
    change e.symm (e x + u (e x)) = _
    rw [map_add, e.symm_apply_apply]
  refine ⟨U, K, hK, fun x => ?_, fun x m => ?_, fun x => ?_⟩
  · rw [hK, hK]
    apply e.injective
    simp only [U, map_add, e.apply_symm_apply]
    have := eq x
    rw [map_add] at this
    rw [this, ← AFe (e.symm (u (e x))), e.apply_symm_apply]; abel
  · rw [hK, hK]
    simp only [U, uper]; abel
  · simpa [U] using ub (e x)

/-- top.hyperbolic-dynamics.structural.proof. For a hyperbolic integral matrix with determinant 1 or
-1 and an adapted norm `N` there is `ε₀ > 0` such that for all `0 < ε ≤ ε₀` and all periodic `φ` of
class `C¹` with `N (φ x) ≤ ε` and `‖Dφ(x)‖ ≤ ε` in this norm the map `g` of the torus induced by
`x ↦ Ax + φ(x)` is conjugate to `f_A` by a homeomorphism `h`, and `h` moves every point by at most
`C ε`. So `g` has as many points of each period as `f_A`, and the periodic points are dense. -/
theorem structural (A : Matrix (Fin n) (Fin n) ℤ) (hd : A.det = 1 ∨ A.det = -1)
    (hy : Hyperbolic (lin A hd)) (lam : ℝ) (N : Seminorm ℝ (V n))
    (hN : AdaptedNorm (lin A hd) lam N) :
    ∃ ε₀ > 0, ∃ C : ℝ, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ φ : V n → V n, ContDiff ℝ 1 φ →
      (∀ x (m : Fin n → ℤ), φ (x + ι m) = φ x) → (∀ x, N (φ x) ≤ ε) →
      (∀ x v, N (fderiv ℝ φ x v) ≤ ε * N v) →
      ∃ g : T n → T n, Continuous g ∧ (∀ x, g (pr x) = pr (R A *ᵥ x + φ x)) ∧
        ∃ h : T n ≃ₜ T n, h ∘ g = tor A ∘ h ∧
          (∀ x, ∃ v, N v ≤ ε / (1 - lam - ε) ∧ h (pr x) = pr (x + v)) ∧
          (∀ t, dist (h t) t ≤ C * ε) ∧
          (∀ k, 1 ≤ k → {t | g^[k] t = t}.encard = {t | (tor A)^[k] t = t}.encard) ∧
          Dense {t | ∃ k, 1 ≤ k ∧ g^[k] t = t} := by
  obtain ⟨F, i1, i2, i3, e, had, hNe⟩ := hN.exists_copy
  set a := ‖(((e.symm.trans (lin A hd)).trans e).symm : F →L[ℝ] F)‖
  have a0 : 0 ≤ a := norm_nonneg _
  have l1 := hN.lt_one
  have pos : 0 < 1 - lam := by linarith
  refine ⟨min ((1-lam)/2) (1/(2*(a+1))), by positivity,
    ‖(e.symm : F →L[ℝ] V n)‖ * (2/(1-lam)), fun ε he hle φ hφ per small dsmall => ?_⟩
  have e1 : ε ≤ (1-lam)/2 := hle.trans (min_le_left _ _)
  have e2 : ε * a < 1 := by
    have : ε ≤ 1/(2*(a+1)) := hle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨U,K,hK,conj,Kper,Ub⟩ := lifted e had he (by linarith) e2 φ hφ per
    (fun x => by rw [hNe]; exact small x) (fun x v => by rw [hNe, hNe]; exact dsmall x v)
  -- Step 3
  have fper (x : V n) (m : Fin n → ℤ) : ∃ m' : Fin n → ℤ, lin A hd (x + ι m) + φ (x + ι m) =
      (lin A hd x + φ x) + ι m' := by
    refine ⟨A *ᵥ m, ?_⟩
    rw [per, map_add, lin_apply hd (ι m), R_ι]; abel
  obtain ⟨g,gc,hg⟩ := induce (fun x => lin A hd x + φ x)
    ((lin A hd).continuous.add hφ.continuous) fper
  obtain ⟨h,hc,hh⟩ := induce K K.continuous fun x m => ⟨m, Kper x m⟩
  have Kper' (x : V n) (m : Fin n → ℤ) : K.symm (x + ι m) = K.symm x + ι m := by
    apply K.injective
    rw [Kper, K.apply_symm_apply, K.apply_symm_apply]
  obtain ⟨h',hc',hh'⟩ := induce K.symm K.symm.continuous fun x m => ⟨m, Kper' x m⟩
  let hom : T n ≃ₜ T n :=
    { toFun := h
      invFun := h'
      left_inv := fun t => by
        obtain ⟨x,rfl⟩ := pr_surjective t; rw [hh, hh', K.symm_apply_apply]
      right_inv := fun t => by
        obtain ⟨x,rfl⟩ := pr_surjective t; rw [hh', hh, K.apply_symm_apply]
      continuous_toFun := hc
      continuous_invFun := hc' }
  have semi (t : T n) : hom (g t) = tor A (hom t) := by
    obtain ⟨x,rfl⟩ := pr_surjective t
    change h (g (pr x)) = tor A (h (pr x))
    rw [hg, hh, hh, tor_pr, conj]; rfl
  have near (x : V n) : N (U x) ≤ ε / (1 - lam - ε) := by rw [← hNe]; exact Ub x
  have it (k : ℕ) (t : T n) : hom (g^[k] t) = (tor A)^[k] (hom t) :=
    (Semiconj.iterate_right (f := hom) (ga := g) (gb := tor A) semi k) t
  have perEq (k : ℕ) (t : T n) : g^[k] t = t ↔ (tor A)^[k] (hom t) = hom t := by
    rw [← it]; exact hom.injective.eq_iff.symm
  refine ⟨g, gc, hg, hom, funext semi, fun x => ⟨U x, near x, ?_⟩, fun t => ?_, fun k _ => ?_, ?_⟩
  · change h (pr x) = _; rw [hh, hK]
  · obtain ⟨x,rfl⟩ := pr_surjective t
    change dist (h (pr x)) _ ≤ _
    rw [hh, hK]
    refine (pr_dist x (U x)).trans ?_
    have b1 : ‖U x‖ ≤ ‖(e.symm : F →L[ℝ] V n)‖ * ‖e (U x)‖ := by
      simpa using (e.symm : F →L[ℝ] V n).le_opNorm (e (U x))
    have b2 : ε / (1 - lam - ε) ≤ 2/(1-lam) * ε := by
      rw [div_le_iff₀ (by linarith), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ pos]
      nlinarith
    calc ‖U x‖ ≤ ‖(e.symm : F →L[ℝ] V n)‖ * (2/(1-lam) * ε) :=
          b1.trans (mul_le_mul_of_nonneg_left ((Ub x).trans b2) (norm_nonneg _))
      _ = _ := by ring
  · rw [← hom.injective.encard_image {t | g^[k] t = t}]
    congr 1
    ext t
    constructor
    · rintro ⟨s,hs,rfl⟩; exact (perEq k s).mp hs
    · intro ht
      exact ⟨hom.symm t, (perEq k _).mpr (by simpa using ht), by simp⟩
  · have d := (toral A hd hy).2.2.1.2
    refine (hom.symm.surjective.denseRange.dense_image hom.symm.continuous d).mono ?_
    rintro _ ⟨t,⟨k,hk,ht⟩,rfl⟩
    exact ⟨k, hk, (perEq k _).mpr (by simpa using ht)⟩

end
end Arche.Lessons.HyperbolicDynamics.Structural
