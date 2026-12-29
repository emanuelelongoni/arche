import Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceDefs

open Set Filter Topology
open Arche.Lessons.Pde.MeanValue
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceTime
open SpaceDefs

abbrev Z := E 3 × ℝ

def dt (v : E 3 × ℝ → ℝ) (z : E 3 × ℝ) := deriv (fun s => v (z.1,s)) z.2

def PDE (c : ℝ) (v : E 3 × ℝ → ℝ) :=
  ∀ x, ∀ t > 0, deriv (deriv (fun s => v (x,s))) t = c^2 * lap (fun y => v (y,t)) x

private def T : Z := (0,1)
private def X (i : Fin 3) : Z := (e i,0)
private def dir (a : Z) (v : Z → ℝ) (z : Z) := fderiv ℝ v z a

variable {c : ℝ} {v w : Z → ℝ}

private lemma smooth {k : WithTop ℕ∞} (h : ContDiff ℝ (k+1) v) (a : Z) :
    ContDiff ℝ k (dir a v) :=
  (h.fderiv_right le_rfl).clm_apply contDiff_const

private lemma commute (h : ContDiff ℝ 2 v) (a b : Z) :
    dir a (dir b v) = dir b (dir a v) := by
  funext z
  have d := (h.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero z
  unfold dir
  rw [fderiv_clm_apply d (differentiableAt_const b),fderiv_clm_apply d (differentiableAt_const a)]
  simpa using (h.contDiffAt (x := z) |>.isSymmSndFDerivAt (by simp)).eq a b

private lemma time (h : Differentiable ℝ v) : dt v = dir T v := by
  funext z
  have l : HasDerivAt (fun s : ℝ => (z.1,s)) T z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact ((h z).hasFDerivAt.comp_hasDerivAt z.2 l).deriv

private lemma space (h : Differentiable ℝ v) (t : ℝ) (i : Fin 3) :
    D (fun y => v (y,t)) i = fun y => dir (X i) v (y,t) := by
  funext y
  have l := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y)
  have d := (h (y,t)).hasFDerivAt.comp y l
  exact DFunLike.congr_fun d.fderiv (e i)

private lemma rewritePDE (h : ContDiff ℝ 2 v) :
    PDE c v ↔ ∀ z : Z, 0 < z.2 →
      dir T (dir T v) z = c^2 * ∑ i, dir (X i) (dir (X i) v) z := by
  have tv := h.differentiable (by decide)
  have dv (a : Z) := (smooth (k := 1) h a).differentiable one_ne_zero
  have dx (z : Z) : lap (fun y => v (y,z.2)) z.1 = ∑ i, dir (X i) (dir (X i) v) z := by
    apply Finset.sum_congr rfl
    intro i _
    rw [space tv, space (dv (X i))]
  have td (z : Z) : deriv (deriv (fun s => v (z.1,s))) z.2 = dir T (dir T v) z := by
    change dt (dt v) z = _
    rw [time tv,time (dv T)]
  constructor
  · intro p z hz
    rw [← td z,← dx z]
    exact p _ _ hz
  · intro p x t ht
    exact (td (x,t)).trans ((p (x,t) ht).trans (by rw [dx (x,t)]))

private lemma next (cv : ContDiff ℝ 3 v) (pv : PDE c v) :
    ContDiff ℝ 2 (dt v) ∧ PDE c (dt v) := by
  have h := cv.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  rw [time (h.differentiable (by decide))]
  have dv := smooth (k := 2) cv
  refine ⟨dv T,(rewritePDE (dv T)).mpr ?_⟩
  intro z hz
  have e : dir T (dir T v) =ᶠ[𝓝 z]
      fun q => c^2 * ∑ i, dir (X i) (dir (X i) v) q := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (lt_mem_nhds hz)] with q hq
    exact (rewritePDE h).mp pv q hq
  have d (i : Fin 3) := ((smooth (k := 1) (dv (X i)) (X i)).differentiable one_ne_zero z)
  have eq := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) T
  rw [fderiv_const_mul (by exact DifferentiableAt.fun_sum fun i _ => d i),
    fderiv_fun_sum (fun i _ => d i)] at eq
  change dir T (dir T (dir T v)) z = _ at eq
  rw [eq]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change dir T (dir (X i) (dir (X i) v)) z = _
  rw [commute (dv (X i)) T (X i),commute h T (X i)]

private lemma plus (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) (a : Z) :
    dir a (v+w) = dir a v + dir a w := by
  funext z
  unfold dir
  rw [fderiv_add (hv z) (hw z)]
  rfl

theorem combine (cv : ContDiff ℝ 3 v) (cw : ContDiff ℝ 2 w) (pv : PDE c v) (pw : PDE c w) :
    ContDiff ℝ 2 (dt v + w) ∧ PDE c (dt v + w) := by
  obtain ⟨h,p⟩ := next cv pv
  refine ⟨h.add cw,(rewritePDE (h.add cw)).mpr ?_⟩
  intro z hz
  have eq (a : Z) : dir a (dir a (dt v + w)) =
      dir a (dir a (dt v)) + dir a (dir a w) := by
    rw [plus (h.differentiable (by decide)) (cw.differentiable (by decide)),
      plus ((smooth (k := 1) h a).differentiable one_ne_zero)
        ((smooth (k := 1) cw a).differentiable one_ne_zero)]
  change dir T (dir T (dt v + w)) z = c^2 * ∑ i, dir (X i) (dir (X i) (dt v + w)) z
  simp only [eq,Pi.add_apply,Finset.sum_add_distrib,mul_add,(rewritePDE h).mp p z hz,
    (rewritePDE cw).mp pw z hz]

end Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceTime
