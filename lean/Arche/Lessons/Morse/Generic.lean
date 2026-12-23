import Arche.Lessons.Morse.Sard
import Arche.Lessons.Morse.Shared
import Arche.Lessons.Contractions.InverseFunction

/-! Almost every tilt of a function has only nondegenerate critical points (top.morse.generic). -/
noncomputable section
namespace Arche.Lessons.Morse.Generic
open Shared MeasureTheory Topology Set
open scoped RealInnerProductSpace

variable {n : ℕ} {f : X n → ℝ} {U : Set (X n)} {x : X n}

/-- The tilted function `f_a(x) = f(x) - a · x`. -/
def tilt (f : X n → ℝ) (a : X n) (x : X n) : ℝ := f x - ⟪a,x⟫

lemma gradOne (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 1 (grad f) U :=
  gradSmooth ho hf (by norm_num)

lemma gradDiff (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U) :
    DifferentiableAt ℝ (grad f) x :=
  ((gradOne ho hf).contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero

lemma tiltSmooth (hf : ContDiffOn ℝ 2 f U) (a : X n) : ContDiffOn ℝ 2 (tilt f a) U :=
  hf.sub (contDiff_const.inner ℝ contDiff_id).contDiffOn

lemma tiltPart (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (a : X n) (hx : x ∈ U) (i : Fin n) :
    part i (tilt f a) x = part i f x - a i := by
  have d := ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
  have := (d.sub (innerSL ℝ a).hasFDerivAt).fderiv
  change fderiv ℝ (f - ⇑(innerSL ℝ a)) x (unit i) = _
  rw [this]
  simp [part,EuclideanSpace.inner_single_right]

/-- `∇f_a(x) = ∇f(x) - a`. -/
lemma tiltGrad (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (a : X n) (hx : x ∈ U) :
    grad (tilt f a) x = grad f x - a := by
  ext i
  exact tiltPart ho hf a hx i

/-- `f_a` has the same second derivatives as `f`. -/
lemma tiltHess (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (a : X n) (hx : x ∈ U) :
    hess (tilt f a) x = hess f x := by
  ext i j
  have e : part j (tilt f a) =ᶠ[𝓝 x] fun y => part j f y - a j := by
    filter_upwards [ho.mem_nhds hx] with y hy using tiltPart ho hf a hy j
  unfold hess
  rw [part,e.fderiv_eq,fderiv_sub_const]
  rfl

/-- Step 1. If `a` is not the image under `∇f` of a critical point of `∇f`, all critical points of
`f_a` are nondegenerate. -/
lemma good (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {a : X n}
    (ha : a ∉ grad f '' {x ∈ U | (fderiv ℝ (grad f) x).det = 0}) (hx : x ∈ U)
    (crit : grad (tilt f a) x = 0) : Nondegenerate (tilt f a) x := by
  rw [tiltGrad ho hf a hx] at crit
  rw [Nondegenerate,tiltHess ho hf a hx,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
    ← gradDet (gradDiff ho hf hx)]
  exact fun h => ha ⟨x,⟨hx,h⟩,sub_eq_zero.mp crit⟩

/-- Step 2. A nondegenerate critical point has a neighbourhood without other critical points. -/
lemma isolated (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hx : x ∈ U) (crit : grad f x = 0)
    (non : Nondegenerate f x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ y ∈ W, grad f y = 0 → y = x := by
  cases n with
  | zero => exact ⟨U,ho,hx,subset_rfl,fun y _ _ => Subsingleton.elim y x⟩
  | succ m =>
    rw [Nondegenerate,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← gradDet (gradDiff ho hf hx)] at non
    have inv : (fderiv ℝ (grad f) x).IsInvertible :=
      ⟨(fderiv ℝ (grad f) x).toContinuousLinearEquivOfDetNeZero non,by ext; rfl⟩
    obtain ⟨W,_,oW,_,sub,xW,_,bij,_⟩ :=
      Contractions.InverseFunction.localInverse ho (gradOne ho hf) hx inv
    exact ⟨W,oW,xW,sub,fun y hy h => bij.injOn hy xW (h.trans crit.symm)⟩

/-- top.morse.generic.proof. For almost all `a` each critical point of `f_a` in `U` is nondegenerate
and isolated. -/
theorem generic (n : ℕ) {U : Set (X n)} (ho : IsOpen U) {f : X n → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ∀ᵐ a : X n, ∀ x ∈ U, grad (tilt f a) x = 0 → Nondegenerate (tilt f a) x ∧
      ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ y ∈ W, grad (tilt f a) y = 0 → y = x := by
  have null := Sard.sard n ho (gradOne ho hf)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with a ha x hx crit
  have non := good ho hf ha hx crit
  exact ⟨non,isolated ho (tiltSmooth hf a) hx crit non⟩

end Arche.Lessons.Morse.Generic
