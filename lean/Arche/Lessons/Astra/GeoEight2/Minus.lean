import Arche.Lessons.Astra.GeoEight2.Shared

set_option autoImplicit false

namespace Arche.Lessons.Astra.GeoEight2.Minus
open Shared Complex Set
open scoped Real
noncomputable section

def A (u : ℂ → ℂ) (x : ℂ) := 16 + 64*x^2 + x^3*u x
def B (v : ℂ → ℂ) (x : ℂ) := 1 + 8*x + 24*x^2 + x^3*v x
def D (w : ℂ → ℂ) (x : ℂ) := 1 - 8*x + 24*x^2 + x^3*w x

/-- Level-two input. In the disk coordinate, A is U/p with its value at zero restored. -/
structure Data (U V W : ℂ → ℂ) : Prop where
  du : DifferentiableOn ℂ U H
  dv : DifferentiableOn ℂ V H
  dw : DifferentiableOn ℂ W H
  nz : ∀ z ∈ H, U z ≠ 0 ∧ V z ≠ 0 ∧ W z ≠ 0
  rel : ∀ z ∈ H, V z = U z + W z
  shift : ∀ z ∈ H, U (z+1) = -U z ∧ V (z+1) = W z ∧ W (z+1) = V z
  inv : ∀ z ∈ H, U (-1/z) = -z^2 * W z ∧ V (-1/z) = -z^2 * V z ∧ W (-1/z) = -z^2 * U z
  series : ∃ u v w : ℂ → ℂ,
    ContinuousOn u disk ∧ ContinuousOn v disk ∧ ContinuousOn w disk ∧
    (∀ x ∈ disk, A u x ≠ 0 ∧ B v x ≠ 0 ∧ D w x ≠ 0) ∧
    ∀ z ∈ H, U z = p z * A u (p z) ∧ V z = B v (p z) ∧ W z = D w (p z)

variable {U V W : ℂ → ℂ}

private theorem diff (h : Data U V W) : DifferentiableOn ℂ (psi U V W) H := by
  exact (differentiableOn_const (128:ℂ)).mul
    (((h.du.add h.dv).div (h.dw.pow 2) (fun z hz => pow_ne_zero _ (h.nz z hz).2.2)).add
      ((h.du.sub h.dw).div (h.dv.pow 2) (fun z hz => pow_ne_zero _ (h.nz z hz).2.1)))

private theorem formula (h : Data U V W) (z : ℂ) (hz : z ∈ H) :
    T (-1) (psi U V W) z = 128*((V z + W z)/U z^2 + (W z-U z)/V z^2) := by
  obtain ⟨hu,hv,_⟩ := h.nz z hz
  obtain ⟨u,v,w⟩ := h.inv z hz
  have hn : z ≠ 0 := by
    rintro rfl
    simp [H] at hz
  rw [T, psi, u, v, w]
  field_simp
  ring

private theorem anti (h : Data U V W) (z : ℂ) (hz : z ∈ H) :
    psi U V W (z+1) = -1 * psi U V W z := by
  obtain ⟨u,v,w⟩ := h.shift z hz
  rw [psi, psi, u, v, w]
  ring

private theorem step (h : Data U V W) (z : ℂ) (hz : z ∈ H) :
    T (-1) (psi U V W) (z+1) = T (-1) (psi U V W) z + psi U V W z := by
  obtain ⟨u,v,w⟩ := h.shift z hz
  rw [formula h _ (by simpa [H] using hz), formula h z hz, psi, u, v, w]
  ring

private theorem second (h : Data U V W) (z : ℂ) (hz : z ∈ H) :
    T (-1) (psi U V W) (z+1) - 2*T (-1) (psi U V W) z + T (-1) (psi U V W) (z-1) =
      2*psi U V W z := by
  have hm : z-1 ∈ H := by simpa [H] using hz
  have s := step h (z-1) hm
  have a := anti h (z-1) hm
  rw [sub_add_cancel] at s a
  rw [step h z hz]
  linear_combination -s - a

private theorem compact (F : ℂ → ℂ) (h : ContinuousOn F disk) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1/2 ≤ z.im → ‖F (p z)‖ ≤ C := by
  let r := Real.exp (-π*(1/2))
  have sub : Metric.closedBall (0 : ℂ) r ⊆ disk :=
    Metric.closedBall_subset_ball (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn (h.mono sub)
  refine ⟨|C|, abs_nonneg _, fun z hz => (hC (p z) ?_).trans (le_abs_self C)⟩
  rw [Metric.mem_closedBall, dist_zero_right, pnorm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr Real.pi_pos.le))

private theorem pdisk {z : ℂ} (hz : z ∈ H) : p z ∈ disk := by
  rw [disk, Metric.mem_ball, dist_zero_right, pnorm, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hz

private theorem normalized (h : Data U V W) :
    ∃ F : ℂ → ℂ, ContinuousOn F disk ∧ ∀ z ∈ H, psi U V W z = F (p z) * p z := by
  obtain ⟨u,v,w,hu,hv,hw,hn,hs⟩ := h.series
  let F (x : ℂ) := 128 * A u x *
    (2*(x*A u x)^2 + 5*(x*A u x)*D w x + 5*D w x^2) / (B v x^2 * D w x^2)
  refine ⟨F, ?_, ?_⟩
  · unfold F
    apply ContinuousOn.div
    · unfold A D
      fun_prop
    · unfold B D
      fun_prop
    · exact fun x hx => mul_ne_zero (pow_ne_zero _ (hn x hx).2.1)
        (pow_ne_zero _ (hn x hx).2.2)
  intro z hz
  obtain ⟨eu,ev,ew⟩ := hs z hz
  obtain ⟨_,nv,nw⟩ := h.nz z hz
  unfold F
  rw [psi, ← ev, ← ew]
  field_simp
  rw [← eu, h.rel z hz]
  ring

/-- The order-three remainder after squaring U/p. -/
private def d (u : ℂ → ℂ) (x : ℂ) := 32*u x + x*(64+x*u x)^2

private theorem first (u v w : ℂ → ℂ) (x : ℂ) (hx : x ≠ 0) (ha : A u x ≠ 0) :
    128 * ((B v x + D w x)/(x * A u x)^2) - (x^2)⁻¹ - 16 =
      (128*(v x+w x) - d u x - 16*x*(2048+x*d u x))/A u x^2 * x := by
  have sq : A u x^2 = 256 + 2048*x^2 + x^3*d u x := by
    unfold A d
    ring
  field_simp
  rw [sq]
  unfold B D
  ring

private theorem other (u v w : ℂ → ℂ) (x : ℂ) (hb : B v x ≠ 0) :
    128 * ((D w x - x*A u x)/B v x^2) - 128 =
      128 * ((-8+24*x+x^2*w x) - A u x -
        (8+24*x+x^2*v x)*(B v x+1)) / B v x^2 * x := by
  field_simp
  unfold B D
  ring

private theorem expansion (h : Data U V W) :
    ∃ F : ℂ → ℂ, ContinuousOn F disk ∧ ∀ z ∈ H,
      T (-1) (psi U V W) z - (q z)⁻¹ - 144 = F (p z) * p z := by
  obtain ⟨u,v,w,hu,hv,hw,hn,hs⟩ := h.series
  let F (x : ℂ) := (128*(v x+w x) - d u x - 16*x*(2048+x*d u x))/A u x^2 +
    128 * ((-8+24*x+x^2*w x) - A u x -
      (8+24*x+x^2*v x)*(B v x+1)) / B v x^2
  refine ⟨F, ?_, ?_⟩
  · unfold F
    apply ContinuousOn.add
    · apply ContinuousOn.div
      · unfold d
        fun_prop
      · unfold A
        fun_prop
      · exact fun x hx => pow_ne_zero _ (hn x hx).1
    · apply ContinuousOn.div
      · unfold B A
        fun_prop
      · unfold B
        fun_prop
      · exact fun x hx => pow_ne_zero _ (hn x hx).2.1
  intro z hz
  obtain ⟨eu,ev,ew⟩ := hs z hz
  obtain ⟨ha,hb,_⟩ := hn (p z) (pdisk hz)
  have hp : p z ≠ 0 := Complex.exp_ne_zero _
  rw [formula h z hz, eu, ev, ew, q]
  unfold F
  rw [add_mul, ← first u v w _ hp ha, ← other u v w _ hb]
  ring
