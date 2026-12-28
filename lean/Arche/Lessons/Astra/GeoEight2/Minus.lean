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

private theorem contA {u : ℂ → ℂ} (hu : ContinuousOn u disk) : ContinuousOn (A u) disk := by
  have X : ContinuousOn (fun x : ℂ => x) disk := continuousOn_id
  exact (continuousOn_const.add (continuousOn_const.mul (X.pow 2))).add ((X.pow 3).mul hu)

private theorem contB {v : ℂ → ℂ} (hv : ContinuousOn v disk) : ContinuousOn (B v) disk := by
  have X : ContinuousOn (fun x : ℂ => x) disk := continuousOn_id
  exact ((continuousOn_const.add (continuousOn_const.mul X)).add
    (continuousOn_const.mul (X.pow 2))).add ((X.pow 3).mul hv)

private theorem normalized (h : Data U V W) :
    ∃ F : ℂ → ℂ, ContinuousOn F disk ∧ ∀ z ∈ H, psi U V W z = F (p z) * p z := by
  obtain ⟨u,v,w,hu,hv,hw,hn,hs⟩ := h.series
  let F (x : ℂ) := 128 * A u x *
    (2*(x*A u x)^2 + 5*(x*A u x)*D w x + 5*D w x^2) / (B v x^2 * D w x^2)
  refine ⟨F, ?_, ?_⟩
  · have X : ContinuousOn (fun x : ℂ => x) disk := continuousOn_id
    have ca := contA hu
    have cb := contB hv
    have cd : ContinuousOn (D w) disk :=
      ((continuousOn_const.sub (continuousOn_const.mul X)).add
        (continuousOn_const.mul (X.pow 2))).add ((X.pow 3).mul hw)
    exact ((continuousOn_const.mul ca).mul
      (((continuousOn_const.mul ((X.mul ca).pow 2)).add
        ((continuousOn_const.mul (X.mul ca)).mul cd)).add
        (continuousOn_const.mul (cd.pow 2)))).div ((cb.pow 2).mul (cd.pow 2))
          (fun x hx => mul_ne_zero (pow_ne_zero _ (hn x hx).2.1) (pow_ne_zero _ (hn x hx).2.2))
  intro z hz
  obtain ⟨eu,ev,ew⟩ := hs z hz
  obtain ⟨_,nv,nw⟩ := h.nz z hz
  unfold F
  rw [psi, ← ev, ← ew]
  field_simp
  rw [h.rel z hz, eu]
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
  · have X : ContinuousOn (fun x : ℂ => x) disk := continuousOn_id
    have ca := contA hu
    have cb := contB hv
    have cd : ContinuousOn (d u) disk :=
      (continuousOn_const.mul hu).add (X.mul ((continuousOn_const.add (X.mul hu)).pow 2))
    have c8 (a : ℂ) (b : ℂ → ℂ) (h : ContinuousOn b disk) :
        ContinuousOn (fun x => a + 24*x + x^2*b x) disk :=
      (continuousOn_const.add (continuousOn_const.mul X)).add ((X.pow 2).mul h)
    exact (((continuousOn_const.mul (hv.add hw)).sub cd).sub
      ((continuousOn_const.mul X).mul (continuousOn_const.add (X.mul cd)))).div
      (ca.pow 2) (fun x hx => pow_ne_zero _ (hn x hx).1) |>.add
      ((continuousOn_const.mul (((c8 (-8) w hw).sub ca).sub
        ((c8 8 v hv).mul (cb.add continuousOn_const)))).div (cb.pow 2)
          (fun x hx => pow_ne_zero _ (hn x hx).2.1))
  intro z hz
  obtain ⟨eu,ev,ew⟩ := hs z hz
  obtain ⟨ha,hb,_⟩ := hn (p z) (pdisk hz)
  have hp : p z ≠ 0 := Complex.exp_ne_zero _
  rw [formula h z hz, eu, ev, ew, q]
  unfold F
  rw [add_mul, ← first u v w _ hp ha, ← other u v w _ hb]
  ring

theorem minus (h : Data U V W) :
    Conditions (-1) (psi U V W) ∧
    (∀ z ∈ H, T (-1) (psi U V W) z = 128*((V z + W z)/U z^2 + (W z-U z)/V z^2)) ∧
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖MinusError (psi U V W) t‖ ≤ C * Real.exp (-π*t) := by
  obtain ⟨F,hF,expan⟩ := expansion h
  obtain ⟨C,hC,bd⟩ := compact F hF
  have est (z : ℂ) (hz : 1 ≤ z.im) :
      ‖T (-1) (psi U V W) z - (q z)⁻¹ - 144‖ ≤ C * Real.exp (-π*z.im) := by
    have mem : z ∈ H := show 0 < z.im by linarith
    rw [expan z mem, norm_mul, pnorm]
    exact mul_le_mul_of_nonneg_right (bd z (by linarith)) (Real.exp_pos _).le
  refine ⟨⟨diff h, anti h, second h, ?_, ?_⟩, formula h, C, ?_⟩
  · obtain ⟨G,hG,eG⟩ := normalized h
    obtain ⟨K,_,hk⟩ := compact G hG
    refine ⟨K, fun z hz => ?_⟩
    rw [eG z (show 0 < z.im by linarith), norm_mul, pnorm]
    exact mul_le_mul_of_nonneg_right (hk z hz) (Real.exp_pos _).le
  · refine ⟨C+145, fun z hz => ?_⟩
    have pos : 0 ≤ π*z.im := mul_nonneg Real.pi_pos.le (by linarith)
    have h1 : Real.exp (-π*z.im) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 ≤ Real.exp (2*π*z.im) := Real.one_le_exp_iff.mpr (by linarith)
    have hq : ‖(q z)⁻¹‖ = Real.exp (2*π*z.im) := by
      rw [norm_inv, qnorm, neg_mul, Real.exp_neg, inv_inv]
    let t := T (-1) (psi U V W) z
    calc
      ‖t‖ = ‖t - (q z)⁻¹ - 144 + 144 + (q z)⁻¹‖ := by rw [sub_add_cancel, sub_add_cancel]
      _ ≤ ‖t - (q z)⁻¹ - 144 + 144‖ + ‖(q z)⁻¹‖ := norm_add_le _ _
      _ ≤ ‖t - (q z)⁻¹ - 144‖ + ‖(144:ℂ)‖ + ‖(q z)⁻¹‖ := by gcongr; exact norm_add_le _ _
      _ ≤ C + 144 + Real.exp (2*π*z.im) := by
        rw [hq, Complex.norm_ofNat]
        exact add_le_add_left (add_le_add_left ((est z hz).trans (mul_le_of_le_one_right hC h1)) _) _
      _ ≤ (C+145) * Real.exp (2*π*z.im) := by nlinarith
      _ ≤ (C+145) * (1 + ‖z‖^2) * Real.exp (2*π*z.im) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg ‖z‖])
  · intro t ht
    have he := est (t*I) (by simpa using ht)
    rw [qaxis, neg_mul, Real.exp_neg, ofReal_inv, inv_inv] at he
    simpa [MinusError] using he

end
end Arche.Lessons.Astra.GeoEight2.Minus
