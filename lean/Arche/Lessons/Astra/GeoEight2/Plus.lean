import Arche.Lessons.Astra.GeoEight2.Shared
namespace Arche.Lessons.Astra.GeoEight2.Plus
open Arche.Lessons.Astra.GeoEight2.Shared
open Complex Set
open scoped Real
noncomputable section

/-- The cited series at the cusp with the first coefficients displayed.
The four tails are continuous on the open unit disk. -/
structure Jets (E₂ E₄ E₆ D : ℂ → ℂ) where
  a : ℂ → ℂ
  b : ℂ → ℂ
  c : ℂ → ℂ
  d : ℂ → ℂ
  ca : ContinuousOn a disk
  cb : ContinuousOn b disk
  cc : ContinuousOn c disk
  cd : ContinuousOn d disk
  h₂ : ∀ z ∈ H, E₂ z = 1 - 24*q z + q z^2*a (q z)
  h₄ : ∀ z ∈ H, E₄ z = 1 + 240*q z + q z^2*b (q z)
  h₆ : ∀ z ∈ H, E₆ z = 1 - 504*q z + q z^2*c (q z)
  hd : ∀ z ∈ H, D z = q z * (1 - 24*q z + q z^2*d (q z))

def periodic (f : ℂ → ℂ) := ∀ z ∈ H, f (z+1) = f z

structure Data (E₂ E₄ E₆ D : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ E₂ H ∧ DifferentiableOn ℂ E₄ H ∧
    DifferentiableOn ℂ E₆ H ∧ DifferentiableOn ℂ D H
  per : periodic E₂ ∧ periodic E₄ ∧ periodic E₆ ∧ periodic D
  nz : ∀ z ∈ H, D z ≠ 0
  s₂ : ∀ z ∈ H, E₂ (-1/z) = z^2*E₂ z + 6*z/(π*I)
  s₄ : ∀ z ∈ H, E₄ (-1/z) = z^4*E₄ z
  s₆ : ∀ z ∈ H, E₆ (-1/z) = z^6*E₆ z
  sd : ∀ z ∈ H, D (-1/z) = z^12*D z
  series : Nonempty (Jets E₂ E₄ E₆ D)

variable {E₂ E₄ E₆ D : ℂ → ℂ}
def P (E₂ E₄ E₆ D : ℂ → ℂ) (z : ℂ) := (E₂ z * E₄ z - E₆ z) * E₄ z / D z
def Q (E₄ D : ℂ → ℂ) (z : ℂ) := E₄ z ^ 2 / D z

lemma trans (h : Data E₂ E₄ E₆ D) (z : ℂ) (hz : z ∈ H) :
    T 1 (phi E₂ E₄ E₆ D) z =
      z^2 * phi E₂ E₄ E₆ D z - (12*I/π)*z*P E₂ E₄ E₆ D z - 36/(π:ℂ)^2*Q E₄ D z := by
  have hn : z ≠ 0 := by rintro rfl; simp [H] at hz
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd := h.nz z hz
  unfold T phi P Q
  rw [h.s₂ z hz, h.s₄ z hz, h.s₆ z hz, h.sd z hz, div_mul_eq_div_div (6*z) (π:ℂ) I, div_I]
  field_simp
  ring_nf
  simp
  ring

lemma basic (h : Data E₂ E₄ E₆ D) :
    DifferentiableOn ℂ (phi E₂ E₄ E₆ D) H ∧
    (∀ z ∈ H, phi E₂ E₄ E₆ D (z+1) = 1 * phi E₂ E₄ E₆ D z) ∧
    (∀ z ∈ H, T 1 (phi E₂ E₄ E₆ D) (z+1) - 2*T 1 (phi E₂ E₄ E₆ D) z +
      T 1 (phi E₂ E₄ E₆ D) (z-1) = 2*phi E₂ E₄ E₆ D z) := by
  obtain ⟨a,b,c,d⟩ := h.hol
  obtain ⟨u,v,w,y⟩ := h.per
  refine ⟨(((a.mul b).sub c).pow 2).div d h.nz, ?_, ?_⟩
  · intro z hz
    simp only [phi, u z hz, v z hz, w z hz, y z hz, one_mul]
  · intro z hz
    have hm : z - 1 ∈ H := by simpa [H] using hz
    have hp : z + 1 ∈ H := by simpa [H] using hz
    have back (f : ℂ → ℂ) (hf : periodic f) : f (z - 1) = f z :=
      by simpa using (hf _ hm).symm
    rw [trans h _ hp, trans h _ hz, trans h _ hm]
    simp only [phi, P, Q, u z hz, v z hz, w z hz, y z hz,
      back _ u, back _ v, back _ w, back _ y]
    ring

namespace Jets
variable (j : Jets E₂ E₄ E₆ D)
def delta (u : ℂ) := 1 - 24*u + u^2*j.d u
def four (u : ℂ) := 1 + 240*u + u^2*j.b u
def tailA (u : ℂ) := j.a u*j.four u + (1-24*u)*j.b u - 5760 - j.c u
def F (u : ℂ) := (720 + u*j.tailA u)^2 / j.delta u
def G (u : ℂ) := (j.tailA u*j.four u + 720*(264 + u*(j.b u-j.d u))) / j.delta u
def K (u : ℂ) := (j.b u*(j.four u+1+240*u) + 69696 - j.d u*(1+504*u)) / j.delta u

lemma dn (h : Data E₂ E₄ E₆ D) (u : ℂ) (hu : u ∈ disk) : j.delta u ≠ 0 := by
  by_cases e : u = 0
  · simp [delta,e]
  let z := Complex.log u / (2*π*I)
  have hp : 0 < 2*π := by positivity
  have hz : z ∈ H := by
    have hl := Real.log_neg (norm_pos_iff.mpr e) (by simpa [disk] using hu)
    change 0 < z.im
    rw [show z = (Complex.log u / ↑(2*π:ℝ)) / I by
      unfold z; push_cast; rw [div_mul_eq_div_div], div_I]
    simp only [neg_im, mul_I_im, div_ofReal_re, log_re]
    linarith [div_neg_of_neg_of_pos hl hp]
  have eq : q z = u := by
    rw [q, p, sq, ← Complex.exp_add]
    refine Eq.trans ?_ (Complex.exp_log e)
    congr 1
    unfold z
    have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  have hd := h.nz z hz
  rw [j.hd z hz, eq] at hd
  exact right_ne_zero_of_mul hd

set_option maxHeartbeats 800000 in
lemma bounds (h : Data E₂ E₄ E₆ D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 1/2 ≤ z.im →
      ‖j.F (q z)‖ ≤ M ∧ ‖j.G (q z)‖ ≤ M ∧ ‖j.K (q z)‖ ≤ M := by
  have ca := j.ca
  have cb := j.cb
  have cc := j.cc
  have cd := j.cd
  have cD : ContinuousOn j.delta disk := by unfold delta; fun_prop
  have c4 : ContinuousOn j.four disk := by unfold four; fun_prop
  have cA : ContinuousOn j.tailA disk := by unfold tailA; fun_prop
  have ci : ContinuousOn (fun u : ℂ => u) disk := continuousOn_id
  have cF : ContinuousOn j.F disk := by
    exact ((continuousOn_const.add (ci.mul cA)).pow 2).div cD (j.dn h)
  have cG : ContinuousOn j.G disk := by
    exact ((cA.mul c4).add (continuousOn_const.mul
      (continuousOn_const.add (ci.mul (cb.sub cd))))).div cD (j.dn h)
  have cK : ContinuousOn j.K disk := by
    exact (((cb.mul ((c4.add continuousOn_const).add (continuousOn_const.mul ci))).add
      continuousOn_const).sub (cd.mul (continuousOn_const.add (continuousOn_const.mul ci)))).div cD (j.dn h)
  have sub : Metric.closedBall (0:ℂ) (Real.exp (-π)) ⊆ disk :=
    Metric.closedBall_subset_ball (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  obtain ⟨M,hm⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (((cF.norm.add cG.norm).add cK.norm).mono sub)
  refine ⟨|M|,abs_nonneg _,fun z hz => ?_⟩
  have he : q z ∈ Metric.closedBall (0:ℂ) (Real.exp (-π)) := by
    rw [Metric.mem_closedBall,dist_zero_right,qnorm,Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have t := (le_abs_self _).trans ((hm _ he).trans (le_abs_self M))
  change ‖j.F (q z)‖ + ‖j.G (q z)‖ + ‖j.K (q z)‖ ≤ |M| at t
  have f := norm_nonneg (j.F (q z))
  have g := norm_nonneg (j.G (q z))
  have k := norm_nonneg (j.K (q z))
  constructor
  · linarith
  · constructor <;> linarith

end Jets

lemma expansion (j : Jets E₂ E₄ E₆ D) (h : Data E₂ E₄ E₆ D) (z : ℂ) (hz : z ∈ H) :
    phi E₂ E₄ E₆ D z = q z * j.F (q z) ∧
    P E₂ E₄ E₆ D z = 720 + q z * j.G (q z) ∧
    Q E₄ D z = (q z)⁻¹ + 504 + q z * j.K (q z) := by
  have hD : D z = q z * j.delta (q z) := j.hd z hz
  have ne := h.nz z hz
  rw [hD] at ne
  have hq := left_ne_zero_of_mul ne
  have hd := right_ne_zero_of_mul ne
  have he : E₂ z * E₄ z - E₆ z = q z * (720 + q z*j.tailA (q z)) := by
    rw [j.h₂ z hz, j.h₄ z hz, j.h₆ z hz]
    unfold Jets.tailA Jets.four
    ring
  unfold phi P Q
  rw [he, hD, show E₄ z = j.four (q z) from j.h₄ z hz]
  unfold Jets.F Jets.G Jets.K
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
    unfold Jets.four Jets.delta
    ring
  · field_simp
    unfold Jets.four Jets.delta
    ring

def α : ℂ := 12*I/π
def β : ℂ := 36/(π:ℂ)^2
def rem (j : Jets E₂ E₄ E₆ D) (z : ℂ) :=
  z^2*j.F (q z) - α*z*j.G (q z) - β*j.K (q z)

lemma form (j : Jets E₂ E₄ E₆ D) (h : Data E₂ E₄ E₆ D) (z : ℂ) (hz : z ∈ H) :
    T 1 (phi E₂ E₄ E₆ D) z =
      q z * rem j z - α * z * 720 - β * ((q z)⁻¹ + 504) := by
  obtain ⟨f,g,k⟩ := expansion j h z hz
  rw [trans h z hz, f,g,k]
  unfold rem α β
  ring

lemma sizeRem {M : ℝ} (hM : 0 ≤ M) (j : Jets E₂ E₄ E₆ D) (z : ℂ)
    (b : ‖j.F (q z)‖ ≤ M ∧ ‖j.G (q z)‖ ≤ M ∧ ‖j.K (q z)‖ ≤ M) :
    ‖rem j z‖ ≤ (M + ‖α‖*M + ‖β‖*M) * (1 + ‖z‖^2) := by
  have l : ‖z‖ ≤ 1 + ‖z‖^2 := by nlinarith [sq_nonneg (‖z‖-1)]
  have u : 1 ≤ 1 + ‖z‖^2 := by nlinarith
  have a : ‖z‖^2 ≤ 1 + ‖z‖^2 := by linarith
  unfold rem
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  simp only [norm_mul, norm_pow]
  obtain ⟨h₁,h₂,h₃⟩ := b
  calc
    _ ≤ (1+‖z‖^2)*M + ‖α‖*(1+‖z‖^2)*M + ‖β‖*M := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg β) hM) (sq_nonneg ‖z‖)]

lemma axis (j : Jets E₂ E₄ E₆ D) (h : Data E₂ E₄ E₆ D) (t : ℝ) (ht : 1 ≤ t) :
    PlusError (phi E₂ E₄ E₆ D) t = q (t*I) * rem j (t*I) := by
  have hz : (t*I : ℂ) ∈ H := by simp [H]; linarith
  have inv : (q (t*I))⁻¹ = ↑(Real.exp (2*π*t)) := by
    rw [qaxis, ← Complex.ofReal_inv, ← Real.exp_neg, neg_mul, neg_neg]
  rw [PlusError, form j h _ hz, inv]
  unfold α β
  ring_nf
  simp

lemma damp {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-(2*π)*t) * (1+t^2) ≤ Real.exp (-π*t) := by
  have hp := Real.add_one_le_exp (π*t/2)
  have l : 1+t ≤ Real.exp (π*t/2) := by nlinarith [Real.pi_gt_three]
  have b : 1+t^2 ≤ Real.exp (π*t/2)^2 :=
    (show 1+t^2 ≤ (1+t)^2 by nlinarith).trans (pow_le_pow_left₀ (by linarith) l 2)
  refine (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans_eq ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

lemma growth {z : ℂ} (hz : 1 ≤ z.im) {B : ℝ} (hb : 0 ≤ B) (w : ℂ)
    (hw : ‖w‖ ≤ B * (1+‖z‖^2)) :
    ‖q z*w - α*z*720 - β*((q z)⁻¹ + 504)‖ ≤
      (B + ‖α‖*720 + ‖β‖*505) * (1+‖z‖^2) * Real.exp (2*π*z.im) := by
  let L := Real.exp (2*π*z.im)
  have hL : 1 ≤ L := Real.one_le_exp_iff.mpr (by nlinarith [Real.pi_pos])
  have he : ‖q z‖ ≤ L := by rw [qnorm]; apply Real.exp_le_exp.mpr; nlinarith [Real.pi_pos]
  have hi : ‖(q z)⁻¹‖ = L := by rw [norm_inv, qnorm, ← Real.exp_neg, neg_mul, neg_neg]
  have h1 : ‖q z*w‖ ≤ B * (1+‖z‖^2) * L := by
    rw [norm_mul, mul_comm]
    gcongr
  have h2 : ‖α*z*720‖ ≤ ‖α‖*720 * (1+‖z‖^2) * L := by
    have l : ‖z‖ ≤ 1+‖z‖^2 := by nlinarith [sq_nonneg (‖z‖-1)]
    rw [norm_mul, norm_mul]
    norm_num
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hL)
    rw [mul_right_comm]
    gcongr
  have h3 : ‖β*((q z)⁻¹ + 504)‖ ≤ ‖β‖*505 * (1+‖z‖^2) * L := by
    rw [norm_mul, mul_right_comm, mul_assoc ‖β‖]
    refine le_trans ?_ (le_mul_of_one_le_right (by have : 0 < L := (by linarith); positivity)
      (show 1 ≤ 1+‖z‖^2 by nlinarith))
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [hi]
    norm_num
    linarith
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add h1 h2)) h3).trans_eq ?_)
  unfold L
  ring

theorem plus (h : Data E₂ E₄ E₆ D) :
    Conditions 1 (phi E₂ E₄ E₆ D) ∧
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ‖PlusError (phi E₂ E₄ E₆ D) t‖ ≤ C * Real.exp (-π*t) := by
  obtain ⟨j⟩ := h.series
  obtain ⟨M,hM,b⟩ := j.bounds h
  obtain ⟨hol,per,sec⟩ := basic h
  let B := M + ‖α‖*M + ‖β‖*M
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨⟨hol,per,sec,⟨M,?_⟩,⟨B+‖α‖*720+‖β‖*505,?_⟩⟩,⟨B,?_⟩⟩
  · intro z hz
    rw [(expansion j h z (show 0 < z.im by linarith)).1, norm_mul, qnorm, mul_comm]
    exact mul_le_mul (b z hz).1 (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
      (Real.exp_pos _).le hM
  · intro z hz
    rw [form j h z (show 0 < z.im by linarith)]
    exact growth hz hb _ (sizeRem hM j z (b z (by linarith)))
  · intro t ht
    have e := sizeRem hM j (t*I) (b _ (by simp; linarith))
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t)] at e
    rw [axis j h t ht, norm_mul, qnorm, mul_I_im, ofReal_re]
    refine (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (damp ht) hb

end
end Arche.Lessons.Astra.GeoEight2.Plus

