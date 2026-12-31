import Arche.Lessons.Astra.GeoEight2.Tail
import Arche.Lessons.Astra.GeoEight2.Plus
import Arche.Lessons.Astra.GeoEight1.Eisen
import Arche.Lessons.Astra.GeoEight1.Identities

namespace Arche.Lessons.Astra.GeoEight2.ConcretePlus

open Shared Complex ModularForm EisensteinSeries ArithmeticFunction
open Arche.Lessons.Astra.GeoEight1.Eisen (S)
open Arche.Lessons.Astra.GeoEight1.Level (e2 e4 e6 delta)
open Arche.Lessons.Astra.GeoEight1.Identities
open Arche.Lessons.ModularForms.FourSquaresEisenstein (invert period)
open scoped Real ArithmeticFunction.sigma
noncomputable section

private lemma eqQ (z : ℂ) : q z = GeoEight1.Eisen.q z := by
  rw [q,p,sq,← Complex.exp_add,GeoEight1.Eisen.q]
  congr 1
  ring

private lemma inDisk (z : ℂ) (hz : z ∈ H) : q z ∈ disk := by
  rw [eqQ, disk, Metric.mem_ball, dist_zero_right]
  exact UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z,hz⟩

private lemma summable (k : ℕ) (z : ℂ) (hz : z ∈ disk) :
    Summable (fun n : ℕ => (σ k n : ℂ) * z^n) := by
  have hn : ‖z‖ < 1 := by simpa [disk] using hz
  apply Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one (k+1) hn)
  intro n
  simp only [norm_mul, Complex.norm_natCast, norm_pow]
  gcongr
  exact mod_cast sigma_le_pow_succ k n

private lemma shift (k : ℕ) (z : ℂ) (hz : z ∈ H) :
    (∑' n : ℕ+, (σ k n : ℂ) * GeoEight1.Eisen.q z^(n : ℕ)) = S k (q z) := by
  rw [← eqQ,tsum_pnat_eq_tsum_succ (f := fun n => (σ k n : ℂ) * q z^n),
    GeoEight1.Eisen.S, (summable k _ (inDisk z hz)).tsum_eq_zero_add]
  simp

private lemma two (z : ℂ) (hz : z ∈ H) : e2 z = 1 - 24*S 1 (q z) := by
  rw [e2, UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < z.im from hz),
    E2_eq_tsum_cexp, ← shift 1 z hz]
  rfl

private lemma fourth (z : ℂ) (hz : z ∈ H) : e4 z = 1 + 240*S 3 (q z) := by
  rw [eqQ]
  exact GeoEight1.Eisen.e4q z hz

private lemma sixth (z : ℂ) (hz : z ∈ H) : e6 z = 1 - 504*S 5 (q z) := by
  let w : UpperHalfPlane := ⟨z,hz⟩
  have he := q_expansion_bernoulli (k := 6) (by decide) (by decide) w
  simp_rw [zpow_natCast] at he
  rw [e6, UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  change E (k := 6) (by decide) w = _
  rw [he, ← shift 5 z hz]
  norm_num [bernoulli_six,w,GeoEight1.Eisen.q]

private lemma jets (k : ℕ) : ∃ t : ℂ → ℂ, ContinuousOn t disk ∧ ∀ w ∈ disk,
    S k w = w + (1+2^k)*w^2 + w^3*t w := by
  obtain ⟨t,h,e⟩ := Tail.tail (fun n => (σ k n : ℂ)) 3 (summable k)
  have h₂ : σ k 2 = 1 + 2^k := by
    simpa [Finset.sum_range_succ] using
      (sigma_apply_prime_pow (i := 1) (k := k) Nat.prime_two)
  refine ⟨t,h,fun w hw => ?_⟩
  rw [GeoEight1.Eisen.S, e w hw]
  simp [Finset.sum_range_succ,h₂]

private lemma discEq (z : ℂ) : delta z = (e4 z^3-e6 z^2)/1728 :=
  discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)

set_option maxHeartbeats 900000 in
/-- Use the second coefficients 2160 and -16632 of E₄ and E₆ to
compute the second coefficient of Δ and expose its continuous remainder. -/
private lemma series : Nonempty (Plus.Jets e2 e4 e6 delta) := by
  obtain ⟨u,hu,eu⟩ := jets 1
  obtain ⟨v,hv,ev⟩ := jets 3
  obtain ⟨w,hw,ew⟩ := jets 5
  let a := fun x => -24*(3+x*u x)
  let b := fun x => 2160+240*x*v x
  let c := fun x => -16632-504*x*w x
  let d := fun x => (720*v x + 1008*w x + 3*b x*(480+x*b x) -
    c x*(-1008+x*c x) + (240+x*b x)^3)/1728
  have ca : ContinuousOn a disk := by unfold a; fun_prop
  have cb : ContinuousOn b disk := by unfold b; fun_prop
  have cc : ContinuousOn c disk := by unfold c; fun_prop
  have cd : ContinuousOn d disk := by
    have ci : ContinuousOn (fun x : ℂ => x) disk := continuousOn_id
    exact (((((continuousOn_const.mul hv).add (continuousOn_const.mul hw)).add
      ((continuousOn_const.mul cb).mul (continuousOn_const.add (ci.mul cb)))).sub
      (cc.mul (continuousOn_const.add (ci.mul cc)))).add
      ((continuousOn_const.add (ci.mul cb)).pow 3)).div_const _
  have e₄ (z) (hz : z ∈ H) : e4 z = 1+240*q z+q z^2*b (q z) := by
    rw [fourth z hz,ev _ (inDisk z hz)]
    unfold b
    ring
  have e₆ (z) (hz : z ∈ H) : e6 z = 1-504*q z+q z^2*c (q z) := by
    rw [sixth z hz,ew _ (inDisk z hz)]
    unfold c
    ring
  refine ⟨⟨a,b,c,d,ca,cb,cc,cd,?_,e₄,e₆,?_⟩⟩
  · intro z hz
    rw [two z hz,eu _ (inDisk z hz)]
    unfold a
    ring
  intro z hz
  rw [discEq,e₄ _ hz,e₆ _ hz]
  unfold d b c
  ring

theorem data : Plus.Data e2 e4 e6 delta := by
  have hol₄ : DifferentiableOn ℂ e4 H := UpperHalfPlane.mdifferentiable_iff.mp E₄.holo'
  have hol₆ : DifferentiableOn ℂ e6 H := UpperHalfPlane.mdifferentiable_iff.mp E₆.holo'
  have hd : DifferentiableOn ℂ delta H := by
    rw [funext discEq]
    exact ((hol₄.pow 3).sub (hol₆.pow 2)).div_const _
  have step (z : ℂ) : q (z+1) = q z := by
    rw [eqQ,eqQ]
    simp [GeoEight1.Eisen.q,mul_add,exp_periodic (2 * π * I * z)]
  have shiftH (z : ℂ) (hz : z ∈ H) : z+1 ∈ H := by simpa [H] using hz
  have p₄ : Plus.periodic e4 := fun z hz => by
    rw [fourth _ (shiftH z hz),fourth z hz,step]
  have p₆ : Plus.periodic e6 := fun z hz => by
    rw [sixth _ (shiftH z hz),sixth z hz,step]
  have pd : Plus.periodic delta := fun z hz => by
    rw [discEq,discEq,p₄ z hz,p₆ z hz]
  have invH (z : ℂ) (hz : z ∈ H) : GeoEight1.Paths.invS z ∈ H := by
    simpa [GeoEight1.Paths.invS,H,div_eq_mul_inv] using
      (UpperHalfPlane.mk z hz).im_inv_neg_coe_pos
  have s₄ (z : ℂ) (hz : z ∈ H) : e4 (GeoEight1.Paths.invS z) = z^4*e4 z := by
    rw [four _ (invH z hz),four z hz,invU z hz,invW z hz]
    ring
  have s₆ (z : ℂ) (hz : z ∈ H) : e6 (GeoEight1.Paths.invS z) = z^6*e6 z := by
    rw [six _ (invH z hz),six z hz,invU z hz,invW z hz]
    ring
  refine ⟨⟨UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable, hol₄,hol₆,hd⟩,
    ⟨fun z _ => period z,p₄,p₆,pd⟩,fun z _ => discriminant_ne_zero _,
    invert,s₄,s₆,?_,series⟩
  intro z hz
  change delta (GeoEight1.Paths.invS z) = _
  rw [discEq,discEq,s₄ _ hz,s₆ _ hz]
  ring

end
end Arche.Lessons.Astra.GeoEight2.ConcretePlus
