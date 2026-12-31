import Arche.Lessons.Astra.GeoEight2.Solutions
import Arche.Lessons.Astra.GeoEight2.Tail
import Arche.Lessons.Astra.GeoEight1.Minus
import Arche.Lessons.ModularForms.FourSquares

namespace Arche.Lessons.Astra.GeoEight2.ConcreteMinus

open Shared Complex
open scoped Real
open Arche.Lessons.ModularForms.FourSquaresTheta (θ r4 θ_four)
open Arche.Lessons.ModularForms.FourSquares (fourSquares)
open Arche.Lessons.Astra.GeoEight1.Level (U V W)
open Arche.Lessons.Astra.GeoEight1.Identities

noncomputable section

private lemma r4_zero : r4 0 = 1 := by
  have e : {v : ℤ × ℤ × ℤ × ℤ |
      v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = ((0 : ℕ) : ℤ)} =
      {(0, 0, 0, 0)} := by
    apply Set.ext
    rintro ⟨a,b,c,d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq, Nat.cast_zero]
    constructor
    · intro h
      have ha := sq_nonneg a
      have hb := sq_nonneg b
      have hc := sq_nonneg c
      have hd := sq_nonneg d
      exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
        sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      norm_num
  rw [r4,e,Set.ncard_singleton]

private lemma expansion (x : ℂ) :
    (∑ n ∈ Finset.range 4, (r4 n : ℂ)*x^n) = 1 + 8*x + 24*x^2 + 32*x^3 := by
  have h₁ : r4 1 = 8 := by rw [fourSquares 1 le_rfl]; decide
  have h₂ : r4 2 = 24 := by rw [fourSquares 2 (by decide)]; decide
  have h₃ : r4 3 = 32 := by rw [fourSquares 3 (by decide)]; decide
  norm_num [Finset.sum_range_succ, r4_zero, h₁, h₂, h₃]

private lemma summable (x : ℂ) (hx : x ∈ disk) :
    Summable fun n : ℕ => (r4 n : ℂ)*x^n := by
  by_cases he : x = 0
  · subst x
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp [zero_pow (show n ≠ 0 by simpa using hn)]
  let z := Complex.log x / (π*I)
  have hz : 0 < z.im := by
    have hl := Real.log_neg (norm_pos_iff.mpr he) (by simpa [disk] using hx)
    rw [show z = (Complex.log x / π) / I by rw [← div_mul_eq_div_div], div_I]
    simp only [neg_im, mul_I_im, div_ofReal_re, log_re]
    linarith [div_neg_of_neg_of_pos hl Real.pi_pos]
  have eq : p z = x := by
    have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [p, show (π:ℂ)*I*z = Complex.log x by unfold z; field_simp, Complex.exp_log he]
  rw [← eq]
  exact (θ_four hz).summable

/-- The translated theta series replaces the disk parameter x with -x.
Subtract before factoring out x to recover the correct U/p coefficient. -/
theorem series : ∃ u v w : ℂ → ℂ, ContinuousOn u disk ∧ ContinuousOn v disk ∧
    ContinuousOn w disk ∧ ∀ z ∈ H, U z = p z * Minus.A u (p z) ∧
      V z = Minus.B v (p z) ∧ W z = Minus.D w (p z) := by
  obtain ⟨g,hg,he⟩ := Tail.tail (fun n => (r4 n : ℂ)) 4 summable
  have hex (z : ℂ) (hz : z ∈ H) :
      V z = 1 + 8*p z + 24*p z^2 + 32*p z^3 + p z^4*g (p z) := by
    have hp : p z ∈ disk := by
      rw [disk, Metric.mem_ball, dist_zero_right, pnorm, Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hz
    have hs : HasSum (fun n => (r4 n : ℂ)*p z^n) (V z) := θ_four hz
    rw [← hs.tsum_eq, he _ hp, expansion]
  have hc : ContinuousOn (fun x => g (-x)) disk :=
    hg.comp continuousOn_id.neg (fun x hx => by simpa [disk] using hx)
  refine ⟨fun x => g x - g (-x), fun x => 32 + x*g x, fun x => -32 + x*g (-x),
    hg.sub hc, continuousOn_const.add (continuousOn_id.mul hg),
    continuousOn_const.add (continuousOn_id.mul hc), fun z hz => ?_⟩
  have ep : p (z+1) = -p z := by
    rw [p, p, mul_add, mul_one, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  unfold GeoEight1.Level.U GeoEight1.Level.W
  rw [hex z hz, hex (z+1) (by simpa [H] using hz), ep]
  unfold Minus.A Minus.B Minus.D
  constructor
  · ring
  constructor <;> ring

theorem data : Minus.Data U V W := by
  have nz : ∀ z ∈ H, U z ≠ 0 ∧ V z ≠ 0 ∧ W z ≠ 0 :=
    fun z hz => ⟨GeoEight1.Minus.un z hz, GeoEight1.Minus.vn z hz, GeoEight1.Minus.wn z hz⟩
  obtain ⟨u,v,w,a,b,c,e⟩ := series
  exact ⟨holoU, holoV, holoW, nz, fun z _ => U_eq z,
    fun z _ => ⟨transU z, rfl, transW z⟩,
    fun z hz => ⟨invU z hz, invV z hz, invW z hz⟩,
    ⟨u,v,w,a,b,c,Solutions.extend nz e,e⟩⟩

end
end Arche.Lessons.Astra.GeoEight2.ConcreteMinus
