import Mathlib
import Arche.Lessons.ExplicitFormula.Zeros

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Interp
noncomputable section

open Set Filter Complex Bornology Metric
open scoped Topology

/-- Write the power of the log as a second exponential with real log,
so that no choices of branches are needed on the rectangle. -/
def weighted (f : ℂ → ℂ) (s : ℂ) (L : ℝ) (w : ℂ) :=
  f w * exp ((w - s)^2) * exp (Real.log L * (w - s))

lemma norm_weighted (f : ℂ → ℂ) (s w : ℂ) {L : ℝ} (hL : 0 < L)
    (diff : |w.re - s.re| ≤ 1) :
    ‖weighted f s L w‖ ≤ ‖f w‖ * Real.exp 1 * Real.exp (-(w.im - s.im)^2) *
      L ^ (w.re - s.re) := by
  have sq : (w.re - s.re)^2 ≤ 1 := by nlinarith [sq_abs (w.re-s.re),abs_nonneg (w.re-s.re)]
  rw [weighted,norm_mul,norm_mul,norm_exp,norm_exp,Real.rpow_def_of_pos hL]
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_re, mul_assoc ‖f w‖ (Real.exp 1),
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp,pow_two,mul_re,sub_re,sub_im]
  nlinarith

lemma decay {t : ℝ} (ht : 16 ≤ t) :
    Real.log t * Real.log t * Real.exp (-(t/2)^2) ≤ 4 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have l := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
  have z := Real.log_nonneg (show 1 ≤ t by linarith)
  nlinarith [Real.add_one_le_exp ((t/2)^2)]

/-- A maximum-modulus argument valid on rectangles at both positive
and negative heights. -/
theorem rectangle (f : ℂ → ℂ) {δ A B : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (ha : 0 < A) (hb : 0 < B)
    (hol : ∀ w : ℂ, 1/2+δ ≤ w.re → w.re ≤ 1+δ → 8 ≤ |w.im| → DifferentiableAt ℂ f w)
    (rough : ∀ w : ℂ, 1/2+δ ≤ w.re → w.re ≤ 1+δ → 8 ≤ |w.im| → ‖f w‖ ≤ A * Real.log |w.im|)
    (right : ∀ w : ℂ, 1+δ ≤ w.re → ‖f w‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1/2+2*δ ≤ s.re → s.re ≤ 2 → 16 ≤ |s.im| →
      ‖f s‖ ≤ C * Real.log |s.im| ^ (1-δ) := by
  let C := (8*A+B) * Real.exp 1
  have ex := Real.exp_pos 1
  have c1 : B ≤ C := by unfold C; nlinarith [Real.add_one_le_exp 1]
  have c2 : B * Real.exp 1 ≤ C := by unfold C; nlinarith
  have c3 : 8*A * Real.exp 1 ≤ C := by unfold C; nlinarith
  have c4 : 2*A * Real.exp 1 ≤ C := by nlinarith
  refine ⟨C,hb.trans_le c1,fun s hs _ ht => ?_⟩
  let t := |s.im|
  let L := Real.log t
  have t0 : 0 < t := by unfold t; linarith
  have l1 : 1 ≤ L := by
    rw [show L = Real.log t from rfl,Real.le_log_iff_exp_le t0]
    exact (show Real.exp 1 ≤ 16 by linarith [Real.exp_one_lt_d9]).trans ht
  have l0 : 0 < L := by linarith
  have large : 1 ≤ L ^ (1-δ) := Real.one_le_rpow l1 (by linarith)
  have cp : 0 < C := hb.trans_le c1
  have cle : C ≤ C * L ^ (1-δ) := le_mul_of_one_le_right cp.le large
  by_cases sr : 1+δ ≤ s.re
  · exact (right s sr).trans (c1.trans cle)
  let a := 1/2 + δ
  let b := 1 + δ
  let u := s.im - t / 2
  let v := s.im + t / 2
  have ab : a < b := by unfold a b; linarith
  have uv : u < v := by unfold u v; linarith
  let U := Ioo a b ×ℂ Ioo u v
  have cl : closure U = Icc a b ×ℂ Icc u v := by
    rw [show U = Ioo a b ×ℂ Ioo u v from rfl,closure_reProdIm,closure_Ioo ab.ne,closure_Ioo uv.ne]
  have im {w : ℂ} (hw : w.im ∈ Icc u v) : 8 ≤ |w.im| ∧ |w.im| ≤ t^2 := by
    have d : |w.im - s.im| ≤ t/2 := abs_le.mpr
      ⟨by linarith [show s.im - t/2 ≤ w.im from hw.1], by linarith [show w.im ≤ s.im+t/2 from hw.2]⟩
    have tt : 16 ≤ t := ht
    have h1 : t - |w.im| ≤ t/2 := by
      rw [← abs_sub_comm] at d
      exact (abs_sub_abs_le_abs_sub _ _).trans d
    have h2 : |w.im| - t ≤ t/2 := (abs_sub_abs_le_abs_sub _ _).trans d
    constructor <;> nlinarith
  have diff : DiffContOnCl ℂ (weighted f s L) U := by
    apply DifferentiableOn.diffContOnCl
    rw [cl]
    intro w hw
    have h := hol w hw.1.1 hw.1.2 (im hw.2).1
    apply DifferentiableAt.differentiableWithinAt
    unfold weighted
    fun_prop
  suffices bound : ‖weighted f s L s‖ ≤ C * L ^ (1-δ) by simpa [weighted,L,t] using bound
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo a b).reProdIm (isBounded_Ioo u v)) diff
  · intro w hw
    have inside : w ∈ Icc a b ×ℂ Icc u v := cl ▸ (frontier_subset_closure hw : w ∈ closure U)
    have h1 : 1/2+δ ≤ w.re := inside.1.1
    have h2 : w.re ≤ 1+δ := inside.1.2
    have hi := im inside.2
    have bound : ‖f w‖ ≤ 2*A*L := by
      refine (rough w h1 h2 hi.1).trans ?_
      have h := Real.log_le_log (show 0 < |w.im| by linarith [hi.1]) hi.2
      rw [Real.log_pow] at h
      push_cast at h
      unfold L
      nlinarith
    have we := norm_weighted f s w l0 (abs_le.mpr ⟨by linarith, by linarith⟩)
    have weak : ‖weighted f s L w‖ ≤ ‖f w‖ * Real.exp 1 * L ^ (w.re-s.re) := by
      refine we.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))) (by positivity)
    rw [frontier_reProdIm,closure_Ioo ab.ne,
      closure_Ioo uv.ne,frontier_Ioo ab,frontier_Ioo uv] at hw
    rcases hw with horiz | vert
    · have eq : (w.im-s.im)^2 = (t/2)^2 := by
        rcases (show w.im = u ∨ w.im = v from horiz.2) with h | h <;> rw [h] <;> simp only [u,v] <;> ring
      rw [eq] at we
      have lmax : L ^ (w.re-s.re) ≤ L := Real.rpow_le_self_of_one_le l1 (by linarith)
      refine we.trans (le_trans ?_ (c3.trans cle))
      calc
        _ ≤ (2*A*L) * Real.exp 1 * Real.exp (-(t/2)^2) * L := by gcongr
        _ = 2*A * Real.exp 1 * (L*L * Real.exp (-(t/2)^2)) := by ring
        _ ≤ 2*A * Real.exp 1 * 4 := mul_le_mul_of_nonneg_left (decay ht) (by positivity)
        _ = _ := by ring
    · rcases (show w.re = a ∨ w.re = b from vert.1) with l | r
      · have ll : 1 + (w.re-s.re) ≤ 1-δ := by unfold a at l; linarith
        refine weak.trans ?_
        calc
          _ ≤ 2*A*L * Real.exp 1 * L ^ (w.re-s.re) := by gcongr
          _ = 2*A * Real.exp 1 * L ^ (1+(w.re-s.re)) := by
            rw [Real.rpow_add l0, Real.rpow_one]; ring
          _ ≤ C * L ^ (1-δ) := mul_le_mul c4 (Real.rpow_le_rpow_of_exponent_le l1 ll)
            (by positivity) cp.le
      · have rr : w.re-s.re ≤ 1-δ := by linarith
        refine weak.trans ?_
        exact mul_le_mul ((mul_le_mul_of_nonneg_right (right w (le_of_eq r.symm)) ex.le).trans c2)
          (Real.rpow_le_rpow_of_exponent_le l1 rr) (by positivity) cp.le
  · change s ∈ closure U
    rw [cl]
    exact ⟨⟨by unfold a; linarith,le_of_not_ge sr⟩,⟨by unfold u; linarith,by unfold v; linarith⟩⟩

local notation "ζ" => riemannZeta

lemma right_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : ℂ, 1 + δ ≤ w.re → ‖deriv ζ w / ζ w‖ ≤ B := by
  let a := 1 + δ
  let b := fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ a
  have C := (Arche.Lessons.AnalyticPrimes.Zeta.certificate (s := a)
    (by rw [ofReal_re]; unfold a; linarith)).2.2.2.2.2
  have S : Summable b := by
    refine C.1.norm.congr fun n => ?_
    unfold b
    rw [norm_div, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [norm_natCast_cpow_of_pos hn,ofReal_re]
  refine ⟨|∑' n, b n| + 1,by positivity,fun w hw => ?_⟩
  have Cw := (Arche.Lessons.AnalyticPrimes.Zeta.certificate (s := w) (by linarith)).2.2.2.2.2
  rw [← norm_neg, ← neg_div, Cw.2]
  refine le_trans (tsum_of_norm_bounded S.hasSum ?_) (by linarith [le_abs_self (∑' n, b n)])
  intro n
  unfold b
  rw [norm_div, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [norm_natCast_cpow_of_pos hn]
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    (Real.rpow_le_rpow_of_exponent_le n1 hw)

open Arche.Lessons.ExplicitFormula Zeros

lemma zeta_ne (rh : ∀ ρ ∈ strip, ρ.re = 1/2) {s : ℂ} (hs : 1/2 < s.re) : ζ s ≠ 0 := by
  rcases le_or_gt 1 s.re with h|h
  · exact riemannZeta_ne_zero_of_one_le_re h
  · exact fun hz => hs.ne (rh s ⟨hz,by linarith,h⟩).symm

lemma rough_bound (rh : ∀ ρ ∈ strip, ρ.re = 1/2) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    ∃ A : ℝ, 0 < A ∧ ∀ w : ℂ, 1/2+δ ≤ w.re → w.re ≤ 1+δ → 8 ≤ |w.im| →
      ‖deriv ζ w / ζ w‖ ≤ A * Real.log |w.im| := by
  obtain ⟨C,c,h⟩ := high
  refine ⟨C + C/δ,by positivity,fun w hw hw' hi => ?_⟩
  obtain ⟨count,err⟩ := h w.im hi
  let S := ∑ ρ ∈ near w.im, (ord ρ : ℂ) / (w-ρ)
  have bound : ‖S‖ ≤ C * Real.log |w.im| / δ := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (div_le_div_of_nonneg_right count hd.le))
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have d : δ ≤ ‖w-ρ‖ := by
      apply le_trans _ (re_le_norm _)
      rw [sub_re, rh ρ (memNear.mp hρ).1]
      linarith
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd d
  have residual : ‖deriv ζ w / ζ w - S‖ ≤ C * Real.log |w.im| :=
    err w rfl (zeta_ne rh (by linarith)) (by linarith) (by linarith)
  calc
    _ ≤ ‖deriv ζ w / ζ w - S‖ + ‖S‖ := norm_le_norm_sub_add _ _
    _ ≤ C * Real.log |w.im| + C * Real.log |w.im| / δ := add_le_add residual bound
    _ = _ := by ring

/-- Step 3 of nt.explicit.mobius-sums. -/
theorem interp (rh : ∀ ρ ∈ strip, ρ.re = 1/2) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1/2+2*δ ≤ s.re → s.re ≤ 2 → 16 ≤ |s.im| →
      ‖deriv ζ s / ζ s‖ ≤ C * Real.log |s.im| ^ (1-δ) := by
  obtain ⟨A,ha,rough⟩ := rough_bound rh hd hd'
  obtain ⟨B,hb,right⟩ := right_bound hd
  refine rectangle (fun s => deriv ζ s / ζ s) hd hd' ha hb ?_ rough right
  intro w hw _ hi
  have a := Symmetry.zAnalytic (s := w) (by rintro rfl; norm_num at hi)
  exact a.deriv.differentiableAt.div a.differentiableAt (zeta_ne rh (by linarith))

end
end Arche.Lessons.Astra.NtExplicit1.Interp
