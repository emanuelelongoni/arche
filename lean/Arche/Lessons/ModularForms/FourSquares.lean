import Mathlib
import Arche.Lessons.ModularForms.FourSquaresQuotient

open UpperHalfPlane hiding I
open ModularForm ModularGroup Complex EisensteinSeries
open scoped Real MatrixGroups
namespace Arche.Lessons.ModularForms.FourSquares
open HalfPlane (HP)
open FourSquaresTheta (θ r4 up)
open FourSquaresEisenstein FourSquaresQuotient Filter Topology
noncomputable section

open Finset in
/-- nt.modforms.four-squares.proof, step 5. Remove the multiples of four
by the bijection d ↦ 4d. -/
theorem coefficient (n : ℕ) (hn : 0 < n) :
    8 * sigma n - (if 4 ∣ n then 32 * sigma (n/4) else 0) =
      8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, (d : ℤ) := by
  have split := sum_filter_add_sum_filter_not n.divisors (fun d => 4 ∣ d) (fun d => (d : ℤ))
  change _ + _ = sigma n at split
  by_cases h : 4 ∣ n
  · rw [ite_eq_left h]
    obtain ⟨m,rfl⟩ := h
    have hm : m ≠ 0 := by omega
    have eq : ((4*m).divisors.filter fun d => 4 ∣ d) =
        m.divisors.image (fun d => 4*d) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,mem_image]
      constructor
      · rintro ⟨⟨hd,_⟩,k,rfl⟩
        exact ⟨k,⟨(Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hd),hm⟩,rfl⟩
      · rintro ⟨k,⟨hk,_⟩,rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left _ hk,hn.ne'⟩,dvd_mul_right _ _⟩
    rw [eq,sum_image (by intro a _ b _ e; dsimp at e; omega)] at split
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    simp only [Nat.cast_mul,Nat.cast_ofNat,← mul_sum] at split
    unfold sigma at *
    linarith
  · have empty : (n.divisors.filter fun d => 4 ∣ d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨a,b⟩ := mem_filter.mp hd
      exact h (dvd_trans b (Nat.mem_divisors.mp a).1)
    rw [empty,sum_empty,zero_add] at split
    rw [ite_eq_right h,sub_zero,split]

/-! The coefficients. -/

/-- The coefficients of `E` in the powers of `e^(πiz)`. -/
def b (n : ℕ) : ℂ := (4 * (if 4 ∣ n then a (n/4) else 0) - a n)/3

/-- nt.modforms.four-squares.proof, step 5: the expansion of `E`. -/
lemma E_sum {z : ℂ} (hz : 0 < z.im) : HasSum (fun n => b n * cexp (π*I*z)^n) (E z) := by
  have s1 := F_sum (z := z/2) (by simpa using hz)
  rw [show 2*π*I*(z/2) = π*I*z by ring] at s1
  have s2 := F_sum (z := 2*z) (by simpa using hz)
  have i : Function.Injective fun m : ℕ => 4*m := fun x y h => by simpa using h
  have s3 : HasSum (fun n : ℕ => (if 4 ∣ n then a (n/4) else 0) * cexp (π*I*z)^n) (F (2*z)) := by
    refine (i.hasSum_iff fun n hn => ?_).mp ?_
    · rw [ite_eq_right, zero_mul]
      rintro ⟨k,rfl⟩
      exact hn ⟨k,rfl⟩
    · refine Eq.mp ?_ s2
      congr 1
      funext m
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left m (by decide : 0 < 4)]
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
      congr 2; push_cast; ring
  refine Eq.mp ?_ (((s3.mul_left 4).sub s1).div_const 3)
  congr 1
  funext n
  rw [b]; ring

lemma b_eq (n : ℕ) (hn : 0 < n) :
    b n = ((8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, (d : ℤ) : ℤ) : ℂ) := by
  have an : a n = -24 * (sigma n : ℂ) := by simp [a, hn.ne']
  rw [← coefficient n hn, b, an]
  by_cases q : 4 ∣ n
  · have : n/4 ≠ 0 := by omega
    simp only [q, ite_true, a, this, ite_false]
    push_cast; ring
  · simp only [q, ite_false]
    push_cast; ring

/-- nt.modforms.four-squares.proof. For `n ≥ 1` the number of the representations of `n` as a sum
of four squares is `8` times the sum of the divisors of `n` that are not divisible by `4`. -/
theorem fourSquares (n : ℕ) (hn : 1 ≤ n) :
    r4 n = 8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, d := by
  let f : ℍ → ℂ := fun z => θ z^4
  have par (z : ℍ) : Function.Periodic.qParam 2 z = cexp (π*I*z) := by
    rw [Function.Periodic.qParam]; congr 1; push_cast; ring
  have h1 (z : ℍ) : HasSum (fun n : ℕ => (r4 n : ℂ) • Function.Periodic.qParam 2 z^n) (f z) := by
    simp only [par, smul_eq_mul]
    exact FourSquaresTheta.θ_four z.im_pos
  have h2 (z : ℍ) : HasSum (fun n : ℕ => b n • Function.Periodic.qParam 2 z^n) (f z) := by
    simp only [par, smul_eq_mul, f, ← E_eq z.im_pos]
    exact E_sum z.im_pos
  have per : Function.Periodic (f ∘ ofComplex) (2:ℝ) := by
    intro z
    by_cases hz : 0 < z.im
    · have hz' : 0 < (z + (2:ℝ)).im := by simpa using hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz', f]
      push_cast
      rw [FourSquaresTheta.θ_two]
    · have hz' : (z + (2:ℝ)).im ≤ 0 := by simpa using not_lt.mp hz
      simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos hz']
  have hol : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (FourSquaresTheta.θ_holo.pow 4).congr fun z hz => ?_
    simp [f, ofComplex_apply_of_im_pos hz]
  have bdd : IsBoundedAtImInfty f :=
    (tendsto_atImInfty_of_hasSum_qExpansion two_pos h1).isBigO_one ℝ
  have an := analyticAt_cuspFunction_zero two_pos per hol bdd
  have u := (qExpansion_coeff_unique two_pos an h1 n).trans
    (qExpansion_coeff_unique two_pos an h2 n).symm
  rw [b_eq n hn] at u
  have v : (r4 n : ℤ) = 8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, (d : ℤ) := by exact_mod_cast u
  apply Nat.cast_injective (R := ℤ)
  rw [v]
  push_cast
  rfl

end
end Arche.Lessons.ModularForms.FourSquares
