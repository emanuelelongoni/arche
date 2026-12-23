import Mathlib
import Arche.Lessons.ArithmeticFunctions.HarmonicSum
import Arche.Lessons.ArithmeticFunctions.ReciprocalSquares

namespace Arche.Lessons.ArithmeticFunctions.CoprimePairs
open Finset Filter HarmonicSum ReciprocalSquares
open scoped Topology
noncomputable section

def C (N : ℕ) := #((box N).filter fun p => Nat.Coprime p.1 p.2)

lemma formula (N : ℕ) :
    (C N : ℝ) = ∑ d ∈ Icc 1 N, mu d * ((N/d:ℕ):ℝ)^2 := by
  calc
    _ = ∑ p ∈ box N, ∑ d ∈ Icc 1 N,
        if d ∣ p.1 ∧ d ∣ p.2 then mu d else 0 := by
      rw [C,← sum_boole]
      apply sum_congr rfl
      rintro ⟨i,j⟩ hp
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      obtain ⟨ip,iN⟩ := mem_Icc.mp hi
      have g := Nat.gcd_pos_of_pos_left j ip
      have e : (Icc 1 N).filter (fun d => d ∣ i ∧ d ∣ j) = (Nat.gcd i j).divisors := by
        ext d
        simp only [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_gcd_iff]
        exact ⟨fun h => ⟨h.2,g.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 ip,
          (Nat.le_of_dvd ip h.1.1).trans iN⟩,h.1⟩⟩
      simp only [← sum_filter,e,cancel,Nat.Coprime]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have e : (box N).filter (fun p => d ∣ p.1 ∧ d ∣ p.2) =
          (Icc 1 N).filter (d ∣ ·) ×ˢ (Icc 1 N).filter (d ∣ ·) := by
        ext p
        simp only [ReciprocalSquares.box,mem_product,mem_filter]
        tauto
      rw [← sum_filter,e,sum_const,card_product,multiples _ _ (mem_Icc.mp hd).1,
        nsmul_eq_mul,Nat.cast_mul,pow_two,mul_comm]

lemma ten : C 10 = 63 := by
  have num : ∑ d ∈ Icc 1 10, ArithmeticFunction.moebius d * ((10/d:ℕ):ℤ)^2 = 63 := by
    decide +kernel
  have e := formula 10
  unfold mu at e
  have q := congrArg (Int.cast : ℤ → ℝ) num
  push_cast at q
  exact_mod_cast e.trans q

lemma floorSq {t : ℝ} (p : 0 ≤ t) : |(⌊t⌋₊:ℝ)^2 - t^2| ≤ 2*t := by
  have u := Nat.floor_le p
  have v := Nat.lt_floor_add_one t
  have e : t^2 - (⌊t⌋₊:ℝ)^2 = (t-⌊t⌋₊)*(t+⌊t⌋₊) := by ring
  have l := mul_le_mul_of_nonneg_right (show t-(⌊t⌋₊:ℝ) ≤ 1 by linarith)
    (show 0 ≤ t+(⌊t⌋₊:ℝ) by positivity)
  exact abs_le.mpr ⟨by linarith, by nlinarith⟩

lemma error {N : ℕ} (hn : 1 ≤ N) :
    |(C N : ℝ) - (N:ℝ)^2/Z| ≤ N*(3+2*Real.log N) := by
  have p : 0 < (N:ℝ) := by exact_mod_cast hn
  have round : |(C N : ℝ) - (N:ℝ)^2 * P w N| ≤ 2*N*(1+Real.log N) := by
    rw [formula,P,mul_sum,← sum_sub_distrib]
    calc
      _ ≤ ∑ d ∈ Icc 1 N, 2*(N:ℝ)*(1/d) := by
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
        intro d _
        have eq : ⌊(N:ℝ)/d⌋₊ = N/d := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
        rw [← eq,show mu d * (⌊(N:ℝ)/d⌋₊:ℝ)^2 - (N:ℝ)^2*w d =
          mu d * ((⌊(N:ℝ)/d⌋₊:ℝ)^2 - ((N:ℝ)/d)^2) by unfold w z; rw [div_pow]; ring,
          abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (mu_le d)).trans ?_
        convert floorSq (t := (N:ℝ)/d) (by positivity) using 1
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have u := (simple (x := N) (by exact_mod_cast hn)).2
        rw [H,Nat.floor_natCast] at u
        exact mul_le_mul_of_nonneg_left u (by positivity)
  have tail := muTail hn
  rw [evaluation,abs_sub_comm] at tail
  have rest : |(N:ℝ)^2*P w N - (N:ℝ)^2/Z| ≤ N := by
    rw [← mul_one_div ((N:ℝ)^2), ← mul_sub, abs_mul,abs_of_nonneg (sq_nonneg (N:ℝ))]
    refine (mul_le_mul_of_nonneg_left tail (sq_nonneg _)).trans ?_
    field_simp
    exact le_rfl
  exact (abs_sub_le _ ((N:ℝ)^2*P w N) _).trans ((add_le_add round rest).trans (by linarith))

/-- x.nt.functions.coprime-pairs.solution. Count ordered pairs by common divisors. -/
theorem pairs :
    (∀ N : ℕ, 1 ≤ N → (C N : ℝ) = ∑ d ∈ Icc 1 N, mu d * ((N/d:ℕ):ℝ)^2) ∧
    C 10 = 63 ∧ (∀ N : ℕ, 1 ≤ N → |(C N : ℝ) - (N:ℝ)^2/Z| ≤ N*(3+2*Real.log N)) ∧
    Tendsto (fun N : ℕ => (C N : ℝ)/(N:ℝ)^2) atTop (𝓝 (1/Z)) := by
  refine ⟨fun N _ => formula N,ten,fun _ => error,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have natLim := tendsto_natCast_atTop_atTop (R := ℝ)
  have ll : Tendsto (fun N : ℕ => Real.log N / (N:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp natLim
  have lim := ((tendsto_const_nhds (x := (3:ℝ))).div_atTop natLim).add (ll.const_mul 2)
  rw [mul_zero,add_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [eventually_ge_atTop 1] with N hn
  have p : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, div_sub' (by positivity : (N:ℝ)^2 ≠ 0),mul_one_div,
    abs_div,abs_of_nonneg (sq_nonneg (N:ℝ))]
  refine (div_le_div_of_nonneg_right (error hn) (sq_nonneg _)).trans ?_
  field_simp
  linarith

end
end Arche.Lessons.ArithmeticFunctions.CoprimePairs
