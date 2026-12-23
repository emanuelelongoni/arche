import Mathlib
import Arche.Lessons.ArithmeticFunctions.HarmonicSum
import Arche.Lessons.ArithmeticFunctions.ReciprocalSquares

namespace Arche.Lessons.ArithmeticFunctions.SquarefreeDensity
open Finset Filter HarmonicSum ReciprocalSquares
open scoped Topology
noncomputable section

def Q (x : ℝ) := #((Icc 1 ⌊x⌋₊).filter Squarefree)

lemma indicator {n : ℕ} {x : ℝ} (hn : 1 ≤ n) (nx : n ≤ ⌊x⌋₊) (hx : 1 ≤ x) :
    ∑ d ∈ Icc 1 ⌊√x⌋₊ with d^2 ∣ n, mu d = if Squarefree n then 1 else 0 := by
  obtain ⟨m,a,e,sa⟩ := exists_sq_mul_squarefree n
  have nz : n ≠ 0 := by omega
  have mz : m ≠ 0 := by intro h; simp [h] at e; exact nz e.symm
  have az : a ≠ 0 := by intro h; simp [h] at e; exact nz e.symm
  have factors : n.factorization = 2 • m.factorization + a.factorization := by
    rw [← e,Nat.factorization_mul (pow_ne_zero _ mz) az,Nat.factorization_pow]
  have iffD (d : ℕ) (hd : d ≠ 0) : d^2 ∣ n ↔ d ∣ m := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hd) nz,
      ← Nat.factorization_le_iff_dvd hd mz, factors,Nat.factorization_pow]
    constructor
    · intro h p
      have l := h p
      have u := (Nat.squarefree_iff_factorization_le_one az).mp sa p
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at l
      omega
    · intro h p
      have l := h p
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
      omega
  have eq : (Icc 1 ⌊√x⌋₊).filter (fun d => d^2 ∣ n) = m.divisors := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · exact fun h => ⟨(iffD d (by omega)).mp h.2,mz⟩
    · intro h
      have p := Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero mz)
      have dv := (iffD d p.ne').mpr h.1
      refine ⟨⟨p,Nat.le_floor ((Real.le_sqrt (by positivity) (by linarith)).mpr ?_)⟩,dv⟩
      have b := (Nat.le_of_dvd hn dv).trans nx
      exact le_trans (by exact_mod_cast b : (d:ℝ)^2 ≤ ⌊x⌋₊) (Nat.floor_le (by linarith))
  have sf : Squarefree n ↔ m = 1 := by
    constructor
    · intro h
      exact Nat.isUnit_iff.mp (h m (by rw [← e,← pow_two]; exact dvd_mul_right _ _))
    · intro h
      rw [← e,h]; simpa using sa
  simp only [eq,cancel,sf]

lemma formula {x : ℝ} (hx : 1 ≤ x) :
    (Q x : ℝ) = ∑ d ∈ Icc 1 ⌊√x⌋₊, mu d * ⌊x/(d:ℝ)^2⌋₊ := by
  calc
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ d ∈ Icc 1 ⌊√x⌋₊, if d^2 ∣ n then mu d else 0 := by
      simp_rw [← sum_filter]
      rw [Q,← sum_boole]
      apply sum_congr rfl
      intro n hn
      exact (indicator (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hx).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      have p := (mem_Icc.mp hd).1
      rw [← sum_filter,sum_const,multiples _ _ (pow_pos p _),nsmul_eq_mul,mul_comm,
        ← Nat.cast_pow, Nat.floor_div_natCast]

lemma rounded {x : ℝ} (hx : 1 ≤ x) :
    |(Q x : ℝ) - x * P w ⌊√x⌋₊| ≤ √x := by
  rw [formula hx,P,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ _d ∈ Icc 1 ⌊√x⌋₊, (1:ℝ) := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
      intro d _
      have p : 0 ≤ x := by linarith
      let t := x/(d:ℝ)^2
      have l := Nat.floor_le (show 0 ≤ t by unfold t; positivity)
      have u := Nat.lt_floor_add_one t
      rw [show mu d * ⌊x/(d:ℝ)^2⌋₊ - x*w d = mu d * ((⌊t⌋₊:ℝ)-t) by
        unfold t w z; ring, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le d)).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
    _ ≤ _ := by simpa [Nat.card_Icc] using Nat.floor_le (Real.sqrt_nonneg x)

lemma error {x : ℝ} (hx : 1 ≤ x) : |(Q x : ℝ) - x/Z| ≤ 3*√x := by
  let N := ⌊√x⌋₊
  have hn : 1 ≤ N := floorOne (Real.one_le_sqrt.mpr hx)
  have p : (1:ℝ) ≤ N := by exact_mod_cast hn
  have t := muTail hn
  rw [evaluation,abs_sub_comm] at t
  have u := mul_le_mul_of_nonneg_left t (by linarith : 0 ≤ x)
  have b : x*(1/(N:ℝ)) ≤ 2*√x := by
    rw [mul_one_div, div_le_iff₀ (by linarith : (0:ℝ) < N)]
    have l : √x < (N:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x),Real.sqrt_nonneg x]
  have v := u.trans b
  rw [← abs_of_nonneg (by linarith : 0 ≤ x), ← abs_mul, mul_sub,mul_one_div,abs_of_nonneg (by linarith : 0 ≤ x)] at v
  exact (abs_sub_le _ (x*P w N) _).trans ((add_le_add (rounded hx) v).trans (by linarith))

/-- nt.functions.squarefree-density.proof, including convergence of the proportion. -/
theorem density :
    (∀ x : ℝ, 1 ≤ x → (Q x : ℝ) = ∑ d ∈ Icc 1 ⌊√x⌋₊, mu d * ⌊x/(d:ℝ)^2⌋₊) ∧
    (∀ x : ℝ, 1 ≤ x → |(Q x : ℝ) - x/Z| ≤ 3*√x) ∧
    Tendsto (fun x : ℝ => (Q x : ℝ)/x) atTop (𝓝 (1/Z)) := by
  refine ⟨fun _ => formula,fun _ => error,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ ((tendsto_const_nhds (x := (3:ℝ))).div_atTop Real.tendsto_sqrt_atTop)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have p : 0 < x := by linarith
  rw [Real.norm_eq_abs, div_sub' p.ne',mul_one_div,abs_div,abs_of_pos p]
  refine (div_le_div_of_nonneg_right (error hx) p.le).trans ?_
  rw [div_le_div_iff₀ p (by positivity)]
  nlinarith [Real.sq_sqrt p.le]

end
end Arche.Lessons.ArithmeticFunctions.SquarefreeDensity
