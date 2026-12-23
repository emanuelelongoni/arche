import Mathlib
import Arche.Lessons.ArithmeticFunctions.HarmonicSum

namespace Arche.Lessons.ArithmeticFunctions.DivisorAverage
open Finset HarmonicSum
noncomputable section

def D (N : ℕ) := ∑ n ∈ Icc 1 N, n.divisors.card
def cols (N K : ℕ) := ∑ d ∈ Icc 1 K, N/d

lemma byMultiples (N : ℕ) : D N = cols N N := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then 1 else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨p,q⟩ := mem_Icc.mp hn
      have e : n.divisors = (Icc 1 N).filter (· ∣ n) := by
        ext d
        simp only [Nat.mem_divisors,mem_filter,mem_Icc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 p,(Nat.le_of_dvd p h.1).trans q⟩,h.1⟩,
          fun h => ⟨h.2,by omega⟩⟩
      rw [e, ← sum_filter]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      simpa using multiples N d (mem_Icc.mp hd).1

lemma rounding {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x * H y - y ≤ cols ⌊x⌋₊ ⌊y⌋₊ ∧ (cols ⌊x⌋₊ ⌊y⌋₊ : ℝ) ≤ x * H y := by
  have pos : 0 ≤ x → ∀ i : ℕ, (⌊x⌋₊ / i : ℕ) ≤ x * (1/(i:ℝ)) := by
    intro hx i
    rw [← Nat.floor_div_natCast,mul_one_div]
    exact Nat.floor_le (by positivity)
  have lo : ∀ i : ℕ, x * (1/(i:ℝ)) - 1 ≤ (⌊x⌋₊ / i : ℕ) := by
    intro i
    rw [← Nat.floor_div_natCast,mul_one_div]
    linarith [Nat.lt_floor_add_one (x/i)]
  unfold H h cols
  push_cast
  rw [mul_sum]
  constructor
  · have l := sum_le_sum (s := Icc 1 ⌊y⌋₊) (fun i _ => lo i)
    rw [sum_sub_distrib,sum_const,Nat.card_Icc] at l
    simp only [Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at l
    linarith [Nat.floor_le (by linarith : 0 ≤ y)]
  · exact sum_le_sum fun i _ => pos (by linarith) i

/-- nt.functions.divisor-average.proof. Count by divisor and remove the floors. -/
theorem average {x : ℝ} (hx : 1 ≤ x) :
    D ⌊x⌋₊ = ∑ d ∈ Icc 1 ⌊x⌋₊, ⌊x/d⌋₊ ∧
    |(D ⌊x⌋₊ : ℝ) - x * Real.log x| ≤ x ∧
    |(D ⌊x⌋₊ : ℝ)/x - Real.log x| ≤ 1 := by
  rw [byMultiples]
  refine ⟨by simp only [cols,Nat.floor_div_natCast],?_⟩
  obtain ⟨a,b⟩ := rounding hx hx
  obtain ⟨l,u⟩ := simple hx
  have p : 0 < x := by linarith
  have e : |(cols ⌊x⌋₊ ⌊x⌋₊ : ℝ) - x * Real.log x| ≤ x :=
    abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  refine ⟨e,?_⟩
  rw [div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  simpa [mul_comm] using e

def point (N i j : ℕ) : ℕ := if i*j ≤ N then 1 else 0

lemma column {N i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Icc 1 N, point N i j = N/i := by
  have e : (Icc 1 N).filter (fun j => i*j ≤ N) = Icc 1 (N/i) := by
    ext j
    simp only [mem_filter,mem_Icc,Nat.le_div_iff_mul_le hi,mul_comm j i]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left j hi).trans h.2⟩,h.2⟩⟩
  unfold point
  rw [← sum_filter,e]
  simp [Nat.card_Icc]

lemma cut {N K : ℕ} (h : K^2 ≤ N) (u : N < (K+1)^2) :
    D N + K^2 = 2 * cols N K := by
  have kn : K ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) K).trans h
  let band := fun i j => if i ≤ K then point N i j else 0
  have small : (Icc 1 N).filter (· ≤ K) = Icc 1 K := by ext; simp; omega
  have strip : ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, band i j = cols N K := by
    unfold band
    simp_rw [← ite_sum_zero]
    rw [← sum_filter,small]
    exact sum_congr rfl fun _ hi => column (mem_Icc.mp hi).1
  have square : ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
      (if i ≤ K then (if j ≤ K then 1 else 0) else 0 : ℕ) = K^2 := by
    simp_rw [← ite_sum_zero]
    rw [← sum_filter,small,← sum_filter,small]
    simp [Nat.card_Icc,pow_two]
  have all : ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, point N i j = D N := by
    rw [byMultiples]
    exact sum_congr rfl fun _ hi => column (mem_Icc.mp hi).1
  have flip : ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, band j i = cols N K := by
    rw [sum_comm]; exact strip
  rw [← all,← square,two_mul,← strip]
  conv_rhs => rhs; rw [strip,← flip]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have both : i ≤ K → j ≤ K → i*j ≤ N := fun a b =>
    (Nat.mul_le_mul a b).trans (by rwa [← pow_two])
  have large : K < i → K < j → N < i*j := fun a b =>
    u.trans_le (by rw [pow_two]; exact Nat.mul_le_mul a b)
  simp only [band,point,mul_comm j i]
  split_ifs <;> omega

/-- nt.functions.divisor-average-hyperbola.proof. Two strips meet in a square. -/
theorem hyperbola {x : ℝ} (hx : 1 ≤ x) :
    |(D ⌊x⌋₊ : ℝ) - x * Real.log x - (2*gamma-1)*x| ≤ 6*√x := by
  let y := √x
  have hy : 1 ≤ y := Real.one_le_sqrt.mpr hx
  have py : 0 < y := by linarith
  have sq : y^2 = x := Real.sq_sqrt (by linarith)
  have f := Nat.floor_le py.le
  have g := Nat.lt_floor_add_one y
  have small : ⌊y⌋₊^2 ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith
  have large : ⌊x⌋₊ < (⌊y⌋₊+1)^2 := by
    apply Nat.floor_lt (by linarith : 0 ≤ x) |>.mpr
    push_cast
    nlinarith
  have count : (D ⌊x⌋₊ : ℝ) + (⌊y⌋₊:ℝ)^2 = 2 * cols ⌊x⌋₊ ⌊y⌋₊ := by
    exact_mod_cast cut small large
  obtain ⟨l,u⟩ := rounding hx hy
  have r₂ : 0 ≤ x - (⌊y⌋₊:ℝ)^2 ∧ x - (⌊y⌋₊:ℝ)^2 ≤ 2*y := by
    constructor <;> nlinarith [sq_nonneg ((⌊y⌋₊:ℝ)-(y-1))]
  have r : |(D ⌊x⌋₊ : ℝ) - (2*x*H y - x)| ≤ 2*y :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have logeq : Real.log x = 2*Real.log y := by
    rw [← sq,Real.log_pow]; norm_num
  have err := mul_le_mul_of_nonneg_left (estimate hy) (show 0 ≤ 2*x by linarith)
  rw [show 2*x*(2/y) = 4*y by field_simp; nlinarith] at err
  obtain ⟨v,w⟩ := abs_le.mp r
  obtain ⟨s,t⟩ := abs_le.mp (show |2*x*(H y - Real.log y - gamma)| ≤ 4*y by
    rwa [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2*x)])
  change _ ≤ 6*y
  rw [logeq]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- nt.functions.eg-divisor-average. Exact divisor sums and short hyperbola counts. -/
theorem examples :
    D 10 = 27 ∧ 2 * cols 10 3 - 3^2 = 27 ∧ cols 10 10 = 27 ∧
    D 100 = 482 ∧ cols 100 10 = 291 ∧ 2 * cols 100 10 - 10^2 = 482 ∧
    (D 100 : ℝ)/100 = 4.82 := by
  have ten : D 10 = 27 := by decide +kernel
  have hundred : D 100 = 482 := by decide +kernel
  exact ⟨ten, by decide, by decide, hundred, by decide, by decide, by norm_num [hundred]⟩

end
end Arche.Lessons.ArithmeticFunctions.DivisorAverage
