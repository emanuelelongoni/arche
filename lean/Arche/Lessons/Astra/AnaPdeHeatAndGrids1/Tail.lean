import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular


variable {n k j : ℕ} {a c B r s t z : ℝ} {m l : ℝ → ℝ}

def q (k : ℕ) := (k:ℝ) + 1/2
def kernel (k : ℕ) (r s : ℝ) := (r^2-s^2) ^ (-q k)
def raw (B : ℝ) (k : ℕ) (m : ℝ → ℝ) (r : ℝ) :=
  ∫ s in Icc (0:ℝ) B, m s * kernel k r s

def factor (k : ℕ) := (-1:ℝ)^k * df (2*k-1)
def coeff (c : ℝ) (n : ℕ) := factor (N n) / (c * df (n-2))
def weight (n : ℕ) (m : ℝ → ℝ) (s : ℝ) := s^(n-1) * m s

def moment (B : ℝ) (m : ℝ → ℝ) (j : ℕ) := ∫ s in Icc (0:ℝ) B, m s * s^(2*j)
def beta (k j : ℕ) := Ring.choose (q k + j - 1) j
def profile (B : ℝ) (k : ℕ) (m : ℝ → ℝ) (z : ℝ) :=
  ∫ s in Icc (0:ℝ) B, m s * (1 / (1 - s^2*z) ^ (q k))
def terms (B : ℝ) (k : ℕ) (m : ℝ → ℝ) (j : ℕ) := beta k j * moment B m j

theorem q_pos (k : ℕ) : 0 < q k := by unfold q;positivity

theorem factor_step (k) : factor (k+1) = -(2*(k:ℝ)+1) * factor k := by
  unfold factor
  rw [show 2*(k+1)-1=2*k+1 by omega,pow_succ]
  have e : df (2*k+1) = (2*(k:ℝ)+1) * df (2*k-1) := by
    unfold df;rw [Nat.doubleFactorial_add_one];push_cast;rfl
  rw [e];ring

theorem signed (hc : 0 < c) (n : ℕ) : 0 < (-1:ℝ)^(N n) * coeff c n := by
  unfold coeff factor
  rw [← mul_div_assoc,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  exact div_pos (df_pos _) (mul_pos hc (df_pos _))

theorem coeff_ne (hc : 0 < c) (n : ℕ) : coeff c n ≠ 0 :=
  right_ne_zero_of_mul (signed hc n).ne'

theorem smWeight (n) (h : Sm m) : Sm (weight n m) :=
  (contDiff_id.pow _).mul h

theorem inside (h : B < r) (hs : s ∈ Icc 0 B) : 0 < r^2-s^2 := by
  nlinarith [hs.1,hs.2]

theorem ker_pos (k) (h : B < r) (hs : s ∈ Icc 0 B) : 0 < kernel k r s :=
  Real.rpow_pos_of_pos (inside h hs) _

theorem kerD (k) (h : B < r) (hs : s ∈ Icc 0 B) :
    HasDerivAt (fun y => kernel k y s) (-(2*(k:ℝ)+1) * r * kernel (k+1) r s) r := by
  have d := ((hasDerivAt_pow 2 r).sub_const (s^2)).rpow_const
    (p := -q k) (.inl (inside h hs).ne')
  refine HasDerivAt.congr_deriv d ?_
  unfold kernel q
  rw [show -((k:ℝ)+1/2)-1 = -((↑(k+1:ℕ):ℝ)+1/2) by push_cast;ring]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Nat.cast_succ];ring
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail

