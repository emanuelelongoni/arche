import Arche.Lessons.LatticePolytopes.Dedekind
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Cot
open Finset Complex
open Real (pi)
open Arche.Lessons.LatticePolytopes.Dedekind

def w (k i : ℕ) : ℂ := (i : ℂ) / k - 1/2
def F (k : ℕ) (z : ℂ) := ∑ i ∈ Ico 1 k, w k i * z^i
def root (k : ℕ) := exp (2 * pi * I / k)

lemma first (k : ℕ) (hk : 0 < k) : F k 1 = 0 := by
  have a := congrArg Complex.ofReal (sum_id k hk)
  push_cast at a
  simp only [F,w,one_pow,mul_one,sum_sub_distrib,← sum_div,a,sum_const,
    Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hk,Nat.cast_one]
  field_simp
  ring

lemma weighted (k : ℕ) (z : ℂ) :
    (∑ i ∈ range k, (i : ℂ) * z^i) * (z-1) =
      k * z^k - z * ∑ i ∈ range k, z^i := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,add_mul,ih,pow_succ]
    push_cast
    ring

lemma at_root (k : ℕ) (hk : 0 < k) (z : ℂ) (hz : z^k = 1) (hne : z ≠ 1) :
    F k z = (z+1)/(2*(z-1)) := by
  have a : ∑ i ∈ range k, z^i = 0 := by rw [geom_sum_eq hne,hz]; simp
  have b := weighted k z
  rw [hz,a,mul_one,mul_zero,sub_zero] at b
  calc
    F k z = (∑ i ∈ Ico 1 k, (i : ℂ)*z^i)/k - (∑ i ∈ Ico 1 k, z^i)/2 := by
      rw [F,sum_div,sum_div,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold w
      ring
    _ = _ := by
      rw [sum_Ico_eq_sub _ hk,sum_Ico_eq_sub _ hk,a]
      simp only [sum_range_one,Nat.cast_zero,zero_mul,pow_zero,sub_zero]
      rw [(eq_div_iff (sub_ne_zero.mpr hne)).mpr b]
      have := sub_ne_zero.mpr hne
      field_simp
      ring

lemma primitive (k : ℕ) (hk : 0 < k) : IsPrimitiveRoot (root k) k :=
  Complex.isPrimitiveRoot_exp k hk.ne'

lemma ev (k a : ℕ) (hk : 0 < k) (ha : ¬ k ∣ a) :
    F k (root k ^ a) = -I/2 * (Real.cot (pi*a/k) : ℂ) ∧
    F k (root k ^ a)⁻¹ = I/2 * (Real.cot (pi*a/k) : ℂ) := by
  have p := primitive k hk
  let z := root k ^ a
  have hz : z^k = 1 := by unfold z; rw [← pow_mul,mul_comm,pow_mul,p.pow_eq_one,one_pow]
  have ne : z ≠ 1 := mt (p.pow_eq_one_iff_dvd a).mp ha
  have nz : z ≠ 0 := pow_ne_zero a (exp_ne_zero _)
  have cot : (Real.cot (pi*a/k) : ℂ) = (z+1)/(I*(1-z)) := by
    rw [Complex.ofReal_cot,Complex.cot_eq_exp_ratio]
    push_cast
    have eq : exp (2 * I * (pi * a / k)) = z := by
      unfold z root
      rw [← exp_natCast_mul]
      congr 1
      ring
    rw [eq]
  rw [cot,at_root k hk z hz ne,at_root k hk z⁻¹ (by rw [inv_pow,hz,inv_one]) (by simpa using ne)]
  have h1 := sub_ne_zero.mpr ne
  have h2 := sub_ne_zero.mpr (Ne.symm ne)
  constructor
  · field_simp
    ring
  · have h3 : z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using ne)
    field_simp
    ring

lemma orth (k a b : ℕ) (hk : 0 < k) (ha : a < k) :
    (∑ j ∈ range k, (root k ^ j)^a * ((root k ^ b)^j)⁻¹) =
      if a = b % k then (k : ℂ) else 0 := by
  have p := primitive k hk
  have nz : root k ^ b ≠ 0 := pow_ne_zero b (exp_ne_zero _)
  have eq : root k ^ b = root k ^ (b % k) := by
    conv_lhs => rw [← Nat.div_add_mod b k,pow_add,pow_mul,p.pow_eq_one,one_pow,one_mul]
  have changeBase (j : ℕ) :
      (root k ^ j)^a * ((root k ^ b)^j)⁻¹ = (root k ^ a / root k ^ b)^j := by
    rw [div_pow,div_eq_mul_inv,← pow_mul,mul_comm j,pow_mul]
  simp_rw [changeBase]
  split_ifs with e
  · simp [e,← eq,div_self nz]
  · have ne : root k ^ a / root k ^ b ≠ 1 := by
      rw [ne_eq,div_eq_one_iff_eq nz,eq]
      exact fun h => e (p.pow_inj ha (Nat.mod_lt _ hk) h)
    rw [geom_sum_eq ne,div_pow,← pow_mul,← pow_mul,mul_comm a,mul_comm b,pow_mul,pow_mul,p.pow_eq_one]
    simp

lemma invert (k b : ℕ) (hk : 0 < k) (hb : ¬ k ∣ b) :
    (∑ j ∈ range k, F k (root k ^ j) * ((root k ^ b)^j)⁻¹) =
      w k (b % k) * k := by
  have mem : b % k ∈ Ico 1 k :=
    mem_Ico.mpr ⟨Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hb),Nat.mod_lt _ hk⟩
  simp only [F,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem (b % k) mem]
  · simp [orth k _ _ hk (Nat.mod_lt b hk)]
  · intro i hi ne
    simp [orth k _ _ hk (mem_Ico.mp hi).2,ne]

lemma remSaw (k b : ℕ) (hk : 0 < k) (hb : ¬ k ∣ b) :
    (saw (b / (k : ℝ)) : ℂ) = w k (b % k) := by
  rw [saw_frac b k hk hb,quot_rem _ _ hk,w]
  push_cast
  rfl

lemma paired (h k : ℕ) (hk : 0 < k) (co : Nat.Coprime h k) :
    (∑ j ∈ range k, F k (root k ^ j) * F k (root k ^ (h*j))⁻¹) =
      k * (s h k : ℂ) := by
  have expand (j : ℕ) :
      F k (root k ^ j) * F k (root k ^ (h*j))⁻¹ =
      ∑ i ∈ Ico 1 k, w k i * (F k (root k ^ j) * ((root k ^ (h*i))^j)⁻¹) := by
    conv_lhs => rhs; unfold F
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inv_pow,← pow_mul,← pow_mul,show h*j*i = h*i*j by ring]
    ring
  simp_rw [expand]
  rw [sum_comm,s,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have nd := not_dvd h k co hi
  obtain ⟨ip,ilt⟩ := mem_Ico.mp hi
  rw [← mul_sum,invert k (h*i) hk nd,Complex.ofReal_mul,← Nat.cast_mul,
    remSaw k (h*i) hk nd,remSaw k i hk (Nat.not_dvd_of_pos_of_lt ip ilt),Nat.mod_eq_of_lt ilt]
  ring

def A (h k : ℕ) : ℝ :=
  1 / k * ∑ j ∈ Ico 1 k, Real.cot (pi*j/k) * Real.cot (pi*h*j/k)

lemma bridge (h k : ℕ) (hk : 0 < k) (co : Nat.Coprime h k) :
    A h k = 4 * s h k := by
  have eq : (∑ j ∈ Ico 1 k, Real.cot (pi*j/k) * Real.cot (pi*h*j/k)) =
      4 * (k * s h k) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
      ← paired h k hk co,sum_range_eq_add_Ico _ hk]
    simp only [pow_zero,first k hk,zero_mul,zero_add]
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have nj := Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
    rw [Complex.ofReal_mul,(ev k j hk nj).1,(ev k (h*j) hk (not_dvd h k co hj)).2,
      Nat.cast_mul,← mul_assoc pi]
    norm_num only [Complex.ofReal_ofNat]
    linear_combination
      (Real.cot (pi*j/k) : ℂ) * (Real.cot (pi*h*j/k) : ℂ) * Complex.I_sq
  rw [A,eq]
  field_simp

theorem certificate (h k : ℕ) (hh : 0 < h) (hk : 0 < k) (co : Nat.Coprime h k) :
    A h k + A k h = -1 + (1 + (h : ℝ)^2 + (k : ℝ)^2)/(3*h*k) ∧
    (∑ j ∈ Ico 1 k, Real.cot (pi*j/k)^2) = ((k : ℝ)-1)*(k-2)/3 := by
  constructor
  · rw [bridge h k hk co,bridge k h hh co.symm,← mul_add,dedekind h k hh hk co]
    field_simp
    ring
  · have e := bridge 1 k hk (Nat.coprime_one_left _)
    rw [A,one_s k hk] at e
    simp only [Nat.cast_one,mul_one] at e
    simp only [sq]
    field_simp at e ⊢
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine1.Cot
end
