import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Gate

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets1.Upper
noncomputable section

open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Filter Topology
open Finset (sum_mul mul_sum sum_le_sum sum_nonneg sum_div sum_range_succ range)
open scoped Classical ENNReal
open Arche.Lessons.Astra.ProbWalksChanceAndNets1.Gate
open Arche.Lessons.FiniteChance

/-- Forget which side of the avenue each walker is on. Then average first
over the two strings of horizontal signs, conditional on both height walks. -/
lemma condition (n : ℕ) (g : ℤ → ℕ → ℤ → ℕ → ℝ) :
    D.P n (fun z => g z.1.1 (ht z.1) z.2.1 (ht z.2)) (0,0) =
    L.P n (fun a => L.P n (fun b =>
      S.P a.2 (fun x => S.P b.2 (fun y => g x a.1 y b.1) 0) 0) (0,0)) (0,0) := by
  rw [product]
  have eg (x : ℤ) (j : ℕ) :
      C.P n (fun y => g x j y.1 (ht y)) 0 = L.P n (horizontal (g x j) 0) (0,0) :=
    project n (g x j) 0 0
  simp_rw [eg]
  refine (project n (fun x j => L.P n (horizontal (g x j) 0) (0,0)) 0 0).trans ?_
  refine congrArg (fun f => L.P n f (0,0)) ?_
  funext a
  exact S.swap L a.2 n (fun x => horizontal (g x a.1) 0) 0 (0,0)

def same (h : ℕ) (z : V × V) := if z.1 = z.2 ∧ ht z.1 = h then (1:ℝ) else 0
def cost (h : ℕ) (a : ℕ × ℕ) := cap a.2 * δ h a.1

lemma together (n h : ℕ) :
    D.P n (same h) (0,0) ≤ cap n * L.P n (cost h) (0,0) := by
  let g (x : ℤ) (j : ℕ) (y : ℤ) (k : ℕ) := (δ h j * δ h k) * δ x y
  have up (z : V × V) : same h z ≤ g z.1.1 (ht z.1) z.2.1 (ht z.2) := by
    unfold same g
    split
    · rename_i e
      simp [e.1, ← e.2,δ]
    · exact mul_nonneg (mul_nonneg (δ_nn _ _) (δ_nn _ _)) (δ_nn _ _)
  apply (D.mono n up (0,0)).trans
  rw [condition, ← L.mul]
  refine L.mono _ (fun a => ?_) _
  calc
    _ ≤ L.P n (fun b => cost h a * δ h b.1) (0,0) := by
      refine L.mono _ (fun b => ?_) _
      unfold g
      simp_rw [S.mul b.2 (δ h a.1 * δ h b.1) (δ _) 0]
      rw [S.mul, difference,sub_zero]
      have hp : Polya.u Polya.line (a.2+b.2) 0 ≤ cap a.2 := by
        simpa [on_line] using (atom (a.2+b.2) 0 0).trans (cap_mono (Nat.le_add_right _ _))
      exact (mul_le_mul_of_nonneg_left hp (mul_nonneg (δ_nn _ _) (δ_nn _ _))).trans_eq
        (by unfold cost; ring)
    _ ≤ _ := by
      rw [L.mul n (cost h a) (fun b => δ h b.1),mul_comm]
      exact mul_le_mul_of_nonneg_right (height n h 0 0) (mul_nonneg (cap_pos _).le (δ_nn _ _))

/-- The gate count can only increase in the remaining steps. -/
lemma after (n h j l : ℕ) :
    L.P n (cost h) (j,l) ≤ cap l * L.P n (fun z => δ h z.1) (j,l) := by
  induction n generalizing j l with
  | zero => exact le_rfl
  | succ n ih =>
    cases j with
    | zero =>
      rw [Lzero,Lzero]
      have le := (ih 0 (l+1)).trans
        (mul_le_mul_of_nonneg_right (cap_mono l.le_succ)
          (L.nn n (fun y => δ_nn h y.1) (0,l+1)))
      linarith [ih 1 l]
    | succ j =>
      rw [Lsucc,Lsucc]
      linarith [ih (j+2) l,ih j l]

lemma halfway (n m h : ℕ) (hm : m ≤ n) :
    D.P n (same h) (0,0) ≤
    cap n * (cap (n-m) * L.P m (fun z => cap z.2) (0,0)) := by
  refine (together n h).trans (mul_le_mul_of_nonneg_left ?_ (cap_pos n).le)
  conv_lhs => rw [← Nat.add_sub_of_le hm, Rule.plus]
  rw [← L.mul]
  refine L.mono m (fun ⟨j,l⟩ => ?_) _
  exact (after _ _ _ _).trans ((mul_le_mul_of_nonneg_left (height (n-m) h j l)
    (cap_pos l).le).trans_eq (mul_comm _ _))

def eighth (m : ℕ) : ℝ := (m:ℝ) ^ (1/8:ℝ)
lemma power (m : ℕ) : eighth m ^ 8 = m := by
  unfold eighth
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma big (m : ℕ) (hm : 1 ≤ m) : 1 ≤ eighth m :=
  Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)

/-- Cut at the ceiling of m^(1/4). Use the stronger crossing estimate
from Gate.scarce in place of k times the one-block tail estimate. -/
lemma small (m : ℕ) (hm : 1 ≤ m) :
    L.P m (fun z => cap z.2) (0,0) ≤ 4 / eighth m := by
  let t := eighth m
  have ht : 1 ≤ t := big m hm
  have tp : 0 < t := by linarith
  let k := ⌈t^2⌉₊
  have kl : t^2 ≤ k := Nat.le_ceil _
  have ku : (k:ℝ) ≤ 2*t^2 := by
    have e : (k:ℝ) < t^2+1 := Nat.ceil_lt_add_one (sq_nonneg t)
    nlinarith
  have a : cap k ≤ 1/t := one_div_le_one_div_of_le tp
    ((Real.le_sqrt tp.le (by positivity)).mpr (by linarith))
  have b : cap m ≤ 1/t^4 := one_div_le_one_div_of_le (by positivity)
    ((Real.le_sqrt (by positivity) (by positivity)).mpr (by
      rw [← pow_mul,show t^8 = (m:ℝ) from power m]
      linarith))
  calc
    _ ≤ L.P m (fun z => (if z.2 < k then 1 else 0) + cap k) (0,0) := by
      refine L.mono m (fun z => ?_) _
      split
      · exact (cap_mono (Nat.zero_le z.2)).trans (by simp [cap])
      · exact (cap_mono (by omega : k ≤ z.2)).trans_eq (zero_add _).symm
    _ ≤ k * cap m + cap k := by
      rw [L.add m (fun z => if z.2 < k then 1 else 0) (fun _ => cap k),L.cn]
      exact add_le_add_left (scarce m k) _
    _ ≤ 2*t^2*(1/t^4)+1/t := add_le_add (mul_le_mul ku b (cap_pos m).le (by positivity)) a
    _ ≤ 4 / t := by field_simp; linarith

lemma constant (n m : ℕ) (hn : 2 ≤ n) (hm : m = n/2) :
    cap n * (cap (n-m) * (4 / eighth m)) ≤ 7 * (n:ℝ) ^ (-9/8:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' := big m (by omega)
  have hp : 0 < eighth m := by linarith
  have hq : 0 < eighth n := by linarith [big n (by omega)]
  have he : eighth n ≤ 6/5 * eighth m := by
    apply (pow_le_pow_iff_left₀ hq.le (by positivity) (show (8:ℕ) ≠ 0 by decide)).mp
    rw [mul_pow,power,power]
    have : (n:ℝ) ≤ 3*m := by exact_mod_cast (show n ≤ 3*m by omega)
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb : (n:ℝ) ≤ 2*((n-m:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-m) by omega)
  have ha : (n:ℝ) ≤ Real.sqrt 2 * (Real.sqrt ((n:ℝ)+1) * Real.sqrt (((n-m:ℕ):ℝ)+1)) := by
    apply (pow_le_pow_iff_left₀ hn'.le (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
    rw [mul_pow, mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb hn'.le, Nat.cast_nonneg (α := ℝ) (n-m)]
  have ha' : 4*(n:ℝ)*eighth n ≤
      7*Real.sqrt ((n:ℝ)+1)*Real.sqrt (((n-m:ℕ):ℝ)+1)*eighth m := by
    calc
      _ ≤ 4*(Real.sqrt 2 * (Real.sqrt ((n:ℝ)+1) * Real.sqrt (((n-m:ℕ):ℝ)+1))) *
          (6/5 * eighth m) := by gcongr
      _ = (4*Real.sqrt 2*(6/5)) * (Real.sqrt ((n:ℝ)+1)*Real.sqrt (((n-m:ℕ):ℝ)+1)*eighth m) := by ring
      _ ≤ 7 * (Real.sqrt ((n:ℝ)+1)*Real.sqrt (((n-m:ℕ):ℝ)+1)*eighth m) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      _ = _ := by ring
  have hr : (n:ℝ)^(-9/8:ℝ) = ((n:ℝ) * eighth n)⁻¹ := by
    rw [show (-9/8:ℝ) = -(1+1/8) by norm_num,Real.rpow_neg hn'.le,Real.rpow_add hn',Real.rpow_one]
    rfl
  rw [hr]
  unfold cap
  field_simp
  linarith

/-- Step 3, for a specified absolute height, including the avenue. -/
theorem point (n h : ℕ) (hn : 2 ≤ n) :
    D.P n (same h) (0,0) ≤ 7 * (n:ℝ)^(-9/8:ℝ) := by
  apply (halfway n (n/2) h (by omega)).trans
  apply le_trans _ (constant n (n/2) hn rfl)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (small _ (by omega))
    (cap_pos _).le) (cap_pos _).le

lemma range_ht (N n : ℕ) (z : V × V) (hz : ht z.1 + n ≤ N) :
    D.P n reward z = D.P n (fun s => ∑ h ∈ range (N+1), weight h * same h s) z := by
  induction n generalizing z with
  | zero =>
    rw [Rule.zero,Rule.zero, Finset.sum_eq_single_of_mem (ht z.1) (Finset.mem_range.mpr (by omega))]
    · by_cases h : z.1 = z.2 <;> simp [same,reward,h]
    · intro k _ h
      simp [same, Ne.symm h]
  | succ n ih =>
    rw [Rule.step,Rule.step]
    congr 1
    apply Finset.sum_congr rfl
    intro w hw
    have e : comb.Adj z.1 w.1 := ((mem_nb (G := pair)).mp hw).1
    apply ih
    simp only [comb] at e
    unfold ht at *
    omega

lemma harmonic_sum (n : ℕ) : ∑ h ∈ range (n+1), weight h ≤ 2 + Real.log n := by
  have e : (∑ h ∈ range n, weight (h+1)) = (harmonic n:ℝ) := by
    simp [harmonic,weight,one_div]
  rw [Finset.sum_range_succ',e,show weight 0 = 1 by rfl]
  linarith [harmonic_le_one_add_log n]

lemma mean_n (n : ℕ) (hn : 2 ≤ n) :
    D.P n reward (0,0) ≤ 7 * (n:ℝ)^(-9/8:ℝ) * (2+Real.log n) := by
  rw [range_ht n n _ (by simp [ht]), D.sum n _ (fun h z => weight h * same h z)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_sum n) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  rw [D.mul,mul_comm (weight h)]
  exact mul_le_mul_of_nonneg_right (point n h hn) (weight_nn h)

theorem finite : Summable (fun n => D.P n reward (0,0)) := by
  have s : Summable (fun n : ℕ => 14 * (n:ℝ)^(-9/8:ℝ) + 112 * (n:ℝ)^(-17/16:ℝ)) :=
    ((Real.summable_nat_rpow.mpr (show (-9/8:ℝ) < -1 by norm_num)).mul_left 14).add
      ((Real.summable_nat_rpow.mpr (show (-17/16:ℝ) < -1 by norm_num)).mul_left 112)
  apply (summable_nat_add_iff 2).mp
  refine Summable.of_nonneg_of_le (fun n => D.nn _ reward_nn _) (fun n => ?_)
    ((summable_nat_add_iff 2).mpr s)
  let m := n+2
  have hp : (0:ℝ) < m := by unfold m; positivity
  apply (mean_n m (by unfold m; omega)).trans
  have h := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/16)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h 2)
    (show 0 ≤ 7 * (m:ℝ)^(-9/8:ℝ) by positivity))
  change _ ≤ 14 * (m:ℝ)^(-9/8:ℝ) + 112 * (m:ℝ)^(-17/16:ℝ)
  rw [show (-17/16:ℝ) = -9/8+1/16 by norm_num, Real.rpow_add hp]
  exact le_of_eq (by ring)

end
end Arche.Lessons.Astra.ProbWalksChanceAndNets1.Upper
