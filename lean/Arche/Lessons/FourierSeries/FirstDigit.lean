import Mathlib
import Arche.Lessons.FourierSeries.Differences
open MeasureTheory Filter Topology ComplexConjugate
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierSeries.FirstDigit
open Arche.Lessons.FourierSeries.Differences
open Arche.Lessons.FourierSeries.Weyl Finset
abbrev lg := Real.logb 10
lemma ten : (1 : ℝ) < 10 := by norm_num
lemma self : lg 10 = 1 := Real.logb_self_eq_one ten

lemma irrational : Irrational (lg 2) := by
  rintro ⟨q,hq⟩
  have pos : 0 < lg 2 := Real.logb_pos ten (by norm_num)
  have he : (q.num : ℝ) = lg 2 * q.den := by
    rw [← hq,Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
  have hp : 0 < q.num := by
    have hh : (0 : ℝ) < q.num := he ▸ by positivity
    exact_mod_cast hh
  have pow : (2 : ℕ)^q.den = 10^q.num.toNat := by
    have hh : (2 : ℝ)^q.den = 10^q.num.toNat := by
      apply Real.logb_injOn_pos ten (by exact Set.mem_Ioi.mpr (by positivity))
        (by exact Set.mem_Ioi.mpr (by positivity))
      rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one ten, mul_one, ← Int.cast_natCast (R := ℝ) q.num.toNat, Int.toNat_of_nonneg hp.le]
      exact (mul_comm _ _).trans he.symm
    exact_mod_cast hh
  have hd : 5 ∣ (2 : ℕ)^q.den := by
    rw [pow]
    exact dvd_pow (by decide : 5 ∣ (10 : ℕ)) (by omega)
  exact (by decide : ¬5 ∣ (2 : ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)

lemma linear (α : ℝ) (ha : Irrational α) : A (fun k : ℕ => k*α) := by
  apply (test _).mpr
  intro n hn
  have eq : (fun k : ℕ => wave n (k*α)) = fun k : ℕ => 1 * wave n α ^ k := by
    funext k
    rw [one_mul,form,form,← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  change Tendsto (avg (fun k : ℕ => wave n (k*α))) atTop (𝓝 0)
  rw [eq]
  exact geometric _ _ (nontrivial hn ha) (unit _ _)

def begins (d k : ℕ) := ∃ m : ℕ, d * 10^m ≤ k ∧ k < (d+1)*10^m
lemma bounds {d : ℕ} (h : 1 ≤ d) (hd : d ≤ 9) :
    0 ≤ lg d ∧ lg d < lg (d+1) ∧ lg (d+1) ≤ 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast h
  refine ⟨Real.logb_nonneg ten hd',Real.logb_lt_logb ten (by linarith) (by linarith),?_⟩
  exact (Real.logb_le_logb_of_le ten (by positivity) (show (d : ℝ)+1 ≤ 10 by exact_mod_cast
    (show d+1 ≤ 10 by omega))).trans_eq self

lemma digit {d k : ℕ} (h : 1 ≤ d) (hd : d ≤ 9) (hk : 1 ≤ k) :
    begins d k ↔ lg d ≤ Int.fract (lg k) ∧ Int.fract (lg k) < lg (d+1) := by
  obtain ⟨ha,_,hb⟩ := bounds h hd
  have eq (m : ℕ) : d*10^m ≤ k ∧ k < (d+1)*10^m ↔
      lg d + m ≤ lg k ∧ lg k < lg (d+1) + m := by
    have dp : (0 : ℝ) < d := by exact_mod_cast h
    have kp : (0 : ℝ) < k := by exact_mod_cast hk
    have l := Real.logb_le_logb ten (show 0 < (d : ℝ)*10^m by positivity) kp
    have r := Real.logb_lt_logb_iff ten kp (show 0 < ((d : ℝ)+1)*10^m by positivity)
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one ten,mul_one] at l r
    unfold lg
    rw [l,r]
    norm_cast
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨hl,hr⟩ := (eq m).mp hm
    have hf : ⌊lg k⌋ = (m : ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [Int.fract,hf]
    push_cast
    constructor <;> linarith
  · intro hm
    refine ⟨⌊lg k⌋.toNat,(eq _).mpr ?_⟩
    have hk' : 0 ≤ lg k := Real.logb_nonneg ten (by exact_mod_cast hk)
    rw [← Int.cast_natCast (R := ℝ) ⌊lg k⌋.toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hk')]
    unfold Int.fract at hm
    constructor <;> linarith

open scoped Classical in
/-- x.ana.fourier.first-digit.solution. The first N powers, starting with 2⁰. -/
theorem firstDigit {d : ℕ} (h : 1 ≤ d) (hd : d ≤ 9) :
    Tendsto (fun N => (∑ k ∈ range N, if begins d (2^k) then (1 : ℝ) else 0) / N)
      atTop (𝓝 (lg (1 + 1/(d : ℝ)))) := by
  obtain ⟨ha,hab,hb⟩ := bounds h hd
  have t := linear _ irrational _ _ ha hab hb
  have dp : (0 : ℝ) < d := by exact_mod_cast h
  rw [show 1+1/(d : ℝ) = (d+1)/(d : ℝ) by field_simp, lg,
    Real.logb_div (by positivity) dp.ne']
  apply t.congr
  intro N
  unfold share
  congr 1
  apply sum_congr rfl
  intro k _
  rw [digit h hd (by exact Nat.one_le_pow _ _ (by decide))]
  simp [hit,lg,Real.logb_pow]

open scoped Classical in
/-- x.ana.fourier.first-digit.solution, with both endpoints 0 and N included. -/
theorem inclusive {d : ℕ} (h : 1 ≤ d) (hd : d ≤ 9) :
    Tendsto (fun N => (∑ k ∈ range (N+1), if begins d (2^k) then (1 : ℝ) else 0) / ↑(N+1))
      atTop (𝓝 (lg (1 + 1/(d : ℝ)))) :=
  (firstDigit h hd).comp (tendsto_add_atTop_nat 1)

def logs (k : ℕ) := lg ((k : ℝ)+1)
def DenseFract (x : ℕ → ℝ) := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
  ∃ k, a < Int.fract (x k) ∧ Int.fract (x k) < b

lemma plusOne : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

lemma grows : Tendsto logs atTop atTop :=
  (Real.tendsto_logb_atTop ten).comp plusOne

lemma steps : Tendsto (fun k => logs (k+1) - logs k) atTop (𝓝 0) := by
  have t : Tendsto (fun k : ℕ => 1 / ((k : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop plusOne
  have lim := (Real.continuousAt_logb (b := 10) one_ne_zero).tendsto.comp
    (show Tendsto (fun k : ℕ => 1 + 1/((k : ℝ)+1)) atTop (𝓝 1) by
      simpa using t.const_add 1)
  rw [Real.logb_one] at lim
  apply lim.congr
  intro k
  simp only [Function.comp_apply,logs,lg,Nat.cast_add,Nat.cast_one]
  rw [← Real.logb_div (by positivity) (by positivity)]
  congr 1
  field_simp

set_option maxHeartbeats 500000 in
lemma dense : DenseFract logs := by
  intro a b ha hab hb
  obtain ⟨K,hK⟩ := eventually_atTop.1 (steps.eventually (gt_mem_nhds (sub_pos.mpr hab)))
  obtain ⟨m,hm⟩ := exists_nat_gt (logs K)
  have ex : ∃ n : ℕ, (m : ℝ)+a < logs (K+n) :=
    ((grows.comp (show Tendsto (fun n => K+n) atTop atTop by simpa [add_comm] using tendsto_add_atTop_nat K)).eventually
      (eventually_gt_atTop _)).exists
  have lo := Nat.find_spec ex
  have hn : Nat.find ex ≠ 0 := by intro h; rw [h,add_zero] at lo; linarith
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have prev := not_lt.mp (Nat.find_min ex (show n < Nat.find ex by omega))
  rw [he,Nat.succ_eq_add_one, ← Nat.add_assoc] at lo
  have hi : logs (K+n+1) < (m : ℝ)+b := by linarith [hK (K+n) (by omega)]
  have fl : ⌊logs (K+n+1)⌋ = (m : ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  refine ⟨K+n+1,?_⟩
  rw [Int.fract,fl]
  push_cast
  constructor <;> linarith

def count (N : ℕ) := ∑ k ∈ range N, hit 0 (lg 2) (Int.fract (logs k))

lemma decade {m k : ℕ} (lo : 10^m ≤ k+1) (hi : k+1 < 10^(m+1)) :
    hit 0 (lg 2) (Int.fract (logs k)) = if k+1 < 2*10^m then 1 else 0 := by
  have lm (n : ℕ) : lg (10^n) = n := by rw [lg,Real.logb_pow,Real.logb_self_eq_one ten,mul_one]
  have low : (m : ℝ) ≤ logs k := by
    rw [← lm]
    exact Real.logb_le_logb_of_le ten (by positivity) (by exact_mod_cast lo)
  have high : logs k < (m : ℝ)+1 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← lm]
    exact Real.logb_lt_logb ten (by positivity) (by exact_mod_cast hi)
  have hf : ⌊logs k⌋ = (m : ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact ⟨low,high⟩)
  have iff : Int.fract (logs k) < lg 2 ↔ k+1 < 2*10^m := by
    rw [Int.fract,hf,Int.cast_natCast,sub_lt_iff_lt_add,← lm m,lg,
      ← Real.logb_mul (by norm_num) (by positivity),logs,lg,
      Real.logb_lt_logb_iff ten (by positivity) (by positivity)]
    norm_cast
  simp only [hit, Int.fract_nonneg,true_and,iff]

lemma blockCount (m : ℕ) : count (2*10^m-1) = count (10^m-1) + (10 : ℝ)^m ∧
    count (10^(m+1)-1) = count (2*10^m-1) := by
  have hp : 0 < (10 : ℕ)^m := by positivity
  constructor
  · rw [show 2*10^m-1 = (10^m-1) + 10^m by omega, count, sum_range_add]
    congr 1
    trans ∑ _k ∈ range (10^m), (1 : ℝ)
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [decade (m := m) (by omega) (by rw [pow_succ]; omega), ite_eq_left (by omega)]
    simp
  · rw [show 10^(m+1)-1 = (2*10^m-1) + 8*10^m by rw [pow_succ]; omega, count, sum_range_add]
    apply add_eq_left.mpr
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [decade (m := m) (by omega) (by rw [pow_succ]; omega), ite_eq_right (by omega)]

lemma ninth (m : ℕ) : 9 * count (10^m-1) = (10 : ℝ)^m-1 := by
  induction m with
  | zero => simp [count]
  | succ m ih => rw [(blockCount m).2,(blockCount m).1,pow_succ]; linarith

lemma oscillate : ¬ ∃ l, Tendsto (share logs 0 (lg 2)) atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hl (1/8) (by norm_num))
  obtain ⟨m,hm⟩ := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 10 by decide)).eventually
    (eventually_gt_atTop (N+1)) |>.exists
  have lo : share logs 0 (lg 2) (10^m-1) = 1/9 := by
    change count _ / _ = _
    rw [div_eq_div_iff (by exact_mod_cast (show (10:ℕ)^m-1 ≠ 0 by omega)) (by norm_num), Nat.cast_sub (by omega)]
    push_cast
    linarith [ninth m]
  have hi : 1/2 < share logs 0 (lg 2) (2*10^m-1) := by
    change _ < count _ / _
    rw [lt_div_iff₀ (by exact_mod_cast (show (0:ℕ) < 2*10^m-1 by omega)), (blockCount m).1, Nat.cast_sub (by omega)]
    push_cast
    have hp : (1 : ℝ) < 10^m := by exact_mod_cast (show 1 < 10^m by omega)
    linarith [ninth m]
  have h1 := hN (10^m-1) (by omega)
  have h2 := hN (2*10^m-1) (by omega)
  rw [lo,Real.dist_eq,abs_lt] at h1
  rw [Real.dist_eq,abs_lt] at h2
  linarith

lemma dense_of_equidistributed {x : ℕ → ℝ} (hx : A x) : DenseFract x := by
  intro a b ha hab hb
  let c := (a+b)/2
  have hc : a < c := by unfold c; linarith
  have cb : c < b := by unfold c; linarith
  obtain ⟨N,hN⟩ := ((hx c b (ha.trans hc.le) cb hb).eventually
    (lt_mem_nhds (sub_pos.mpr cb))).exists
  by_contra! h
  have hz : share x c b N = 0 := by
    unfold share
    rw [sum_eq_zero, zero_div]
    intro k _
    exact ite_eq_right (fun hk => (h k (hc.trans_le hk.1)).not_gt hk.2)
  exact hN.ne hz.symm

/-- ana.fourier.false-dense.witness. Dense fractional logarithms with a divergent interval share. -/
theorem witness : DenseFract logs ∧ (¬ ∃ l, Tendsto (share logs 0 (lg 2)) atTop (𝓝 l)) ∧ ¬ A logs ∧
    ∀ x, A x → DenseFract x := by
  refine ⟨dense,oscillate,fun h => oscillate ⟨_,h 0 (lg 2) le_rfl
    (Real.logb_pos ten (by norm_num)) ?_⟩, fun _ => dense_of_equidistributed⟩
  exact (Real.logb_le_logb_of_le ten (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 10)).trans_eq self
