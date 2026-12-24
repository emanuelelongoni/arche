import Mathlib
open Filter Topology Finset
namespace Arche.Lessons.Padic.Expansion

noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def pref (d : ℕ → Fin p) (n : ℕ) := ∑ i ∈ range n, (d i).val * p^i

omit hp in
lemma short (d : ℕ → Fin p) (n : ℕ) : pref d n < p^n := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    unfold pref at *
    rw [sum_range_succ, pow_succ']
    have h := Nat.mul_le_mul_right (p^n) (d n).isLt
    rw [Nat.succ_mul] at h
    omega

def val (d : ℕ → Fin p) : ℚ_[p] := ∑' i, ((d i).val : ℚ_[p]) * (p:ℚ_[p])^i

lemma limit (d : ℕ → Fin p) :
    Tendsto (fun n => (pref d n : ℚ_[p])) atTop (𝓝 (val d)) := by
  have sm : Summable (fun i => ((d i).val : ℚ_[p]) * (p:ℚ_[p])^i) := by
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one
      (norm_nonneg (p:ℚ_[p])) Padic.norm_p_lt_one)
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity)
      (by simpa using Padic.norm_int_le_one (p := p) (d n).val)
  simpa [pref, val] using sm.hasSum.tendsto_sum_nat

lemma integral (d : ℕ → Fin p) : ‖val d‖ ≤ 1 := by
  apply le_of_tendsto (limit d).norm
  filter_upwards with n
  simpa using Padic.norm_int_le_one (p := p) (pref d n)

def shift (d : ℕ → Fin p) (n : ℕ) := fun i => d (i+n)

lemma splitAtN (d : ℕ → Fin p) (n : ℕ) :
    val d = pref d n + (p:ℚ_[p])^n * val (shift d n) := by
  apply tendsto_nhds_unique ((limit d).comp (tendsto_add_atTop_nat n))
  have h := ((limit (shift d n)).const_mul ((p:ℚ_[p])^n)).const_add (pref d n : ℚ_[p])
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply, pref, shift, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [add_comm i n, sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [add_comm j n, pow_add]
  ring

lemma first (d : ℕ → Fin p) : ‖val d - (d 0).val‖ < 1 := by
  have eq := splitAtN d 1
  simp [pref] at eq
  rw [eq, add_sub_cancel_left, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (integral _)).trans_lt Padic.norm_p_lt_one

lemma digitsUnique {d e : ℕ → Fin p} (h : val d = val e) : d = e := by
  have eq (a b : ℕ → Fin p) (he : val a = val b) : a 0 = b 0 := by
    have H := IsUltrametricDist.dist_triangle_max ((a 0).val : ℚ_[p]) (val a) (b 0).val
    rw [dist_comm _ (val a), dist_eq_norm, dist_eq_norm, dist_eq_norm] at H
    have lt := H.trans_lt (max_lt (first a) (he.symm ▸ first b))
    have div : (p:ℤ) ∣ (a 0).val - (b 0).val := by
      rw [← Padic.norm_intCast_lt_one_iff]
      push_cast
      exact lt
    apply Fin.ext
    apply Nat.ModEq.eq_of_lt_of_lt _ (a 0).isLt (b 0).isLt
    exact Nat.ModEq.symm (Nat.modEq_iff_dvd.mpr div)
  funext n
  induction n generalizing d e with
  | zero => exact eq d e h
  | succ n ih =>
    have a := splitAtN d 1
    have b := splitAtN e 1
    simp [pref, eq d e h] at a b
    rw [a,b,add_right_inj] at h
    exact ih (d := shift d 1) (e := shift e 1) (mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h)

lemma represent (z : ℤ_[p]) : ∃ d : ℕ → Fin p, val d = z := by
  have gap (n : ℕ) : ∃ a : Fin p, z.appr (n+1) = z.appr n + a.val*p^n := by
    obtain ⟨a,ha⟩ := z.dvd_appr_sub_appr n (n+1) (Nat.le_succ n)
    have h := z.appr_mono (Nat.le_succ n)
    have lt := z.appr_lt (n+1)
    rw [pow_succ] at lt
    have small : a < p := Nat.lt_of_mul_lt_mul_left (by omega : p^n*a < p^n*p)
    exact ⟨⟨a,small⟩, by dsimp; rw [mul_comm a, ← ha, Nat.add_sub_of_le h]⟩
  choose d hd using gap
  have sum (n : ℕ) : pref d n = z.appr n := by
    induction n with
    | zero => simpa [pref] using (show 0 = z.appr 0 by have := z.appr_lt 0; simp_all)
    | succ n ih => unfold pref at *; rw [sum_range_succ, ih, hd]
  refine ⟨d, tendsto_nhds_unique (limit d) ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _ ) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p:ℚ_[p])) Padic.norm_p_lt_one)
  intro n
  rw [sum, norm_sub_rev, ← PadicInt.coe_natCast, ← PadicInt.coe_sub, PadicInt.norm_coe,
    ← norm_pow, Padic.norm_p_pow, PadicInt.norm_le_pow_iff_mem_span_pow]
  exact z.appr_spec n

def periodic (d : ℕ → Fin p) := ∃ n k : ℕ, 0 < k ∧ shift (shift d n) k = shift d n

lemma fromPeriod (d : ℕ → Fin p) (h : periodic d) : ∃ q : ℚ, val d = q := by
  obtain ⟨n,k,hk,e⟩ := h
  have b := splitAtN (shift d n) k
  rw [e] at b
  have small : ‖(p:ℚ_[p])^k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one hk.ne'
  have block : val (shift d n) = pref (shift d n) k * (1-(p:ℚ_[p])^k)⁻¹ := by
    let z := (p:ℚ_[p])^k
    let B := (pref (shift d n) k : ℚ_[p])
    let y := val (shift d n)
    have step : y = B + z*y := b
    have blocks (j : ℕ) : B * (∑ i ∈ range j, z^i) + z^j*y = y := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ, pow_succ]
        linear_combination ih - z^j * step
    have lim := ((hasSum_geometric_of_norm_lt_one small).tendsto_sum_nat.const_mul B).add
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).mul_const y)
    rw [zero_mul, add_zero] at lim
    exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun j => (blocks j).symm)) lim
  refine ⟨pref d n + (p:ℚ)^n * (pref (shift d n) k * (1-(p:ℚ)^k)⁻¹), ?_⟩
  rw [splitAtN d n, block]
  push_cast
  rfl

lemma toPeriod (d : ℕ → Fin p) (q : ℚ) (hq : val d = q) : periodic d := by
  have den : (q.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have rest (n : ℕ) : ∃ c : ℤ, |c| ≤ |q.num| + q.den ∧
      (c:ℚ_[p]) = q.den * val (shift d n) := by
    let a : ℤ := q.num - q.den * (pref d n : ℤ)
    have id : (a : ℚ_[p]) = (p:ℚ_[p])^n * (q.den * val (shift d n)) := by
      have eq := splitAtN d n
      rw [hq, Rat.cast_def, div_eq_iff den] at eq
      unfold a
      push_cast
      rw [eq]
      ring
    have div : (p:ℤ)^n ∣ a := by
      rw [← Padic.norm_int_le_pow_iff_dvd, id, norm_mul, ← Padic.norm_p_pow]
      apply mul_le_of_le_one_right (norm_nonneg _)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (by simpa using Padic.norm_int_le_one (p := p) q.den)).trans (integral _)
    obtain ⟨c,hc⟩ := div
    have pos : (0:ℤ) < (p:ℤ)^n := by have := hp.out.pos; positivity
    refine ⟨c, ?_, ?_⟩
    · apply le_of_mul_le_mul_left _ pos
      have h : (pref d n : ℤ) ≤ (p:ℤ)^n := by exact_mod_cast (short d n).le
      calc
        _ = |a| := by rw [hc, abs_mul, abs_of_pos pos]
        _ ≤ |q.num| + |(q.den:ℤ) * pref d n| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_of_nonneg (by positivity : 0 ≤ (q.den:ℤ)*pref d n), mul_add,
            mul_comm _ (q.den:ℤ)]
          exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) (by omega))
            (mul_le_mul_of_nonneg_left h (by positivity))
    rw [hc, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at id
    exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) id
  choose c hc he using rest
  let B : ℤ := |q.num| + q.den
  let v : ℕ → Set.Icc (-B) B := fun n => ⟨c n, abs_le.mp (hc n)⟩
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite v
  have repeatAt (m n : ℕ) (lt : m < n) (eq : v m = v n) : periodic d := by
    have same : c m = c n := congrArg Subtype.val eq
    have tails := digitsUnique (mul_left_cancel₀ den
      ((he m).symm.trans (by rw [same, he])))
    refine ⟨m,n-m,by omega,?_⟩
    refine Eq.trans ?_ tails.symm
    funext t
    simp only [shift, Nat.add_assoc, Nat.sub_add_cancel lt.le]
  exact (lt_or_gt_of_ne ne).elim (fun h => repeatAt i j h e) (fun h => repeatAt j i h e.symm)

def writes (x : ℚ_[p]) (r : ℤ × (ℕ → Fin p)) :=
  (r.2 0).val ≠ 0 ∧ x = (p:ℚ_[p])^r.1 * val r.2

lemma leading {x : ℚ_[p]} {r : ℤ × (ℕ → Fin p)} (h : writes x r) :
    ‖x‖ = (p:ℝ)^(-r.1) := by
  have one : ‖((r.2 0).val:ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h.1) (r.2 0).isLt))
  have norm := Padic.norm_eq_of_norm_sub_lt_right
    (show ‖val r.2 - (r.2 0).val‖ < ‖((r.2 0).val:ℚ_[p])‖ by rw [one]; exact first _)
  rw [h.2, norm_mul, norm, one, mul_one, Padic.norm_p_zpow]

/-- nt.padic.expansion.proof -/
theorem expansion (x : ℚ_[p]) (hx : x ≠ 0) :
    (∃! r, writes x r) ∧ ∀ r, writes x r →
    ‖x‖ = (p:ℝ)^(-r.1) ∧ (periodic r.2 ↔ ∃ q : ℚ, x = q) := by
  have pp : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have nz : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp (Padic.denseRange_ratCast p) x _ (norm_pos_iff.mpr hx)
  rw [dist_eq_norm] at hq
  have mag := Padic.norm_eq_of_norm_sub_lt_left hq
  have non : q ≠ 0 := by
    intro e
    rw [e, Rat.cast_zero, norm_zero] at mag
    exact hx (norm_eq_zero.mp mag)
  let m := padicValRat p q
  have size : ‖x‖ = (p:ℝ)^(-m) := by
    rw [mag, Padic.eq_padicNorm, padicNorm.eq_zpow_of_ne_zero non, Rat.cast_zpow,
      Rat.cast_natCast]
  have unit : ‖x / (p:ℚ_[p])^m‖ = 1 := by
    rw [norm_div, Padic.norm_p_zpow, size, div_self (by positivity)]
  obtain ⟨d,hd⟩ := represent (⟨_,unit.le⟩ : ℤ_[p])
  change val d = x / (p:ℚ_[p])^m at hd
  have lead : (d 0).val ≠ 0 := by
    intro e
    have := first d
    rw [e,Nat.cast_zero,sub_zero,hd,unit] at this
    exact lt_irrefl _ this
  have repr : writes x (m,d) := ⟨lead, by dsimp only; rw [hd, mul_div_cancel₀ _ (zpow_ne_zero _ nz)]⟩
  constructor
  · refine ⟨(m,d),repr,?_⟩
    rintro ⟨l,e⟩ he
    have em : l = m := neg_injective (zpow_right_injective₀ (zero_lt_one.trans pp) pp.ne'
      ((leading he).symm.trans size))
    subst l
    have eq : (p:ℚ_[p])^m * val e = (p:ℚ_[p])^m * val d := he.2.symm.trans repr.2
    rw [digitsUnique (mul_left_cancel₀ (zpow_ne_zero _ nz) eq)]
  intro r hr
  refine ⟨leading hr, ?_, ?_⟩
  · intro h
    obtain ⟨a,ha⟩ := fromPeriod r.2 h
    exact ⟨(p:ℚ)^r.1 * a, by rw [hr.2, ha]; push_cast; rfl⟩
  rintro ⟨a,ha⟩
  apply toPeriod r.2 (a / (p:ℚ)^r.1)
  push_cast
  rw [← ha, hr.2, mul_div_cancel_left₀ _ (zpow_ne_zero _ nz)]


def thirdDigits : ℕ → Fin 5
  | 0 => 2
  | i+1 => if i % 2 = 0 then 3 else 1

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxHeartbeats 600000 in
/-- nt.padic.eg-one-third -/
theorem examples :
    val (fun _ => (4 : Fin 5)) = -1 ∧
    ((3*2 : ZMod 5) = 1 ∧ (3*3 : ZMod 5) = -1 ∧ (3*1 : ZMod 5) = -2) ∧
    val thirdDigits = 1/3 ∧
    val (shift thirdDigits 1) = -1/3 ∧
    val (shift thirdDigits 2) = -2/3 ∧
    val (shift thirdDigits 3) = -1/3 ∧
    (15+25 : ℚ_[5]) * (∑' i : ℕ, (25:ℚ_[5])^i) = -5/3 := by
  have sm : ‖(5:ℚ_[5])‖ < 1 := by simpa using Padic.norm_p_lt_one (p := 5)
  have minus : val (fun _ => (4 : Fin 5)) = -1 := by
    have g := ((hasSum_geometric_of_norm_lt_one sm).mul_left 4).tsum_eq
    norm_num [val, g]
  have congruences : (3*2 : ZMod 5) = 1 ∧ (3*3 : ZMod 5) = -1 ∧ (3*1 : ZMod 5) = -2 := by decide
  have loop : shift thirdDigits 3 = shift thirdDigits 1 := by
    funext i
    simp [shift, thirdDigits]
  have a := splitAtN thirdDigits 1
  have b := splitAtN (shift thirdDigits 1) 1
  have c := splitAtN (shift thirdDigits 2) 1
  have shift1 : shift (shift thirdDigits 1) 1 = shift thirdDigits 2 := rfl
  have shift2 : shift (shift thirdDigits 2) 1 = shift thirdDigits 3 := rfl
  rw [shift1] at b
  rw [shift2, loop] at c
  norm_num [pref, show thirdDigits 0 = 2 from rfl,
    show shift thirdDigits 1 0 = 3 from rfl, show shift thirdDigits 2 0 = 1 from rfl] at a b c
  have one : val (shift thirdDigits 1) = -1/3 := by
    linear_combination -1/24 * b - 5/24 * c
  have two : val (shift thirdDigits 2) = -2/3 := by rw [c, one]; norm_num
  refine ⟨minus, congruences, by rw [a, one]; norm_num, one, two, (congrArg val loop).trans one, ?_⟩
  have small : ‖(25:ℚ_[5])‖ < 1 := by
    rw [show (25:ℚ_[5]) = 5^2 by norm_num, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) sm (by decide)
  rw [(hasSum_geometric_of_norm_lt_one small).tsum_eq]
  norm_num

end
end Arche.Lessons.Padic.Expansion
