import Mathlib
import Arche.Lessons.Entropy.Types

noncomputable section
namespace Arche.Lessons.Entropy.Sanov
open FiniteChance.Space CodesAndInformation.Divergence Product Entropy.Types Finset Real Filter
open scoped Classical Topology
variable {S : Type} [Fintype S] (q : Law S)

/-- The space of all distributions on `S`, with the topology induced from `S → ℝ`. -/
abbrev Dist (S : Type) [Fintype S] := {p : S → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}

/-- The relative entropy `D(p ‖ q)`. -/
def rel (p : Dist S) : ℝ := D univ (p : S → ℝ) q.w

/-- `D(Γ)`, the infimum in the extended real numbers, so that it is `∞` for the empty set. -/
def inf (Γ : Set (Dist S)) : EReal := ⨅ p ∈ Γ, (rel q p : EReal)

/-- The probability that the table of frequencies lies in `Γ`. -/
def prob (Γ : Set (Dist S)) (n : ℕ) : ℝ :=
  P (prod q n) (fun x => ∃ p ∈ Γ, (p : S → ℝ) = freq x)

/-- `(1/n) ln P(p_X ∈ Γ)`, with `ln 0 = -∞`. -/
def rate (Γ : Set (Dist S)) (n : ℕ) : EReal :=
  ENNReal.log (ENNReal.ofReal (prob q Γ n)) / (n : EReal)

variable (hq : ∀ a, 0 < q.w a) (Γ : Set (Dist S))
include hq

/-- The sum over the at most `(n+1)^s` tables in `Γ`. -/
lemma above {n : ℕ} (hn : 1 ≤ n) (d : ℝ) (hd : ∀ p ∈ Γ, d ≤ rel q p) :
    prob q Γ n ≤ ((n:ℝ) + 1) ^ Fintype.card S * exp (-(n * d)) := by
  let G := (tables S n).filter fun t => ∃ p ∈ Γ, (p : S → ℝ) = t
  calc prob q Γ n ≤ ∑ t ∈ G, P (prod q n) (fun x => freq x = t) := by
        simp only [prob, P]
        rw [← sums]
        refine mono _ fun x => ?_
        split_ifs with h
        · have m : freq x ∈ G := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x), h⟩
          refine le_trans ?_ (single_le_sum (fun t _ => ?_) m)
          · rw [ite_eq_left rfl]
          · split <;> norm_num
        · exact sum_nonneg fun t _ => by split <;> norm_num
    _ ≤ ∑ _t ∈ G, exp (-(n * d)) := by
        refine sum_le_sum fun t ht => ?_
        obtain ⟨m, p, hp, rfl⟩ := mem_filter.mp ht
        refine (((certify q hq n hn).2 _ m).2).trans (exp_le_exp.mpr (neg_le_neg ?_))
        exact mul_le_mul_of_nonneg_left (hd p hp) n.cast_nonneg
    _ = (#G : ℝ) * exp (-(n * d)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        exact_mod_cast (card_filter_le _ _).trans few

/-- `D(Γ)` is a real number if `Γ` is not empty. -/
lemma real (hΓ : Γ.Nonempty) : ∃ d : ℝ, inf q Γ = d ∧ ∀ p ∈ Γ, d ≤ rel q p := by
  obtain ⟨p, hp⟩ := hΓ
  have low : (0 : EReal) ≤ inf q Γ := le_iInf₂ fun r _ => by
    exact_mod_cast (divergence univ (r : S → ℝ) q.w (fun x _ => r.2.1 x) (fun x _ => q.pos x)
      (fun x _ _ => hq x) r.2.2 q.total.le).1
  have high : inf q Γ ≤ rel q p := iInf₂_le p hp
  have e := EReal.coe_toReal (x := inf q Γ) (high.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_zero).trans_le low).ne'
  refine ⟨(inf q Γ).toReal, e.symm, fun r hr => ?_⟩
  have := iInf₂_le (f := fun (p : Dist S) (_ : p ∈ Γ) => (rel q p : EReal)) r hr
  rw [← EReal.coe_le_coe_iff, e]
  exact this

omit hq in
lemma probEmpty (n : ℕ) : prob q ∅ n = 0 := by simp [prob, P, E]

/-- prob.entropy.sanov.proof, step 1. -/
theorem upper {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (prob q Γ n) ≤
      ((n:ENNReal) + 1) ^ Fintype.card S * EReal.exp (-((n : EReal) * inf q Γ)) := by
  rcases Γ.eq_empty_or_nonempty with rfl|h
  · simp [probEmpty]
  obtain ⟨d, e, hd⟩ := real q hq Γ h
  have c : (-((n : EReal) * (d : EReal))) = ((-(n * d) : ℝ) : EReal) := by push_cast; rfl
  rw [e, c, EReal.exp_coe]
  refine (ENNReal.ofReal_le_ofReal (above q hq Γ hn d hd)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

omit hq in
lemma rateLe {n : ℕ} (hn : 0 < n) (r : ℝ) (h : prob q Γ n ≤ exp (n * r)) :
    rate q Γ n ≤ r := by
  have hn' : (0 : EReal) < n := by exact_mod_cast hn
  rw [rate, EReal.div_le_iff_le_mul hn' (EReal.natCast_ne_top n)]
  refine (ENNReal.log_le_log (ENNReal.ofReal_le_ofReal h)).trans_eq ?_
  rw [ENNReal.log_ofReal_of_pos (exp_pos _), log_exp]
  push_cast
  rfl

omit hq in
lemma leRate {n : ℕ} (hn : 0 < n) (r : ℝ) (h : exp (n * r) ≤ prob q Γ n) :
    r ≤ rate q Γ n := by
  have hn' : (0 : EReal) < n := by exact_mod_cast hn
  rw [rate, EReal.le_div_iff_mul_le hn' (EReal.natCast_ne_top n)]
  refine Eq.trans_le ?_ (ENNReal.log_le_log (ENNReal.ofReal_le_ofReal h))
  rw [ENNReal.log_ofReal_of_pos (exp_pos _), log_exp, mul_comm]
  push_cast
  rfl

/-- The polynomial factor `(n+1)^s` does not matter. -/
def small (S : Type) [Fintype S] (n : ℕ) : ℝ := Fintype.card S * log (n + 1) / n

omit hq in
lemma smallLimit : Tendsto (small S) atTop (𝓝 0) := by
  have t := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))))
  have u := t.const_mul (Fintype.card S : ℝ)
  rw [mul_zero] at u
  refine u.congr fun n => ?_
  simp [small, mul_div_assoc]

omit hq in
lemma smallExp {n : ℕ} (hn : 0 < n) : exp (n * small S n) = ((n:ℝ) + 1) ^ Fintype.card S := by
  have : (n:ℝ) ≠ 0 := by positivity
  rw [small, mul_div_cancel₀ _ this, exp_natCast_mul, exp_log (by positivity)]

omit hq in
/-- The tables next to `p`: round down outside `c`, and let `c` take the rest. -/
lemma approximate (p : Dist S) : ∃ r : ℕ → Dist S, Tendsto r atTop (𝓝 p) ∧
    ∀ n, 0 < n → ∃ x : Fin n → S, freq x = r n := by
  have ne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using p.2.2
  let c : S := Classical.arbitrary S
  let l (n : ℕ) (a : S) : ℕ := ⌊(p : S → ℝ) a * n⌋₊
  let v (n : ℕ) (a : S) : ℝ :=
    if a = c then 1 - ∑ b ∈ univ.erase c, (l n b : ℝ) / n else (l n a : ℝ) / n
  have ex (n : ℕ) : ∃ r : Dist S, 0 < n → (r : S → ℝ) = v n ∧ ∃ x : Fin n → S, freq x = r := by
    rcases Nat.eq_zero_or_pos n with z|hn
    · exact ⟨p, fun h => absurd z h.ne'⟩
    have hn' : (0:ℝ) < n := by positivity
    have le : ∑ b ∈ univ.erase c, l n b ≤ n := by
      have : (∑ b ∈ univ.erase c, (l n b : ℝ)) ≤ n := by
        calc ∑ b ∈ univ.erase c, (l n b : ℝ) ≤ ∑ b ∈ univ.erase c, (p : S → ℝ) b * n :=
              sum_le_sum fun b _ => Nat.floor_le (mul_nonneg (p.2.1 b) hn'.le)
          _ ≤ ∑ b, (p : S → ℝ) b * n := sum_le_sum_of_subset_of_nonneg (subset_univ _)
              fun b _ _ => mul_nonneg (p.2.1 b) hn'.le
          _ = n := by rw [← sum_mul, p.2.2, one_mul]
      exact_mod_cast this
    let k (a : S) : ℕ := if a = c then n - ∑ b ∈ univ.erase c, l n b else l n a
    have ks : ∑ a, k a = n := by
      rw [← add_sum_erase _ _ (mem_univ c), sum_congr rfl
        (fun b hb => (ite_eq_right (ne_of_mem_erase hb) : k b = l n b))]
      simp only [k, ite_true]
      exact Nat.sub_add_cancel le
    obtain ⟨x, hx⟩ := realize k ks
    have fv : freq x = v n := by
      funext a
      simp only [freq, hx, k, v]
      split_ifs
      · rw [Nat.cast_sub le, sub_div, div_self hn'.ne', Nat.cast_sum, sum_div]
      · rfl
    exact ⟨⟨freq x, (tableLaw hn x).pos, (tableLaw hn x).total⟩, fun _ => ⟨fv, x, rfl⟩⟩
  choose r hr using ex
  refine ⟨r, ?_, fun n hn => (hr n hn).2⟩
  have fl (a : S) : Tendsto (fun n : ℕ => (l n a : ℝ) / n) atTop (𝓝 ((p : S → ℝ) a)) :=
    (tendsto_nat_floor_mul_div_atTop (p.2.1 a)).comp tendsto_natCast_atTop_atTop
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro a
  have va : Tendsto (fun n => v n a) atTop (𝓝 ((p : S → ℝ) a)) := by
    by_cases h : a = c
    · have t := (tendsto_finsetSum (univ.erase c) fun b _ => fl b).const_sub 1
      have e : 1 - ∑ b ∈ univ.erase c, (p : S → ℝ) b = (p : S → ℝ) c := by
        have := add_sum_erase univ (p : S → ℝ) (mem_univ c)
        rw [p.2.2] at this
        linarith
      rw [e] at t
      simpa [v, h] using t
    · simpa [v, h] using fl a
  exact va.congr' ((eventually_gt_atTop 0).mono fun n hn => (congrFun (hr n hn).1 a).symm)

/-- As `q` is positive, the relative entropy is continuous. -/
lemma continuousRel : Continuous (rel q) := by
  have e (p : Dist S) : rel q p =
      ∑ a, (-negMulLog ((p : S → ℝ) a) - (p : S → ℝ) a * log (q.w a)) := by
    refine sum_congr rfl fun a _ => ?_
    by_cases h : (p : S → ℝ) a = 0
    · simp [h]
    rw [log_div h (hq a).ne', negMulLog]
    ring
  rw [funext e]
  have c (a : S) : Continuous fun p : Dist S => (p : S → ℝ) a :=
    (continuous_apply a).comp continuous_subtypeVal
  exact continuous_finsetSum _ fun a _ =>
    ((continuous_negMulLog.comp (c a)).neg).sub ((c a).mul_const _)

/-- The lower bound for one interior point. -/
lemma point (p : Dist S) (hp : p ∈ interior Γ) :
    ((-rel q p : ℝ) : EReal) ≤ liminf (rate q Γ) atTop := by
  obtain ⟨r, lim, tab⟩ := approximate p
  have l : Tendsto (fun n => ((-small S n - rel q (r n) : ℝ) : EReal)) atTop
      (𝓝 ((-rel q p : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    simpa using (smallLimit (S := S)).neg.sub (((continuousRel q hq).tendsto p).comp lim)
  rw [← l.liminf_eq]
  refine liminf_le_liminf ?_
  have near := lim.eventually (mem_interior_iff_mem_nhds.mp hp)
  filter_upwards [near, eventually_gt_atTop 0] with n hΓ hn
  obtain ⟨x, hx⟩ := tab n hn
  refine leRate q Γ hn _ ?_
  have t := ((certify q hq n hn).2 (freq x) (mem_image_of_mem _ (mem_univ x))).1
  have e : exp (n * (-small S n - rel q (r n))) =
      (((n:ℝ) + 1) ^ Fintype.card S)⁻¹ * exp (-(n * D univ (freq x) q.w)) := by
    rw [← smallExp hn, ← exp_neg, ← exp_add, hx, rel]
    congr 1
    ring
  rw [e]
  exact t.trans (eventMono _ fun y hy => ⟨r n, hΓ, hx.symm.trans hy.symm⟩)

/-- prob.entropy.sanov.proof, step 2. -/
theorem lower : -inf q (interior Γ) ≤ liminf (rate q Γ) atTop := by
  rw [EReal.neg_le]
  refine le_iInf₂ fun p hp => ?_
  rw [EReal.neg_le, ← EReal.coe_neg]
  exact point q hq Γ p hp

/-- The upper limit, by step 1. -/
lemma upperLimit : limsup (rate q Γ) atTop ≤ -inf q Γ := by
  rcases Γ.eq_empty_or_nonempty with rfl|h
  · have z : rate q ∅ =ᶠ[atTop] fun _ => (⊥ : EReal) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [rate, probEmpty, ENNReal.ofReal_zero, ENNReal.log_zero]
      exact EReal.bot_div_of_pos_ne_top (by exact_mod_cast hn) (EReal.natCast_ne_top n)
    rw [limsup_congr z, limsup_const]
    exact bot_le
  obtain ⟨d, e, hd⟩ := real q hq Γ h
  have l : Tendsto (fun n => ((small S n - d : ℝ) : EReal)) atTop (𝓝 ((-d : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    simpa using (smallLimit (S := S)).sub_const d
  rw [e, ← EReal.coe_neg, ← l.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine rateLe q Γ hn _ ((above q hq Γ hn d hd).trans_eq ?_)
  rw [← smallExp hn, ← exp_add]
  congr 1
  ring

/-- prob.entropy.sanov.proof: both bounds and the limit. -/
theorem certify :
    (∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (prob q Γ n) ≤
      ((n:ENNReal) + 1) ^ Fintype.card S * EReal.exp (-((n : EReal) * inf q Γ))) ∧
    -inf q (interior Γ) ≤ liminf (rate q Γ) atTop ∧
    (inf q (interior Γ) = inf q Γ → Tendsto (rate q Γ) atTop (𝓝 (-inf q Γ))) :=
  ⟨fun _ => upper q hq Γ, lower q hq Γ, fun h =>
    tendsto_of_le_liminf_of_limsup_le (h ▸ lower q hq Γ) (upperLimit q hq Γ)⟩

end Arche.Lessons.Entropy.Sanov
