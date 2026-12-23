import Arche.Lessons.Species.FalseEqualCounts
import Arche.Lessons.Species.Connected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Races with ties: the species of ordered partitions, its series, a recursion and an infinite sum.
-/

namespace Arche.Lessons.Species.OrderedPartitions
open Shared Shared.Joyal Operations PowerSeries Finset

/-- The results of a race on the set `U` of runners: `x` is not slower than `y`. Any two runners
are compared, and ties are allowed. -/
abbrev Result (U : Type) :=
  {r : U → U → Prop // (∀ x y, r x y ∨ r y x) ∧ ∀ x y z, r x y → r y z → r x z}

/-- The number `r_n`. -/
noncomputable def races (n : ℕ) : ℕ := Nat.card (Result (Fin n))

/-- The species `L ∘ E₊`: a partition into nonempty groups and a linear order of the groups. -/
abbrev groups : Joyal := comp orders (plus sets)

/-- The result that belongs to an ordered partition. -/
def toResult {U : Type} [Finite U] (t : groups.Str U) : Result U :=
  ⟨fun x y => ¬ t.2.1.1 (Quotient.mk _ y) (Quotient.mk _ x), by
    have := t.2.1.2
    refine ⟨fun x y => ?_, fun x y z h₁ h₂ h => ?_⟩
    · by_contra! h
      exact asymm_of t.2.1.1 h.1 h.2
    · rcases trichotomous_of t.2.1.1 (Quotient.mk _ y) (Quotient.mk _ x) with a | a | a
      · exact h₁ a
      · exact h₂ (a ▸ h)
      · exact h₂ (trans_of t.2.1.1 h a)⟩

lemma toResult_bijective (U : Type) [Finite U] :
    Function.Bijective (toResult : groups.Str U → Result U) := by
  constructor
  · intro t u h
    have e (x y : U) : t.2.1.1 (Quotient.mk _ x) (Quotient.mk _ y) ↔
        u.2.1.1 (Quotient.mk _ x) (Quotient.mk _ y) :=
      not_iff_not.mp (iff_of_eq (congrFun (congrFun (congrArg Subtype.val h) y) x))
    have key (v : groups.Str U) (x y : U) : v.1 x y ↔
        ¬ v.2.1.1 (Quotient.mk _ x) (Quotient.mk _ y) ∧ ¬ v.2.1.1 (Quotient.mk _ y) (Quotient.mk _ x) := by
      have := v.2.1.2
      rw [← Quotient.eq (r := v.1)]
      constructor
      · intro h; rw [h]; exact ⟨irrefl_of v.2.1.1 _, irrefl_of v.2.1.1 _⟩
      · rintro ⟨h₁, h₂⟩
        exact ((trichotomous_of v.2.1.1 _ _).resolve_left h₁).resolve_right h₂
    refine comp_ext (Setoid.ext fun x y => by rw [key t, key u, e, e]) ?_ fun x => rfl
    refine Subtype.ext (funext₂ fun p q => ?_)
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact propext (e _ _)
  · rintro ⟨r, tot, tr⟩
    let s : Setoid U := ⟨fun x y => r x y ∧ r y x, fun x => ⟨(tot x x).elim id id, (tot x x).elim id id⟩,
      fun h => ⟨h.2, h.1⟩, fun h k => ⟨tr _ _ _ h.1 k.1, tr _ _ _ k.2 h.2⟩⟩
    let lt : Quotient s → Quotient s → Prop := Quotient.lift₂ (fun x y => ¬ r y x) <| by
      intro a b c d h k
      exact propext (not_congr ⟨fun l => tr _ _ _ k.2 (tr _ _ _ l h.1),
        fun l => tr _ _ _ k.1 (tr _ _ _ l h.2)⟩)
    have st : IsStrictTotalOrder (Quotient s) lt :=
      { trichotomous := by
          rintro ⟨x⟩ ⟨y⟩ h₁ h₂
          exact Quotient.sound ⟨not_not.mp h₂, not_not.mp h₁⟩
        irrefl := by rintro ⟨x⟩ h; exact h ((tot x x).elim id id)
        trans := by
          rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ h₁ h₂ h
          exact h₁ (tr _ _ _ ((tot y z).resolve_right h₂) h) }
    refine ⟨⟨s, ⟨lt, st⟩, fun q => ⟨(), ?_⟩⟩, Subtype.ext (funext₂ fun x y => ?_)⟩
    · obtain ⟨x, rfl⟩ := q.exists_rep
      exact ⟨⟨x, rfl⟩⟩
    · exact propext not_not

/-! ### Step 1: the series -/

lemma egf_orders : egf orders * (1 - X) = 1 := by
  have : egf orders = PowerSeries.mk 1 := by
    ext n
    simp [egf, FalseEqualCounts.count_orders, Nat.factorial_ne_zero]
  rw [this]
  ext n
  rcases n with _ | n <;> simp [mul_sub, coeff_succ_mul_X, coeff_one]

lemma egf_plus : egf (plus sets) = PowerSeries.exp ℚ - 1 := by
  ext n
  have h : (plus sets).count n = if n = 0 then 0 else 1 := by
    split
    · subst n
      have : IsEmpty ((plus sets).Str (Fin 0)) := ⟨fun a => a.2.elim Fin.elim0⟩
      exact Nat.card_of_isEmpty
    · rename_i h
      have : Unique ((plus sets).Str (Fin n)) :=
        ⟨⟨⟨(), ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩⟩⟩, fun a => Subtype.ext rfl⟩
      exact Nat.card_unique
  rcases n with _ | n <;> simp [egf, h, coeff_exp, coeff_one]

lemma hasSubst_exp : HasSubst (PowerSeries.exp ℚ - 1) := .of_constantCoeff_zero' (by simp)

/-- The series of `r_n` is `1/(2 - e^x)`. -/
theorem series_races : (PowerSeries.mk fun n => (races n : ℚ) / n.factorial) *
    (2 - PowerSeries.exp ℚ) = 1 := by
  have h : (PowerSeries.mk fun n => (races n : ℚ) / n.factorial) = egf groups := by
    ext n
    have : groups.count n = races n := Nat.card_congr (Equiv.ofBijective _ (toResult_bijective (Fin n)))
    simp [egf, this]
  have h₀ : IsEmpty ((plus sets).Str Empty) := ⟨fun a => a.2.elim Empty.elim⟩
  rw [h, (operations orders (plus sets)).2.2.2 h₀, egf_plus]
  have e := congrArg (PowerSeries.subst (PowerSeries.exp ℚ - 1)) egf_orders
  rw [subst_mul hasSubst_exp, subst_sub hasSubst_exp, subst_X hasSubst_exp,
    ← coe_substAlgHom hasSubst_exp, map_one] at e
  have t : (1 : ℚ⟦X⟧) - (PowerSeries.exp ℚ - 1) = 2 - PowerSeries.exp ℚ := by ring
  rw [t] at e
  rw [← coe_substAlgHom hasSubst_exp, e]

/-! ### Step 2: the recursion, the values and the infinite sum -/

/-- Multiply by `2 - e^x` and compare coefficients. -/
lemma double (n : ℕ) (hn : 1 ≤ n) :
    2 * races n = ∑ k ∈ range (n + 1), n.choose k * races (n - k) := by
  have h := congrArg (fun p => (n.factorial : ℚ) * coeff n p) series_races
  have z : coeff n (1 : ℚ⟦X⟧) = 0 := by rw [coeff_one, ite_eq_right (by omega)]
  have t : (2 : ℚ⟦X⟧) = PowerSeries.C 2 := (map_ofNat _ 2).symm
  simp only [mul_sub, map_sub, z, mul_zero] at h
  rw [mul_comm _ (PowerSeries.exp ℚ), mul_comm _ (2 : ℚ⟦X⟧), t, coeff_C_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk, Finset.mul_sum] at h
  have f : (n.factorial : ℚ) * (2 * (races n / n.factorial)) = 2 * races n := by field_simp
  rw [f, sub_eq_zero] at h
  have h' : (2 * races n : ℚ) = ∑ k ∈ range (n + 1), (n.choose k * races (n - k) : ℚ) := by
    rw [h]
    refine sum_congr rfl fun k hk => ?_
    have hk : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have f : (n.factorial : ℚ) = n.choose k * k.factorial * (n - k).factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hk]; push_cast; ring
    simp only [coeff_exp, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
    rw [f]
    field_simp
  exact_mod_cast h'

theorem recursion (n : ℕ) (hn : 1 ≤ n) :
    races n = ∑ k ∈ Icc 1 n, n.choose k * races (n - k) := by
  have h := double n hn
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero] at h
  have : Ico (0 + 1) (n + 1) = Icc 1 n := rfl
  rw [this] at h
  omega

theorem values : [races 0, races 1, races 2, races 3, races 4] = [1, 1, 3, 13, 75] := by
  have r₀ : races 0 = 1 := by
    have h := congrArg constantCoeff series_races
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_mk] at h
    have t : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat _ 2
    rw [map_sub, t, constantCoeff_exp] at h
    norm_num at h
    exact_mod_cast h
  have r₁ := double 1 (by omega)
  have r₂ := double 2 (by omega)
  have r₃ := double 3 (by omega)
  have r₄ := double 4 (by omega)
  simp [sum_range_succ, Nat.choose] at r₁ r₂ r₃ r₄
  simp only [List.cons.injEq, and_true]
  omega

/-- The terms of the double series. -/
noncomputable def term (x : ℝ) (p : ℕ × ℕ) : ℝ := (p.1 * x) ^ p.2 / p.2.factorial / 2 ^ (p.1 + 1)

lemma row (x : ℝ) (j : ℕ) :
    HasSum (fun n => term x (j, n)) (Real.exp x ^ j / 2 ^ (j + 1)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((j : ℝ) * x)).div_const (2 ^ (j + 1))
  rwa [← Real.exp_eq_exp_ℝ, Real.exp_natCast_mul] at h

lemma geometric {x : ℝ} (hx : x < Real.log 2) :
    HasSum (fun j : ℕ => Real.exp x ^ j / 2 ^ (j + 1)) (1 / (2 - Real.exp x)) := by
  have h : Real.exp x < 2 := (Real.lt_log_iff_exp_lt two_pos).mp hx
  have g := (hasSum_geometric_of_lt_one (r := Real.exp x / 2) (by positivity) (by linarith)).mul_left
    (1 / 2)
  convert g using 1
  · funext j; rw [div_pow, pow_succ]; field_simp
  · have : 2 - Real.exp x ≠ 0 := by linarith
    field_simp

/-- For `x` near `0` the terms may be summed in any order. -/
lemma summable_term {x : ℝ} (hx : |x| < Real.log 2) : Summable (term x) := by
  have p : Summable (term |x|) := by
    refine (summable_prod_of_nonneg fun q => by simp only [term]; positivity).mpr
      ⟨fun j => (row _ j).summable, ?_⟩
    simp only [(row _ _).tsum_eq]
    exact (geometric hx).summable
  refine .of_norm (p.congr fun q => ?_)
  simp [term]

/-- The number `∑ j^n / 2^(j+1)`. -/
noncomputable def total (n : ℕ) : ℝ := ∑' j : ℕ, (j : ℝ) ^ n / 2 ^ (j + 1)

lemma column (x : ℝ) (n : ℕ) : ∑' j, term x (j, n) = total n / n.factorial * x ^ n := by
  rw [total, div_mul_eq_mul_div, ← tsum_mul_right, ← tsum_div_const]
  refine tsum_congr fun j => ?_
  simp only [term, mul_pow]; ring

lemma summable_total (n : ℕ) : Summable fun j : ℕ => (j : ℝ) ^ n / 2 ^ (j + 1) := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := (summable_term (x := Real.log 2 / 2) (by rw [abs_of_pos (by linarith)]; linarith)).prod_symm.prod_factor n
  have c : (Real.log 2 / 2) ^ n ≠ 0 := by positivity
  refine (h.mul_left (n.factorial / (Real.log 2 / 2) ^ n)).congr fun j => ?_
  simp only [term, Prod.swap_prod_mk, mul_pow]
  field_simp

/-- Ordered by powers of `x`, the double series is `∑ total n x^n/n!`. -/
lemma sum_total {x : ℝ} (hx : |x| < Real.log 2) :
    (Summable fun n => ‖total n / n.factorial * x ^ n‖) ∧
      ∑' n, total n / n.factorial * x ^ n = 1 / (2 - Real.exp x) := by
  have s := summable_term hx
  have s' : Summable fun q => ‖term x q‖ := summable_abs_iff.mpr s
  constructor
  · have := s'.prod_symm.prod
    refine this.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [← column]
    exact norm_tsum_le_tsum_norm (s'.prod_symm.prod_factor n)
  · simp_rw [← column]
    refine (Summable.tsum_comm (f := fun j n => term x (j, n)) s).trans ?_
    simp only [(row _ _).tsum_eq]
    exact (geometric (lt_of_abs_lt hx)).tsum_eq

/-- Both series multiplied with `2 - e^x` give `1`; a power series is determined by its sum. -/
lemma series_total : (PowerSeries.mk fun n => total n / n.factorial) *
    (2 - PowerSeries.exp ℝ) = 1 := by
  set p := (PowerSeries.mk fun n => total n / n.factorial) * (2 - PowerSeries.exp ℝ) with hp
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  have near : ∀ᶠ x : ℝ in nhds 0, |x| < Real.log 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) l] with x hx
    simpa using hx
  have t : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat _ 2).symm
  have key {x : ℝ} (hx : |x| < Real.log 2) : HasSum (fun n => coeff n p * x ^ n) 1 := by
    have e₁ : HasSum (fun n => coeff n (PowerSeries.exp ℝ) * x ^ n) (Real.exp x) := by
      have := NormedSpace.expSeries_div_hasSum_exp x
      rw [← Real.exp_eq_exp_ℝ] at this
      refine this.congr_fun fun n => ?_
      simp [coeff_exp]; ring
    have e₂ : HasSum (fun n => coeff n (2 : ℝ⟦X⟧) * x ^ n) 2 := by
      have := hasSum_single (f := fun n => coeff n (2 : ℝ⟦X⟧) * x ^ n) 0 fun n hn => by
        simp [t, coeff_C, hn]
      simpa [t] using this
    have e : HasSum (fun n => coeff n (2 - PowerSeries.exp ℝ) * x ^ n) (2 - Real.exp x) := by
      simpa [sub_mul] using e₂.sub e₁
    obtain ⟨s₁, s₂⟩ := sum_total hx
    have ne : 2 - Real.exp x ≠ 0 := by
      have := (Real.lt_log_iff_exp_lt two_pos).mp (lt_of_abs_lt hx)
      linarith
    have q := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s₁ (summable_abs_iff.mpr e.summable)
    have q' := (summable_norm_sum_mul_antidiagonal_of_summable_norm s₁ (summable_abs_iff.mpr e.summable)).of_norm
    rw [s₂, e.tsum_eq, one_div_mul_cancel ne] at q
    have r := q'.hasSum
    rw [← q] at r
    refine r.congr_fun fun n => ?_
    rw [hp, coeff_mul, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [← mem_antidiagonal.mp hk, pow_add, coeff_mk]
    ring
  have h₁ : HasFPowerSeriesAt (fun _ : ℝ => (1 : ℝ))
      (FormalMultilinearSeries.ofScalars ℝ fun n => coeff n p) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [near] with x hx
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using key hx
  have h₂ : HasFPowerSeriesAt (fun _ : ℝ => (1 : ℝ))
      (FormalMultilinearSeries.ofScalars ℝ fun n => coeff n (1 : ℝ⟦X⟧)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine .of_forall fun x => ?_
    have := hasSum_single (f := fun n => x ^ n • coeff n (1 : ℝ⟦X⟧)) 0 fun n hn => by
      simp [coeff_one, hn]
    simpa [FormalMultilinearSeries.coeff_ofScalars] using this
  ext n
  have := congrArg (fun q => FormalMultilinearSeries.coeff q n) (h₁.eq_formalMultilinearSeries h₂)
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this

theorem infiniteSum (n : ℕ) : HasSum (fun j : ℕ => (j : ℝ) ^ n / 2 ^ (j + 1)) (races n) := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℝ)) series_races
  rw [map_mul, map_sub, map_exp, map_one, map_ofNat] at h
  have u := (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h) (h.trans series_total.symm))
  have c := congrArg (coeff n) u
  simp only [coeff_map, coeff_mk, map_div₀, map_natCast] at c
  have e : (races n : ℝ) = total n := by
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    exact (div_left_inj₀ this).mp c
  rw [e]
  exact (summable_total n).hasSum

/-- `x.comb.species.ordered-partitions.solution`. -/
theorem solution :
    (PowerSeries.mk fun n => (races n : ℚ) / n.factorial) = (2 - PowerSeries.exp ℚ)⁻¹ ∧
    (∀ n, 1 ≤ n → races n = ∑ k ∈ Icc 1 n, n.choose k * races (n - k)) ∧
    (∀ n, HasSum (fun j : ℕ => (j : ℝ) ^ n / 2 ^ (j + 1)) (races n : ℝ)) ∧
    [races 0, races 1, races 2, races 3, races 4] = [1, 1, 3, 13, 75] := by
  refine ⟨?_, recursion, infiniteSum, values⟩
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by
    rw [map_sub, constantCoeff_exp, show constantCoeff (2 : ℚ⟦X⟧) = 2 from map_ofNat _ 2]; norm_num)]
  exact series_races

end Arche.Lessons.Species.OrderedPartitions
