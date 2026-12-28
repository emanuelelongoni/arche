import Arche.Lessons.Next.N14Return.Times
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A rotation that the factorials do not bring back. -/

open MeasureTheory Finset Nat
namespace Arche.Lessons.Next.N14Return.FalseMultiples
open Times

/-- The members `⌊k/2⌋/k!` of the series. The ones with `k = 0` and `k = 1` are `0`. -/
noncomputable def term (k : ℕ) : ℝ := ((k/2 : ℕ):ℝ)/k !

lemma term_nonneg (k : ℕ) : 0 ≤ term k := by unfold term; positivity

lemma summable_term : Summable term := by
  refine Summable.of_nonneg_of_le term_nonneg (fun k => ?_) (Real.summable_pow_div_factorial 2)
  have : k/2 ≤ 2^k := (Nat.div_le_self _ _).trans Nat.lt_two_pow_self.le
  have : ((k/2:ℕ):ℝ) ≤ 2^k := by exact_mod_cast this
  unfold term
  gcongr

/-- The angle `α = ∑ ⌊k/2⌋/k!`. -/
noncomputable def angle : ℝ := ∑' k, term k

/-- The number `ρ_n`. -/
noncomputable def rho (n : ℕ) : ℝ :=
  ((n+1)/2 : ℕ)/((n:ℝ)+1) + ∑' i : ℕ, (((n+2+i)/2 : ℕ):ℝ)*n !/(n+2+i)!

/-- Up to an integer `n! α` is `ρ_n`. -/
lemma angle_mod (n : ℕ) : ∃ z : ℤ, (n !:ℝ)*angle = z+rho n := by
  -- the members with `k ≤ n` become integers
  have int (k : ℕ) (hk : k ≤ n) : (n !:ℝ)*term k = ((n !/k !*(k/2) : ℕ):ℝ) := by
    have h0 : (k !:ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_div (Nat.factorial_dvd_factorial hk) h0, term]
    ring
  refine ⟨((∑ k ∈ range (n+1), n !/k !*(k/2) : ℕ):ℤ), ?_⟩
  have split := summable_term.sum_add_tsum_nat_add (n+1)
  have tail := ((summable_nat_add_iff (n+1)).mpr summable_term).tsum_eq_zero_add
  rw [angle, ← split, tail, mul_add, mul_add, mul_sum, rho, ← tsum_mul_left]
  congr 1
  · push_cast
    refine sum_congr rfl fun k hk => ?_
    rw [int k (by rw [mem_range] at hk; omega)]
    push_cast; rfl
  · congr 1
    · have h0 : (n !:ℝ) ≠ 0 := by positivity
      have h1 : (n:ℝ)+1 ≠ 0 := by positivity
      rw [zero_add, term, Nat.factorial_succ]
      push_cast
      field_simp
    · refine tsum_congr fun i => ?_
      rw [show i+1+(n+1) = n+2+i by omega, term]
      ring

/-- The first member of `ρ_n` is `1/2` or at least `1/3`. -/
lemma first_member {n : ℕ} (hn : 1 ≤ n) : 1/3 ≤ (((n+1)/2 : ℕ):ℝ)/((n:ℝ)+1) ∧
    (((n+1)/2 : ℕ):ℝ)/((n:ℝ)+1) ≤ 1/2 := by
  have h : (0:ℝ) < n+1 := by positivity
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have e : (n+1)/2 = k := by omega
    have k1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have : (n:ℝ) = k+k := by exact_mod_cast hk
    rw [e, le_div_iff₀ h, div_le_iff₀ h, this]
    constructor <;> linarith
  · have e : (n+1)/2 = k+1 := by omega
    have : (n:ℝ) = 2*k+1 := by exact_mod_cast hk
    have : (0:ℝ) ≤ k := by positivity
    rw [e, le_div_iff₀ h, div_le_iff₀ h]
    push_cast
    constructor <;> linarith

/-- One of the other members, compared with a geometric series. -/
lemma member (n i : ℕ) : (((n+2+i)/2 : ℕ):ℝ)*n !/(n+2+i)! ≤ n !/(2*(n+1+i)!) ∧
    (n !:ℝ)/(2*(n+1+i)!) ≤ 1/(2*(n+1))*(1/((n:ℝ)+2))^i := by
  have f1 : (0:ℝ) < n ! := by positivity
  have f2 : (0:ℝ) < (n+1+i)! := by positivity
  constructor
  · have half : (((n+2+i)/2 : ℕ):ℝ) ≤ (n+1+i+1)/2 := by
      have := Nat.cast_div_le (α := ℝ) (m := n+2+i) (n := 2)
      push_cast at this
      linarith
    rw [show n+2+i = n+1+i+1 by omega] at half ⊢
    rw [Nat.factorial_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    calc (((n+1+i+1)/2 : ℕ):ℝ)*n !*(2*(n+1+i)!) = (((n+1+i+1)/2 : ℕ):ℝ)*(n !*(2*(n+1+i)!)) := by ring
      _ ≤ ((n+1+i+1)/2:ℝ)*(n !*(2*(n+1+i)!)) := by gcongr
      _ = _ := by ring
  · have : (n+1)!*(n+1+1)^i ≤ (n+1+i)! := Nat.factorial_mul_pow_le_factorial
    have : ((n+1)!*(n+1+1)^i : ℝ) ≤ (n+1+i)! := by exact_mod_cast this
    rw [Nat.factorial_succ] at this
    push_cast at this
    rw [one_div_pow, _root_.div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : ((n:ℝ)+1+1) = n+2 := by ring
    rw [e] at this
    linarith

/-- The geometric series and its sum. -/
lemma geometric {n : ℕ} : HasSum (fun i : ℕ => 1/(2*(n+1))*(1/((n:ℝ)+2))^i)
    ((n+2)/(2*(n+1)^2)) := by
  have n0 : (0:ℝ) ≤ n := by positivity
  have h := (hasSum_geometric_of_lt_one (r := 1/((n:ℝ)+2)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith)).mul_left (1/(2*((n:ℝ)+1)))
  convert h using 1
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h3 : 1-1/((n:ℝ)+2) = (n+1)/(n+2) := by field_simp; ring
  rw [h3]
  field_simp

/-- The bounds for `ρ_n`. -/
lemma rho_bounds {n : ℕ} (hn : 1 ≤ n) : 1/3 ≤ rho n ∧ rho n < 7/8 := by
  obtain ⟨l, u⟩ := first_member hn
  have le (i : ℕ) := (member n i).1.trans (member n i).2
  have nonneg (i : ℕ) : 0 ≤ (((n+2+i)/2 : ℕ):ℝ)*n !/(n+2+i)! := by positivity
  have strict : (((n+2+2)/2 : ℕ):ℝ)*n !/(n+2+2)! < 1/(2*(n+1))*(1/((n:ℝ)+2))^2 := by
    refine (member n 2).1.trans_lt ?_
    rw [show n+1+2 = n+1+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
      one_div_pow, _root_.div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have f1 : (0:ℝ) < n ! := by positivity
    have : (0:ℝ) < n !*((n+1)*(n+2)) := by positivity
    nlinarith
  have rest := Summable.tsum_lt_tsum_of_nonneg nonneg le strict (geometric (n := n)).summable
  rw [geometric.tsum_eq] at rest
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have small : ((n:ℝ)+2)/(2*(n+1)^2) ≤ 3/8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have pos : 0 ≤ ∑' i : ℕ, (((n+2+i)/2 : ℕ):ℝ)*n !/(n+2+i)! := tsum_nonneg nonneg
  unfold rho
  exact ⟨by linarith, by linarith⟩

/-! ### The arc -/

/-- The arc of the points `x` with `0 ≤ x < 1/8`. -/
noncomputable def arc : Set UnitAddCircle := (fun t : ℝ => (t:UnitAddCircle)) '' Set.Ico 0 (1/8)

lemma arc_eq : arc = {y | ((AddCircle.measurableEquivIco 1 0 y : Set.Ico (0:ℝ) (0+1)):ℝ) < 1/8} := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have : t ∈ Set.Ico (0:ℝ) (0+1) := ⟨ht.1, by have := ht.2; linarith⟩
    change ((AddCircle.equivIco 1 0 (t:UnitAddCircle) : Set.Ico (0:ℝ) (0+1)):ℝ) < 1/8
    rw [AddCircle.equivIco_coe_eq this]
    exact ht.2
  · intro h
    exact ⟨_, ⟨(AddCircle.measurableEquivIco 1 0 y).2.1, h⟩, AddCircle.coe_equivIco⟩

lemma measurableSet_arc : MeasurableSet arc := by
  rw [arc_eq]
  exact (measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable) measurableSet_Iio

lemma volume_arc : volume arc = ENNReal.ofReal (1/8) := by
  rw [AddCircle.add_projection_respects_measure 1 (-(1/2)) measurableSet_arc]
  have : (QuotientAddGroup.mk ⁻¹' arc ∩ Set.Ioc (-(1/2)) (-(1/2)+1) : Set ℝ) = Set.Ico 0 (1/8) := by
    ext s
    constructor
    · rintro ⟨⟨t, ht, e⟩, h1, h2⟩
      obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ) (x := t-s)).mp
        (by rw [AddCircle.coe_sub]; exact sub_eq_zero.mpr e)
      have h3 := ht.1
      have h4 := ht.2
      rw [zsmul_eq_mul, mul_one] at hz
      have z1 : (z:ℝ) < 1 := by linarith
      have z2 : (-1:ℝ) < z := by linarith
      have z1 : z < 1 := by exact_mod_cast z1
      have z2 : -1 < z := by exact_mod_cast z2
      have : z = 0 := by omega
      rw [this, Int.cast_zero] at hz
      rwa [show s = t by linarith]
    · intro h
      exact ⟨⟨s, h, rfl⟩, by have := h.1; linarith, by have := h.2; linarith⟩
  rw [this, Real.volume_Ico, sub_zero]

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩

/-- The rotation by `α`. -/
noncomputable def turn (x : UnitAddCircle) : UnitAddCircle := x+(angle:UnitAddCircle)

lemma turn_preserves : MeasurePreserving turn volume volume := measurePreserving_add_right _ _

/-- After `n!` steps a point has moved by `ρ_n`. -/
lemma turn_factorial (n : ℕ) (x : UnitAddCircle) : turn^[n !] x = x+(rho n:UnitAddCircle) := by
  obtain ⟨z, hz⟩ := angle_mod n
  have : turn^[n !] x = x+n ! • (angle:UnitAddCircle) := by
    unfold turn; rw [add_right_iterate]
  rw [this, ← AddCircle.coe_nsmul, nsmul_eq_mul, hz, AddCircle.coe_add,
    (AddCircle.coe_eq_zero_iff (1:ℝ) (x := (z:ℝ))).mpr ⟨z, by simp⟩, zero_add]

/-- If `x` and `T^{n!}(x)` were in the arc, `ρ_n` would be nearer than `1/8` to an integer. -/
lemma disjoint {n : ℕ} (hn : 1 ≤ n) : arc ∩ turn^[n !] ⁻¹' arc = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨⟨s, hs, rfl⟩, h⟩
  rw [Set.mem_preimage, turn_factorial] at h
  obtain ⟨t, ht, e⟩ := h
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ) (x := s+rho n-t)).mp
    (by rw [AddCircle.coe_sub, AddCircle.coe_add]; exact sub_eq_zero.mpr e.symm)
  rw [zsmul_eq_mul, mul_one] at hz
  obtain ⟨l, u⟩ := rho_bounds hn
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := ht
  have z1 : (z:ℝ) < 1 := by linarith
  have z2 : (0:ℝ) < z := by linarith
  have z1 : z < 1 := by exact_mod_cast z1
  have z2 : 0 < z := by exact_mod_cast z2
  omega

/-- `ana.recurrence.false-multiples.witness`. The set of the factorials contains a multiple of every
`q ≥ 1`. For `α = ∑ ⌊k/2⌋/k!` the number `n! α` is up to an integer the number `ρ_n`, and
`1/3 ≤ ρ_n < 7/8`. So the rotation of the circle `ℝ/ℤ` by `α`, which preserves the length, carries no
point of the arc `[0, 1/8)` into the arc after `n!` steps, and the factorials can be avoided. This
refutes the claim. Conversely a set without a multiple of some `q ≥ 2` can be avoided. -/
theorem falseMultiples :
    (∀ q ≥ 1, ∃ n ∈ {m | ∃ n ≥ 1, m = n !}, q ∣ n) ∧
    (HasSum (fun k : ℕ => ((k/2 : ℕ):ℝ)/k !) angle ∧ ∀ n ≥ 1,
      (∃ z : ℤ, (n !:ℝ)*angle = z+rho n) ∧ 1/3 ≤ rho n ∧ rho n < 7/8) ∧
    (MeasurePreserving (fun x : UnitAddCircle => x+(angle:UnitAddCircle)) volume volume ∧
      MeasurableSet arc ∧ volume arc = ENNReal.ofReal (1/8) ∧ ∀ n ≥ 1,
        arc ∩ (fun x : UnitAddCircle => x+(angle:UnitAddCircle))^[n !] ⁻¹' arc = ∅) ∧
    ¬ Unavoidable {m | ∃ n ≥ 1, m = n !} ∧
    (¬ ∀ R : Set ℕ, (∀ n ∈ R, 1 ≤ n) → (∀ q ≥ 1, ∃ n ∈ R, q ∣ n) → Unavoidable R) ∧
    ∀ R : Set ℕ, (∃ q ≥ 2, ∀ n ∈ R, ¬ q ∣ n) → ¬ Unavoidable R := by
  have multiple : ∀ q ≥ 1, ∃ n ∈ {m | ∃ n ≥ 1, m = n !}, q ∣ n := fun q hq =>
    ⟨q !, ⟨q, hq, rfl⟩, Nat.dvd_factorial hq le_rfl⟩
  have avoided : ¬ Unavoidable {m | ∃ n ≥ 1, m = n !} := by
    intro un
    obtain ⟨_, ⟨n, hn, rfl⟩, pos⟩ := un UnitAddCircle volume turn turn_preserves arc
      measurableSet_arc (by rw [volume_arc]; simp)
    rw [disjoint hn, measure_empty] at pos
    exact lt_irrefl _ pos
  refine ⟨multiple, ⟨summable_term.hasSum, fun n hn => ⟨angle_mod n, rho_bounds hn⟩⟩,
    ⟨turn_preserves, measurableSet_arc, volume_arc, fun n hn => disjoint hn⟩, avoided,
    fun claim => avoided (claim _ ?_ multiple), fun R ⟨q, hq, h⟩ => avoided_by_cycle hq h⟩
  rintro _ ⟨n, _, rfl⟩
  exact Nat.factorial_pos n

end Arche.Lessons.Next.N14Return.FalseMultiples
