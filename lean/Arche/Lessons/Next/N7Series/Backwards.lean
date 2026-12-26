import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
Linear recurrences on all integers, and the numbers of ways to pay with coins. The sequence that
belongs to a fraction `P/Q` is continued to the negative integers, and there it belongs to
`-P(1/X)/Q(1/X)`.
-/

namespace Arche.Lessons.Next.N7Series.Backwards
open Polynomial Finset
open scoped LaurentSeries

/-! ### `comb.series.backwards` -/
section General
variable {K : Type*} [Field K]

/-- The recurrence `a n = c₁ a (n-1) + ⋯ + c_r a (n-r)` for all integers `n`. -/
def Rec (r : ℕ) (c : ℕ → K) (a : ℤ → K) : Prop :=
  ∀ n : ℤ, a n = ∑ i ∈ Icc 1 r, c i * a (n - i)

/-- The denominator `Q = 1 - c₁ X - ⋯ - c_r X ^ r`. -/
noncomputable def den (r : ℕ) (c : ℕ → K) : K[X] := 1 - ∑ i ∈ Icc 1 r, C (c i) * X ^ i

/-- The variable `X` in the field of Laurent series. -/
noncomputable def T : K⸨X⸩ := ((PowerSeries.X : PowerSeries K) : K⸨X⸩)

/-- The numbers `q₀ = 1` and `q_i = -c_i`. -/
lemma den_coeff (r : ℕ) (c : ℕ → K) (i : ℕ) :
    (den r c).coeff i = if i = 0 then 1 else if i ≤ r then -c i else 0 := by
  rw [den, coeff_sub, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, coeff_one, sum_ite_eq, mem_Icc]
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp
  · by_cases hi : i ≤ r <;> simp [hi, h.ne', Nat.one_le_iff_ne_zero]

lemma den_degree (r : ℕ) (c : ℕ → K) : (den r c).natDegree ≤ r :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [den_coeff, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma rec_iff (r : ℕ) (c : ℕ → K) (a : ℤ → K) :
    Rec r c a ↔ ∀ n : ℤ, ∑ i ∈ range (r + 1), (den r c).coeff i * a (n - i) = 0 := by
  refine forall_congr' fun n => ?_
  have h : range (r + 1) = insert 0 (Icc 1 r) := by ext; simp; omega
  rw [h, sum_insert (by simp)]
  have e : ∑ i ∈ Icc 1 r, (den r c).coeff i * a (n - i) = -∑ i ∈ Icc 1 r, c i * a (n - i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    rw [den_coeff, ite_eq_right (by omega), ite_eq_left this.2, neg_mul]
  rw [e, den_coeff]
  simp [← sub_eq_add_neg, sub_eq_zero]

/-- Step 1, uniqueness: the recurrence gives the next value, and since `c r ≠ 0` also the one
before. -/
lemma unique {r : ℕ} (hr : 1 ≤ r) {c : ℕ → K} (hc : c r ≠ 0) {a b : ℤ → K} (ha : Rec r c a)
    (hb : Rec r c b) (h : ∀ i : Fin r, a (i : ℕ) = b (i : ℕ)) : a = b := by
  have key : ∀ m : ℕ, ∀ n : ℤ, -m ≤ n → n < r + m → a n = b n := by
    intro m
    induction m with
    | zero =>
      intro n h₀ h₁
      have := h ⟨n.toNat, by omega⟩
      rwa [show ((n.toNat : ℕ) : ℤ) = n by omega] at this
    | succ m ih =>
      intro n h₀ h₁
      push_cast at h₀ h₁
      by_cases u : n = r + m
      · rw [ha n, hb n]
        refine sum_congr rfl fun i hi => ?_
        have := mem_Icc.mp hi
        rw [ih _ (by omega) (by omega)]
      by_cases l : n = -(m + 1)
      · have ea := ha (n + r)
        have eb := hb (n + r)
        obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        rw [sum_Icc_succ_top (by omega), add_sub_cancel_right] at ea eb
        rw [ih _ (by omega) (by omega), eb] at ea
        have e : ∑ i ∈ Icc 1 s, c i * a (n + (s + 1 : ℕ) - i) =
            ∑ i ∈ Icc 1 s, c i * b (n + (s + 1 : ℕ) - i) := by
          refine sum_congr rfl fun i hi => ?_
          have := mem_Icc.mp hi
          rw [ih _ (by omega) (by omega)]
        rw [e] at ea
        exact (mul_left_cancel₀ hc (add_left_cancel ea)).symm
      · exact ih n (by omega) (by omega)
  funext n
  exact key n.natAbs n (by omega) (by omega)

/-- Step 1, existence: one sequence is made forwards and one backwards. -/
lemma exists_rec {r : ℕ} (hr : 1 ≤ r) {c : ℕ → K} (hc : c r ≠ 0) (v : Fin r → K) :
    ∃ a : ℤ → K, Rec r c a ∧ ∀ i : Fin r, a (i : ℕ) = v i := by
  let E : LinearRecurrence K := ⟨r, fun i => c (r - i)⟩
  let F : LinearRecurrence K := ⟨r, fun i => if (i : ℕ) = 0 then (c r)⁻¹ else -((c r)⁻¹ * c i)⟩
  let f := E.mkSol v
  let g := F.mkSol fun i => v i.rev
  have hf (i : Fin r) : f i = v i := E.mkSol_eq_init v i
  have hg (i : Fin r) : g i = v i.rev := F.mkSol_eq_init _ i
  have rf (n : ℕ) : f (n + r) = ∑ i ∈ range r, c (r - i) * f (n + i) := by
    rw [← Fin.sum_univ_eq_sum_range fun i => c (r - i) * f (n + i)]
    exact E.is_sol_mkSol v n
  have rg (n : ℕ) : g n = ∑ i ∈ Icc 1 r, c i * g (n + i) := by
    have h : g (n + r) = ∑ i ∈ range r, (if i = 0 then (c r)⁻¹ else -((c r)⁻¹ * c i)) * g (n + i) := by
      rw [← Fin.sum_univ_eq_sum_range
        fun i => (if i = 0 then (c r)⁻¹ else -((c r)⁻¹ * c i)) * g (n + i)]
      exact F.is_sol_mkSol _ n
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [sum_range_succ'] at h
    rw [sum_Icc_succ_top (by omega), h]
    have e : ∑ i ∈ Icc 1 s, c i * g (n + i) = ∑ i ∈ range s, c (i + 1) * g (n + (i + 1)) := by
      rw [range_eq_Ico, sum_Ico_add' (fun i => c i * g (n + i)) 0 s 1]; rfl
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, neg_mul,
      sum_neg_distrib, mul_assoc, ← mul_sum, e]
    field_simp
    simp
  let a : ℤ → K := fun n => if 0 ≤ n then f n.toNat else g (r - 1 - n).toNat
  have af (n : ℕ) : a n = f n := by simp [a]
  have ag (n : ℤ) (h : n < r) : a n = g (r - 1 - n).toNat := by
    by_cases h₀ : 0 ≤ n
    · have e := hf ⟨n.toNat, by omega⟩
      have e' := hg ⟨(r - 1 - n).toNat, by omega⟩
      simp only [a, h₀, ite_true]
      rw [show f n.toNat = _ from e, show g (r - 1 - n).toNat = _ from e']
      congr 1
      ext
      simp only [Fin.val_rev]
      omega
    · simp [a, h₀]
  refine ⟨a, fun n => ?_, fun i => (af i).trans (hf i)⟩
  by_cases h : n < r
  · rw [ag n h, rg]
    refine sum_congr rfl fun i hi => ?_
    rw [ag _ (by omega)]
    congr 2
    omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + r : ℕ) := ⟨(n - r).toNat, by omega⟩
    rw [af, rf]
    refine sum_bij' (fun i _ => r - i) (fun i _ => r - i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; have := mem_range.mp hi; simp; omega
    · intro i hi; have := mem_Icc.mp hi; simp; omega
    · intro i hi; have := mem_range.mp hi; omega
    · intro i hi; have := mem_Icc.mp hi; omega
    · intro i hi
      have := mem_range.mp hi
      rw [show ((m + r : ℕ) : ℤ) - (r - i : ℕ) = (m + i : ℕ) by omega, af]

/-- The coefficient of `X ^ n` in `Q · ∑ a_n X ^ n`. -/
lemma coeff_den_mul {r : ℕ} {Q : K[X]} (hQ : Q.natDegree ≤ r) (B : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n ((Q : PowerSeries K) * B) =
      ∑ i ∈ range (r + 1), if i ≤ n then Q.coeff i * PowerSeries.coeff (n - i) B else 0 := by
  conv_lhs => rw [Q.as_sum_range' (r + 1) (by omega)]
  rw [← coeToPowerSeries.ringHom_apply, map_sum, sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeToPowerSeries.ringHom_apply, ← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

/-- Step 2: for `n ≤ r` the part of the sum with `i > n` is `-p_n`. -/
lemma missing {r : ℕ} {Q P : K[X]} (hQ : Q.natDegree ≤ r) {a : ℤ → K}
    (ha : ∀ n : ℤ, ∑ i ∈ range (r + 1), Q.coeff i * a (n - i) = 0)
    (h : (Q : PowerSeries K) * PowerSeries.mk (fun n : ℕ => a n) = P) (n : ℤ) :
    ∑ i ∈ range (r + 1), (if n < i then Q.coeff i * a (n - i) else 0) =
      -if 0 ≤ n then P.coeff n.toNat else 0 := by
  have low : ∑ i ∈ range (r + 1), (if (i : ℤ) ≤ n then Q.coeff i * a (n - i) else 0) =
      if 0 ≤ n then P.coeff n.toNat else 0 := by
    split_ifs with h₀
    · rw [← coeff_coe, ← h, coeff_den_mul hQ]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : (i : ℤ) ≤ n
      · rw [ite_eq_left hi, ite_eq_left (by omega), PowerSeries.coeff_mk]
        congr 2
        omega
      · rw [ite_eq_right hi, ite_eq_right (by omega)]
    · exact sum_eq_zero fun i _ => ite_eq_right (by omega)
  rw [← low, eq_neg_iff_add_eq_zero, ← sum_add_distrib]
  refine Eq.trans ?_ (ha n)
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : n < i
  · simp [hi]
  · simp [hi, not_lt.mp hi]

/-- `Q* = ∑ q_i X ^ (r - i)`. -/
lemma reflect_eq {r : ℕ} {Q : K[X]} (hQ : Q.natDegree ≤ r) :
    reflect r Q = ∑ i ∈ range (r + 1), C (Q.coeff i) * X ^ (r - i) := by
  let φ : K[X] →+ K[X] := ⟨⟨reflect r, reflect_zero⟩, fun f g => reflect_add f g r⟩
  change φ Q = _
  conv_lhs => rw [Q.as_sum_range' (r + 1) (by omega), map_sum]
  refine sum_congr rfl fun i hi => ?_
  change reflect r (monomial i (Q.coeff i)) = _
  rw [← C_mul_X_pow_eq_monomial, reflect_C_mul_X_pow, revAt_le (by have := mem_range.mp hi; omega)]

/-- The series `∑_{n ≥ 1} a_{-n} X ^ n`. -/
def past (a : ℤ → K) : PowerSeries K := PowerSeries.mk fun n => if n = 0 then 0 else a (-n)

/-- Step 3: `Q* B = -P*`. -/
lemma step3 {r : ℕ} {Q P : K[X]} (hQ : Q.natDegree ≤ r) (hP : P.degree < r) {a : ℤ → K}
    (ha : ∀ n : ℤ, ∑ i ∈ range (r + 1), Q.coeff i * a (n - i) = 0)
    (h : (Q : PowerSeries K) * PowerSeries.mk (fun n : ℕ => a n) = P) :
    (reflect r Q : PowerSeries K) * past a = -(reflect r P : PowerSeries K) := by
  ext m
  have hr : P.coeff r = 0 := coeff_eq_zero_of_degree_lt hP
  have right : PowerSeries.coeff m (-(reflect r P : PowerSeries K)) =
      -if 0 ≤ (r : ℤ) - m then P.coeff ((r : ℤ) - m).toNat else 0 := by
    rw [map_neg, coeff_coe, coeff_reflect]
    congr 1
    split_ifs with hm
    · rw [revAt_le (by omega)]; congr 1; omega
    · rw [revAt_eq_self_of_lt (by omega)]
      exact coeff_eq_zero_of_degree_lt (hP.trans (by exact_mod_cast (by omega : r < m)))
  rw [right, ← missing hQ ha h, reflect_eq hQ, ← coeToPowerSeries.ringHom_apply, map_sum,
    sum_mul, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', past]
  by_cases hm : r - i ≤ m
  · rw [ite_eq_left hm, PowerSeries.coeff_mk]
    by_cases h₀ : m - (r - i) = 0
    · rw [ite_eq_left h₀, ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right h₀, ite_eq_left (by omega)]
      congr 2
      omega
  · rw [ite_eq_right hm, ite_eq_right (by omega), mul_zero]

lemma T_ne_zero : (T : K⸨X⸩) ≠ 0 := by
  rw [T, Ne, ← map_zero (HahnSeries.ofPowerSeries ℤ K),
    HahnSeries.ofPowerSeries_injective.eq_iff]
  exact PowerSeries.X_ne_zero

lemma coe_poly (P : K[X]) : ((P : PowerSeries K) : K⸨X⸩) = aeval (T : K⸨X⸩) P := by
  have h : (HahnSeries.ofPowerSeries ℤ K).comp coeToPowerSeries.ringHom =
      (aeval (T : K⸨X⸩)).toRingHom := by
    refine ringHom_ext (fun x => ?_) ?_
    · change HahnSeries.ofPowerSeries ℤ K ((C x : K[X]) : PowerSeries K) = aeval (T : K⸨X⸩) (C x)
      rw [aeval_C, Polynomial.coe_C]
      rfl
    · change HahnSeries.ofPowerSeries ℤ K ((X : K[X]) : PowerSeries K) = aeval (T : K⸨X⸩) X
      rw [aeval_X, Polynomial.coe_X]
      rfl
  exact DFunLike.congr_fun h P

/-- `P* = X ^ r P(1/X)`. -/
lemma reflect_coe {r : ℕ} {P : K[X]} (hP : P.natDegree ≤ r) :
    ((reflect r P : PowerSeries K) : K⸨X⸩) = T ^ r * aeval (T⁻¹ : K⸨X⸩) P := by
  let : Invertible (T⁻¹ : K⸨X⸩) := ⟨T, mul_inv_cancel₀ T_ne_zero, inv_mul_cancel₀ T_ne_zero⟩
  have h := eval₂_reflect_mul_pow (algebraMap K K⸨X⸩) (T⁻¹) r P hP
  change aeval T (reflect r P) * T⁻¹ ^ r = aeval T⁻¹ P at h
  rw [coe_poly, ← h, inv_pow, mul_comm (T ^ r), mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ T_ne_zero),
    mul_one]

/-- The fraction at `1/X`. -/
lemma past_eq {r : ℕ} {Q P : K[X]} (hQ : Q.natDegree ≤ r) (hP : P.degree < r) {a : ℤ → K}
    (q : Q.coeff r ≠ 0)
    (ha : ∀ n : ℤ, ∑ i ∈ range (r + 1), Q.coeff i * a (n - i) = 0)
    (h : (Q : PowerSeries K) * PowerSeries.mk (fun n : ℕ => a n) = P) :
    (past a : K⸨X⸩) = -(aeval (T⁻¹ : K⸨X⸩) P / aeval (T⁻¹ : K⸨X⸩) Q) := by
  have e := congrArg (HahnSeries.ofPowerSeries ℤ K) (step3 hQ hP ha h)
  rw [map_mul, map_neg, reflect_coe hQ, reflect_coe (natDegree_le_of_degree_le hP.le)] at e
  have ne : aeval (T⁻¹ : K⸨X⸩) Q ≠ 0 := by
    intro z
    have t := reflect_coe hQ
    rw [z, mul_zero, ← map_zero (HahnSeries.ofPowerSeries ℤ K),
      HahnSeries.ofPowerSeries_injective.eq_iff] at t
    have := congrArg (PowerSeries.coeff 0) t
    rw [coeff_coe, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, map_zero] at this
    exact q this
  have p := pow_ne_zero r (T_ne_zero (K := K))
  rw [← neg_div, eq_div_iff ne]
  apply mul_left_cancel₀ p
  linear_combination e

/-- `comb.series.backwards.proof`. (a) The first `r` values are free and determine the sequence.
(b) If the series of the `a_n` with `n ≥ 0` is `P/Q` with `deg P < r`, then the series of the
`a_{-n}` with `n ≥ 1` is `-P(1/X)/Q(1/X)`, in the field of Laurent series. Here `X^r P(1/X)` and
`X^r Q(1/X)` are polynomials, and the second has the constant coefficient `-c_r ≠ 0`. -/
theorem backwards {r : ℕ} (hr : 1 ≤ r) (c : ℕ → K) (hc : c r ≠ 0) :
    (∀ v : Fin r → K, ∃! a : ℤ → K, Rec r c a ∧ ∀ i : Fin r, a (i : ℕ) = v i) ∧
    ∀ a : ℤ → K, Rec r c a → ∀ P : K[X], P.degree < r →
      PowerSeries.mk (fun n : ℕ => a n) = (P : PowerSeries K) * (den r c : PowerSeries K)⁻¹ →
      (past a : K⸨X⸩) = -(aeval (T⁻¹ : K⸨X⸩) P / aeval (T⁻¹ : K⸨X⸩) (den r c)) ∧
      ∃ P' Q' : K[X], ((P' : PowerSeries K) : K⸨X⸩) = T ^ r * aeval (T⁻¹ : K⸨X⸩) P ∧
        ((Q' : PowerSeries K) : K⸨X⸩) = T ^ r * aeval (T⁻¹ : K⸨X⸩) (den r c) ∧
        Q'.coeff 0 = -c r ∧ -c r ≠ 0 := by
  have q : (den r c).coeff r = -c r := by
    rw [den_coeff, ite_eq_right (by omega), ite_eq_left le_rfl]
  refine ⟨fun v => ?_, fun a ha P hP h => ⟨?_, reflect r P, reflect r (den r c),
    reflect_coe (natDegree_le_of_degree_le hP.le), reflect_coe (den_degree r c), ?_, neg_ne_zero.mpr hc⟩⟩
  · obtain ⟨a, ha, hv⟩ := exists_rec hr hc v
    exact ⟨a, ⟨ha, hv⟩, fun b hb => unique hr hc hb.1 ha fun i => (hb.2 i).trans (hv i).symm⟩
  · refine past_eq (den_degree r c) hP (by rw [q]; exact neg_ne_zero.mpr hc) ((rec_iff r c a).mp ha) ?_
    have u : PowerSeries.constantCoeff (den r c : PowerSeries K) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, den_coeff]; simp
    rw [h, mul_left_comm, PowerSeries.mul_inv_cancel _ u, mul_one]
  · rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, q]

end General

/-! ### `comb.series.coins-backwards` -/
section Coins
variable {k : ℕ} (a : Fin k → ℕ)

/-- The number of ways to pay `n` with coins of the values `a i`. -/
noncomputable def N (n : ℕ) : ℕ := Nat.card {x : Fin k → ℕ // ∑ i, a i * x i = n}

/-- The number of ways to pay `n` with at least one coin of each kind. -/
noncomputable def N₁ (n : ℕ) : ℕ :=
  Nat.card {x : Fin k → ℕ // (∀ i, 1 ≤ x i) ∧ ∑ i, a i * x i = n}

/-- The denominator `(1 - X ^ a₁) ⋯ (1 - X ^ a_k)`. -/
noncomputable def Q : ℚ[X] := ∏ i, (1 - X ^ a i)

/-- `M` continues `N` to all integers by the recurrence that belongs to the denominator `Q`. -/
def Continues (M : ℤ → ℚ) : Prop :=
  (∀ n : ℕ, M n = N a n) ∧
    ∀ n : ℤ, ∑ j ∈ range (∑ i, a i + 1), (Q a).coeff j * M (n - j) = 0

/-- The series of the amounts that can be paid with `x` coins of the value `d`, where `p x`. -/
def pay (p : ℕ → Prop) [DecidablePred p] (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if d ∣ m ∧ p (m / d) then 1 else 0

/-- `1 + X ^ d + X ^ 2d + ⋯` is the inverse of `1 - X ^ d`. -/
lemma pay_all {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d) * pay (fun _ => True) d = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [pay, PowerSeries.coeff_mk, and_true]
  by_cases h : d ≤ m
  · have e : d ∣ m - d ↔ d ∣ m := by
      conv_rhs => rw [← Nat.sub_add_cancel h]
      exact (Nat.dvd_add_left dvd_rfl).symm
    simp [h, e, show m ≠ 0 by omega]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [show d ≠ 0 by omega]
    · simp [h, Nat.not_dvd_of_pos_of_lt hm (not_le.mp h), hm.ne']

/-- `X ^ d / (1 - X ^ d) = X ^ d + X ^ 2d + ⋯` stands for at least one coin. -/
lemma pay_pos {d : ℕ} (hd : 1 ≤ d) :
    pay (fun x => 1 ≤ x) d = PowerSeries.X ^ d * pay (fun _ => True) d := by
  ext m
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [pay, PowerSeries.coeff_mk, and_true]
  by_cases h : d ≤ m
  · have e : d ∣ m - d ↔ d ∣ m := by
      conv_rhs => rw [← Nat.sub_add_cancel h]
      exact (Nat.dvd_add_left dvd_rfl).symm
    simp [h, e, (Nat.one_le_div_iff hd).mpr h]
  · simp [h, Nat.div_eq_of_lt (not_le.mp h)]

lemma coeff_pay (ha : ∀ i, 1 ≤ a i) (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    PowerSeries.coeff n (∏ i, pay p (a i)) =
      Nat.card {x : Fin k → ℕ // (∀ i, p (x i)) ∧ ∑ i, a i * x i = n} := by
  classical
  let S := (finsuppAntidiag (univ : Finset (Fin k)) n).filter fun l => ∀ i, a i ∣ l i ∧ p (l i / a i)
  have e : {x : Fin k → ℕ // (∀ i, p (x i)) ∧ ∑ i, a i * x i = n} ≃ S :=
    { toFun := fun x => ⟨Finsupp.equivFunOnFinite.symm fun i => a i * x.1 i,
        mem_filter.mpr ⟨mem_finsuppAntidiag.mpr ⟨x.2.2, subset_univ _⟩, fun i =>
          ⟨dvd_mul_right _ _, by
            change p (a i * x.1 i / a i)
            rw [Nat.mul_div_cancel_left _ (ha i)]; exact x.2.1 i⟩⟩⟩
      invFun := fun l => ⟨fun i => l.1 i / a i, fun i => ((mem_filter.mp l.2).2 i).2, by
        rw [← (mem_finsuppAntidiag.mp (mem_filter.mp l.2).1).1]
        exact sum_congr rfl fun i _ => Nat.mul_div_cancel' ((mem_filter.mp l.2).2 i).1⟩
      left_inv := fun x => Subtype.ext (funext fun i => Nat.mul_div_cancel_left _ (ha i))
      right_inv := fun l => Subtype.ext (Finsupp.ext fun i =>
        Nat.mul_div_cancel' ((mem_filter.mp l.2).2 i).1) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, PowerSeries.coeff_prod,
    card_filter, Nat.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [pay, PowerSeries.coeff_mk, prod_boole, mem_univ, true_implies]
  split_ifs <;> simp

/-- The series of the numbers `N n` is `1/Q`. -/
lemma series_mul (ha : ∀ i, 1 ≤ a i) :
    (Q a : PowerSeries ℚ) * PowerSeries.mk (fun n => (N a n : ℚ)) = 1 := by
  have h : PowerSeries.mk (fun n => (N a n : ℚ)) = ∏ i, pay (fun _ => True) (a i) := by
    ext n
    rw [coeff_pay a ha, PowerSeries.coeff_mk, N]
    simp
  rw [h, Q, ← coeToPowerSeries.ringHom_apply, map_prod, ← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [← pay_all (ha i)]
  simp

lemma factor {d : ℕ} (hd : 1 ≤ d) :
    (1 - X ^ d : ℚ[X]).natDegree = d ∧ (1 - X ^ d : ℚ[X]).leadingCoeff = -1 := by
  have e : (1 - X ^ d : ℚ[X]) = -(X ^ d - C 1) := by simp
  rw [e, natDegree_neg, leadingCoeff_neg, natDegree_X_pow_sub_C,
    (monic_X_pow_sub_C (1 : ℚ) (by omega)).leadingCoeff]
  exact ⟨rfl, rfl⟩

/-- `Q` has the degree `s`, the highest coefficient `(-1) ^ k` and the constant coefficient `1`. -/
lemma Q_facts (ha : ∀ i, 1 ≤ a i) : (Q a).natDegree = ∑ i, a i ∧
    (Q a).coeff (∑ i, a i) = (-1) ^ k ∧ (Q a).coeff 0 = 1 := by
  have d : (Q a).natDegree = ∑ i, a i := by
    rw [Q, natDegree_prod]
    · exact sum_congr rfl fun i _ => (factor (ha i)).1
    · intro i _ h
      have := (factor (ha i)).2
      rw [h] at this
      norm_num at this
  refine ⟨d, ?_, ?_⟩
  · rw [← d, coeff_natDegree, Q, leadingCoeff_prod, prod_congr rfl fun i _ => (factor (ha i)).2]
    simp
  · rw [coeff_zero_eq_eval_zero, Q, eval_prod]
    exact prod_eq_one fun i _ => by simp [show a i ≠ 0 by have := ha i; omega]

/-- The recurrence of `Q` in the form of `comb.series.backwards`. -/
lemma Q_eq_den (ha : ∀ i, 1 ≤ a i) : den (∑ i, a i) (fun j => -(Q a).coeff j) = Q a := by
  ext j
  rw [den_coeff]
  split_ifs with h₀ h₁
  · rw [h₀, (Q_facts a ha).2.2]
  · simp
  · exact (coeff_eq_zero_of_natDegree_lt (by rw [(Q_facts a ha).1]; omega)).symm

lemma one_le_sum (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) : 1 ≤ ∑ i, a i :=
  (ha ⟨0, hk⟩).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _))

/-- There is exactly one continuation. -/
lemma existsUnique_continues (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) : ∃! M, Continues a M := by
  have hs := one_le_sum a hk ha
  have hc : -(Q a).coeff (∑ i, a i) ≠ 0 := by rw [(Q_facts a ha).2.1]; simp
  have rc (M : ℤ → ℚ) := rec_iff (∑ i, a i) (fun j => -(Q a).coeff j) M
  simp only [Q_eq_den a ha] at rc
  obtain ⟨M, ⟨hM, hv⟩, un⟩ :=
    (backwards hs (fun j => -(Q a).coeff j) hc).1 fun i => (N a i : ℚ)
  refine ⟨M, ⟨fun n => ?_, (rc M).mp hM⟩, fun M' h => un M' ⟨(rc M').mpr h.2, fun i => h.1 i⟩⟩
  -- the numbers `N n` themselves satisfy the recurrence for `n ≥ s`
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < ∑ i, a i
    · exact hv ⟨n, hn⟩
    have h := congrArg (PowerSeries.coeff n) (series_mul a ha)
    rw [coeff_den_mul (Q_facts a ha).1.le, PowerSeries.coeff_one, ite_eq_right (by omega),
      sum_range_succ'] at h
    have h' := (rc M).mp hM n
    rw [sum_range_succ'] at h'
    simp only [(Q_facts a ha).2.2, one_mul, PowerSeries.coeff_mk, Nat.zero_le, ite_true,
      Nat.sub_zero, Nat.cast_zero, sub_zero] at h h'
    have e : ∑ j ∈ range (∑ i, a i), (Q a).coeff (j + 1) * M (n - (j + 1 : ℕ)) =
        ∑ j ∈ range (∑ i, a i), if j + 1 ≤ n then (Q a).coeff (j + 1) * (N a (n - (j + 1)) : ℚ)
          else 0 := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [ite_eq_left (by omega), ← ih (n - (j + 1)) (by omega)]
      congr 2
      omega
    rw [e] at h'
    linear_combination h' - h

/-- `1 / (1 - X ^ (-d)) = -X ^ d / (1 - X ^ d)`. -/
lemma sign_change {d : ℕ} (hd : 1 ≤ d) :
    (1 - (T⁻¹ : ℚ⸨X⸩) ^ d)⁻¹ = -((pay (fun x => 1 ≤ x) d : PowerSeries ℚ) : ℚ⸨X⸩) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) (pay_all hd)
  rw [map_mul, map_sub, map_one, map_pow] at h
  change (1 - T ^ d) * _ = 1 at h
  have t := pow_ne_zero d (T_ne_zero (K := ℚ))
  refine inv_eq_of_mul_eq_one_right ?_
  rw [pay_pos hd, map_mul, map_pow]
  change (1 - T⁻¹ ^ d) * -(T ^ d * _) = 1
  rw [inv_pow]
  have i := inv_mul_cancel₀ t
  linear_combination h + (HahnSeries.ofPowerSeries ℤ ℚ (pay (fun _ => True) d)) * i

/-- Step 1: the series of the `N(-n)` is `(-1) ^ (k-1) ∏ X ^ a_i / (1 - X ^ a_i)`. -/
lemma past_coins (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) {M : ℤ → ℚ} (hM : Continues a M) :
    past M = PowerSeries.C ((-1) ^ (k - 1)) * ∏ i, pay (fun x => 1 ≤ x) (a i) := by
  have f := Q_facts a ha
  have h : (Q a : PowerSeries ℚ) * PowerSeries.mk (fun n : ℕ => M n) = ((1 : ℚ[X]) : PowerSeries ℚ) := by
    simp only [hM.1]
    rw [series_mul a ha, Polynomial.coe_one]
  have b := past_eq f.1.le (P := 1)
    (by rw [degree_one]; exact_mod_cast one_le_sum a hk ha) (by rw [f.2.1]; simp) hM.2 h
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [b, map_mul, map_prod, map_one, Q, map_prod, one_div, ← prod_inv_distrib]
  simp only [map_sub, map_one, map_pow, aeval_X, map_neg]
  rw [prod_congr rfl fun i _ => sign_change (ha i), prod_neg, card_univ, Fintype.card_fin]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- Step 2: take one coin of each kind away. -/
lemma take_away (n : ℕ) : N₁ a n = if ∑ i, a i ≤ n then N a (n - ∑ i, a i) else 0 := by
  have sum_eq (x : Fin k → ℕ) : ∑ i, a i * (x i + 1) = ∑ i, a i * x i + ∑ i, a i := by
    simp [mul_add, sum_add_distrib]
  split_ifs with h
  · refine Nat.card_congr ⟨fun x => ⟨fun i => x.1 i - 1, ?_⟩, fun x => ⟨fun i => x.1 i + 1,
      fun i => Nat.le_add_left _ _, by rw [sum_eq, x.2]; omega⟩, fun x => ?_, fun x => ?_⟩
    · have := sum_eq fun i => x.1 i - 1
      simp only [Nat.sub_add_cancel (x.2.1 _), x.2.2] at this
      exact Nat.eq_sub_of_add_eq this.symm
    · exact Subtype.ext (funext fun i => Nat.sub_add_cancel (x.2.1 i))
    · rfl
  · have : IsEmpty {x : Fin k → ℕ // (∀ i, 1 ≤ x i) ∧ ∑ i, a i * x i = n} := ⟨fun x => h <| by
      rw [← x.2.2]
      exact sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (x.2.1 i)⟩
    exact Nat.card_of_isEmpty

/-- `comb.series.coins-backwards.proof`. The numbers `N n` have exactly one continuation to all
integers by the recurrence of `(1 - X ^ a₁) ⋯ (1 - X ^ a_k)`. For this continuation (a) and (b)
hold. -/
theorem coinsBackwards (hk : 1 ≤ k) (ha : ∀ i, 1 ≤ a i) :
    (∃! M, Continues a M) ∧ ∀ M, Continues a M →
      (∀ n : ℕ, 1 ≤ n → (-1) ^ (k - 1) * M (-n) = N₁ a n) ∧
      (∀ n : ℤ, M (-n) = (-1) ^ (k - 1) * M (n - ∑ i, a i)) ∧
      ∀ n : ℕ, 1 ≤ n → n + 1 ≤ ∑ i, a i → M (-n) = 0 := by
  refine ⟨existsUnique_continues a hk ha, fun M hM => ?_⟩
  have sq : ((-1 : ℚ) ^ (k - 1)) * (-1) ^ (k - 1) = 1 := by
    rw [← mul_pow]; norm_num
  have A (n : ℕ) (hn : 1 ≤ n) : M (-n) = (-1) ^ (k - 1) * N₁ a n := by
    have h := congrArg (PowerSeries.coeff n) (past_coins a hk ha hM)
    rwa [PowerSeries.coeff_C_mul, coeff_pay a ha, past, PowerSeries.coeff_mk,
      ite_eq_right (by omega)] at h
  have small (n : ℕ) (hn : 1 ≤ n) (h : n + 1 ≤ ∑ i, a i) : M (-n) = 0 := by
    rw [A n hn, take_away, ite_eq_right (by omega)]; simp
  have large (n : ℤ) (h : ∑ i, a i ≤ n) : M (-n) = (-1) ^ (k - 1) * M (n - ∑ i, a i) := by
    have hs := one_le_sum a hk ha
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    have h' : ∑ i, a i ≤ m := by exact_mod_cast h
    rw [A m (by omega), take_away, ite_eq_left h', ← hM.1, Nat.cast_sub h']
  refine ⟨fun n hn => by rw [A n hn, ← mul_assoc, sq, one_mul], fun n => ?_, small⟩
  by_cases h₁ : (∑ i, a i : ℕ) ≤ n
  · exact large n h₁
  by_cases h₂ : 1 ≤ n
  · have e₁ := small n.toNat (by omega) (by omega)
    have e₂ := small (∑ i, a i - n.toNat) (by omega) (by omega)
    rw [show (-(n.toNat : ℕ) : ℤ) = -n by omega] at e₁
    rw [show (-(∑ i, a i - n.toNat : ℕ) : ℤ) = n - (∑ i, a i : ℕ) by omega] at e₂
    rw [e₁, e₂, mul_zero]
  · have e := large ((∑ i, a i : ℕ) - n) (by omega)
    rw [neg_sub, show ((∑ i, a i : ℕ) : ℤ) - n - (∑ i, a i : ℕ) = -n by ring] at e
    rw [e, ← mul_assoc, sq, one_mul]

end Coins

/-! ### `comb.partitions.coins` -/
section TwoCoins

/-- The number of pairs `(x, y)` with `a x + b y = n`. -/
noncomputable def pairs (a b n : ℕ) : ℕ := Nat.card {p : ℕ × ℕ // a * p.1 + b * p.2 = n}

/-- The integer `n` has the form `a x + b y` with `x, y ≥ 0`. -/
def Form (a b : ℕ) (n : ℤ) : Prop := ∃ x y : ℕ, (a * x + b * y : ℤ) = n

lemma pairs_eq (a b n : ℕ) : pairs a b n = N ![a, b] n :=
  Nat.card_congr ((finTwoArrowEquiv ℕ).symm.subtypeEquiv fun p => by simp [Fin.sum_univ_two])

/-- The shift of a sequence by one place. -/
def S : Module.End ℚ (ℤ → ℚ) := LinearMap.funLeft ℚ ℚ fun n => n - 1

lemma S_pow (j : ℕ) (M : ℤ → ℚ) (n : ℤ) : (S ^ j) M n = M (n - j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (S ^ j) M (n - 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- The recurrence of a polynomial says that the polynomial in the shift gives zero. -/
lemma shift_apply {P : ℚ[X]} {r : ℕ} (hP : P.natDegree ≤ r) (M : ℤ → ℚ) (n : ℤ) :
    aeval S P M n = ∑ i ∈ range (r + 1), P.coeff i * M (n - i) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP), LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, S_pow, smul_eq_mul]

/-- `1 + X + ⋯ + X ^ (m-1)`. -/
noncomputable def g (m : ℕ) : ℚ[X] := ∑ i ∈ range m, X ^ i

lemma g_mul (m : ℕ) : (1 - X) * g m = 1 - X ^ m := mul_neg_geom_sum X m

lemma g_one (m : ℕ) : (g m).eval 1 = m := by simp [g, eval_finsetSum]

variable {a b : ℕ}

/-- The two factors have only the zero `1` in common, so without it they are coprime. -/
lemma g_coprime (ha : 1 ≤ a) (h : a.Coprime b) : IsCoprime (g a) (g b) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra! w
  have root {m : ℕ} (hz : aeval z (g m) = 0) : z ^ m = 1 := by
    have := congrArg (aeval z) (g_mul m)
    rw [map_mul, hz, mul_zero, map_sub, map_one, map_pow, aeval_X] at this
    exact (sub_eq_zero.mp this.symm).symm
  have z1 : z = 1 := by
    have := pow_gcd_eq_one.mpr ⟨root w.1, root w.2⟩
    rwa [h, pow_one] at this
  have := w.1
  rw [z1, g, map_sum] at this
  simp at this
  omega

/-- There is a polynomial `H` with `(1 - X)(1 - X ^ ab) = Q H`, and `H(1) = 1`. -/
lemma exists_H (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a.Coprime b) :
    ∃ H : ℚ[X], (1 - X) * (1 - X ^ (a * b)) = Q ![a, b] * H ∧ H.eval 1 = 1 := by
  have ne : (1 - X : ℚ[X]) ≠ 0 := fun e => by simpa using congrArg (eval 0) e
  have dvd {m : ℕ} (l : m ∣ a * b) : g m ∣ g (a * b) := by
    rw [← mul_dvd_mul_iff_left ne, g_mul, g_mul]
    obtain ⟨c, hc⟩ := l
    rw [hc, pow_mul]
    simpa using sub_dvd_pow_sub_pow (1 : ℚ[X]) (X ^ m) c
  obtain ⟨H, hH⟩ := (g_coprime ha h).mul_dvd (dvd (dvd_mul_right a b)) (dvd (dvd_mul_left b a))
  refine ⟨H, ?_, ?_⟩
  · rw [Q, Fin.prod_univ_two, ← g_mul, hH]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← g_mul]
    ring
  · have e := congrArg (eval 1) hH
    rw [eval_mul, eval_mul, g_one, g_one, g_one, Nat.cast_mul] at e
    have : (a * b : ℚ) ≠ 0 := by positivity
    exact (mul_left_cancel₀ this (by rw [mul_one]; exact e)).symm

/-- Step 1, the step rule. -/
lemma step_rule (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a.Coprime b) {M : ℤ → ℚ}
    (hM : Continues ![a, b] M) (n : ℤ) : M (n + a * b) = M n + 1 := by
  have pos : ∀ i, 1 ≤ ![a, b] i := by intro i; fin_cases i <;> simpa
  obtain ⟨H, hH, h1⟩ := exists_H ha hb h
  let D : ℤ → ℚ := fun n => M (n + a * b) - M n
  -- the recurrence of `Q` implies the one of `Q H`
  have rQ : aeval S (Q ![a, b]) M = 0 := by
    funext m
    rw [shift_apply (Q_facts _ pos).1.le]
    exact hM.2 m
  have r : aeval S ((1 - X) * (1 - X ^ (a * b)) : ℚ[X]) M = 0 := by
    rw [hH, mul_comm, map_mul, mul_apply_eq_comp, rQ, map_zero]
  have hD (m : ℤ) : D m = D (m - 1) := by
    have e := congrFun r (m + a * b)
    simp only [map_mul, map_sub, map_one, map_pow, aeval_X, mul_apply_eq_comp,
      LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, Pi.zero_apply] at e
    have S1 (L : ℤ → ℚ) (j : ℤ) : S L j = L (j - 1) := rfl
    rw [S1, S1, S_pow, S_pow] at e
    push_cast at e
    simp only [D]
    rw [show m + (a * b : ℤ) - a * b = m by ring,
      show m + (a * b : ℤ) - 1 - a * b = m - 1 by ring] at e
    rw [show m - 1 + (a * b : ℤ) = m + a * b - 1 by ring]
    linear_combination e
  have const (m : ℤ) : D m = D 0 := by
    induction m with
    | zero => rfl
    | succ i ih => rw [hD, add_sub_cancel_right, ih]
    | pred i ih => rw [← hD, ih]
  -- for large `m` the number `D (m - ab)` is a coefficient of `H / (1 - X)`
  let A : PowerSeries ℚ := PowerSeries.mk fun n : ℕ => M n
  have qA : (Q ![a, b] : PowerSeries ℚ) * A = 1 := by
    simp only [A, hM.1]
    exact series_mul _ pos
  have big : (1 - PowerSeries.X ^ (a * b)) * A = (H : PowerSeries ℚ) * PowerSeries.mk 1 := by
    have e := congrArg (fun P : ℚ[X] => (P : PowerSeries ℚ)) hH
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X] at e
    have i := PowerSeries.mk_one_mul_one_sub_eq_one ℚ
    linear_combination (-(1 - PowerSeries.X ^ (a * b)) * A) * i + (PowerSeries.mk 1 * A) * e +
      (H : PowerSeries ℚ) * PowerSeries.mk 1 * qA
  have val : D 0 = 1 := by
    let m := H.natDegree + a * b
    have e := congrArg (PowerSeries.coeff m) big
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
      coeff_den_mul (r := m) (by omega)] at e
    simp only [A, PowerSeries.coeff_mk, Pi.one_apply, mul_one] at e
    rw [sum_congr rfl fun i hi => ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hi))] at e
    have v := eval_eq_sum_range' (p := H) (n := m + 1) (by omega) 1
    simp only [one_pow, mul_one] at v
    rw [← v, h1] at e
    rw [← const (m - a * b : ℕ), ← e]
    simp only [D]
    congr 2
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have := (const n).trans val
  simp only [D] at this
  linear_combination this

/-- `comb.partitions.coins.proof-by-running-backwards`. The numbers of pairs are continued to all
integers. The step rule and the mirror rule for the continuation give (a) and (b). -/
theorem coins (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a.Coprime b) :
    (∀ n, pairs a b (n + a * b) = pairs a b n + 1) ∧
    (∀ n, n < a * b → pairs a b n = 0 ∨ pairs a b n = 1) ∧
    (∀ n n' : ℤ, n + n' = a * b - a - b → (Form a b n ↔ ¬Form a b n')) ∧
    IsGreatest {n : ℤ | ¬Form a b n} (a * b - a - b) ∧
    2 * {n : ℕ | ¬Form a b n}.ncard = (a - 1) * (b - 1) := by
  have pos : ∀ i, 1 ≤ ![a, b] i := by intro i; fin_cases i <;> simpa
  obtain ⟨⟨M, hM, -⟩, rules⟩ := coinsBackwards (k := 2) ![a, b] (by norm_num) pos
  obtain ⟨past', mir, small⟩ := rules M hM
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub,
    pow_one] at past' mir small
  have nat (n : ℕ) : M n = pairs a b n := by rw [hM.1, pairs_eq]
  have step := step_rule ha hb h hM
  -- Step 2, the mirror rule
  have sum_one (n n' : ℤ) (e : n + n' = a * b - a - b) : M n + M n' = 1 := by
    have s := step (n - a * b)
    have m := mir (a * b - n)
    rw [sub_add_cancel] at s
    rw [neg_sub] at m
    rw [s, m, show n' = a * b - n - ((a : ℤ) + b) by linear_combination e]
    push_cast
    ring
  have neg (n : ℤ) (hn : n < 0) : M n ≤ 0 := by
    have p := past' n.natAbs (by omega)
    rw [show -(n.natAbs : ℤ) = n by omega] at p
    have : (0 : ℚ) ≤ N₁ ![a, b] n.natAbs := Nat.cast_nonneg _
    linarith
  -- Step 3
  have part (n : ℕ) (hn : n < a * b) : pairs a b n = 0 ∨ pairs a b n = 1 := by
    have s := sum_one n (a * b - a - b - n) (by ring)
    have nn : 0 ≤ M (a * b - a - b - n) := by
      by_cases l : 0 ≤ (a * b - a - b - n : ℤ)
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le l
        rw [hm]
        exact (nat m).symm ▸ Nat.cast_nonneg _
      · have hn' : (n : ℤ) < a * b := by exact_mod_cast hn
        have z := small (a * b - a - b - n : ℤ).natAbs (by omega) (by omega)
        rw [show -((a * b - a - b - n : ℤ).natAbs : ℤ) = a * b - a - b - n by omega] at z
        exact z.ge
    rw [nat] at s
    have : (pairs a b n : ℚ) ≤ 1 := by linarith
    have : pairs a b n ≤ 1 := by exact_mod_cast this
    omega
  -- Step 4
  have form (n : ℤ) : Form a b n ↔ 1 ≤ M n := by
    by_cases l : 0 ≤ n
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le l
      have fin : Finite {p : ℕ × ℕ // a * p.1 + b * p.2 = m} := by
        refine ((Set.finite_Iic (m, m)).subset (t := {p : ℕ × ℕ | a * p.1 + b * p.2 = m}) ?_).to_subtype
        rintro ⟨x, y⟩ (e : a * x + b * y = m)
        have := Nat.le_mul_of_pos_left x ha
        have := Nat.le_mul_of_pos_left y hb
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      rw [nat, Nat.one_le_cast, pairs, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
        Nat.card_pos_iff, and_iff_left fin, nonempty_subtype, Prod.exists]
      exact exists₂_congr fun x y => by exact_mod_cast Iff.rfl
    · refine iff_of_false ?_ (by have := neg n (by omega); linarith)
      rintro ⟨x, y, e⟩
      exact l (e ▸ by positivity)
  have mirror (n n' : ℤ) (e : n + n' = a * b - a - b) : Form a b n ↔ ¬Form a b n' := by
    have s := sum_one n n' e
    have low (m : ℤ) (hm : ¬1 ≤ M m) : M m ≤ 0 := by
      by_cases l : 0 ≤ m
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le l
        rw [nat] at hm ⊢
        rw [Nat.one_le_cast] at hm
        exact_mod_cast (by omega : pairs a b j ≤ 0)
      · exact neg m (by omega)
    rw [form, form]
    constructor
    · intro _ _; linarith
    · intro c; have := low _ c; linarith
  have zero : Form a b 0 := ⟨0, 0, by simp⟩
  have none (n : ℤ) (hn : n < 0) : ¬Form a b n := by
    rw [form]; have := neg n hn; intro; linarith
  have above (n : ℤ) (hn : (a * b - a - b : ℤ) < n) : Form a b n :=
    (mirror n (a * b - a - b - n) (by ring)).mpr (none _ (by omega))
  refine ⟨fun n => ?_, part, mirror, ⟨fun f => ?_, fun n hn => ?_⟩, ?_⟩
  · have := step n
    rw [nat, show (n + a * b : ℤ) = (n + a * b : ℕ) by push_cast; rfl, nat] at this
    exact_mod_cast this
  · exact (mirror _ 0 (by ring)).mp f zero
  · exact not_lt.mp fun l => hn (above n l)
  · classical
    -- the numbers from `0` to `ab - a - b` fall into pairs
    let m := (a - 1) * (b - 1)
    have hm : (m : ℤ) = a * b - a - b + 1 := by
      simp only [m]; push_cast [Nat.cast_sub ha, Nat.cast_sub hb]; ring
    have set : {n : ℕ | ¬Form a b n} = ((range m).filter fun n : ℕ => ¬Form a b n : Finset ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, coe_filter, mem_range, iff_and_self]
      intro hn
      by_contra l
      exact hn (above n (by omega))
    have e : #((range m).filter fun n : ℕ => ¬Form a b n) =
        #((range m).filter fun n : ℕ => Form a b n) := by
      refine card_bij' (fun n _ => m - 1 - n) (fun n _ => m - 1 - n) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨l, f⟩ := mem_filter.mp hn
        have l := mem_range.mp l
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mirror _ n (by omega)).mpr f⟩
      · intro n hn
        obtain ⟨l, f⟩ := mem_filter.mp hn
        have l := mem_range.mp l
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mirror n _ (by omega)).mp f⟩
      · intro n hn; have := mem_range.mp (mem_filter.mp hn).1; omega
      · intro n hn; have := mem_range.mp (mem_filter.mp hn).1; omega
    have t := card_filter_add_card_filter_not (s := range m) fun n : ℕ => Form a b n
    rw [set, Set.ncard_coe_finset]
    rw [card_range] at t
    change _ = m
    omega

end TwoCoins
end Arche.Lessons.Next.N7Series.Backwards
