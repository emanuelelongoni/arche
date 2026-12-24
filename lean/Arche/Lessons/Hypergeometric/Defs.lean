import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Hypergeometric terms over a field of characteristic 0, the shift of a rational function,
and reciprocals of factorials of negative numbers (comb.hypergeometric.term). -/

namespace Arche.Lessons.Hypergeometric.Defs
open Polynomial Filter
noncomputable section

variable {K : Type*} [Field K]

/-- The value of a rational function, written in lowest terms. -/
def val (r : RatFunc K) (x : K) : K := r.num.eval x / r.denom.eval x

/-- comb.hypergeometric.term. Only the values at large `k` matter: `t` is not 0 there, and the
quotient of neighbouring terms is one rational function. -/
def IsTerm (t : ℕ → K) : Prop :=
  (∀ᶠ k in atTop, t k ≠ 0) ∧ ∃ r : RatFunc K, ∀ᶠ k : ℕ in atTop, t (k + 1) = val r k * t k

/-- The inclusion of polynomials in rational functions. -/
abbrev em (p : K[X]) : RatFunc K := algebraMap K[X] (RatFunc K) p

lemma em_ne {p : K[X]} (h : p ≠ 0) : em p ≠ 0 := by
  simpa [em] using h

lemma em_inj {p q : K[X]} (h : em p = em q) : p = q :=
  IsFractionRing.injective K[X] (RatFunc K) h

lemma exists_quot (r : RatFunc K) : ∃ p q : K[X], q ≠ 0 ∧ r = em p / em q :=
  ⟨r.num, r.denom, r.denom_ne_zero, (RatFunc.num_div_denom r).symm⟩

/-- The substitution `x ↦ x + 1` in rational functions. -/
def shift : RatFunc K →+* RatFunc K :=
  RatFunc.mapRingHom (taylorAlgHom (1 : K)) (by
    intro p hp
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    simpa using hp)

@[simp] lemma shift_em (p : K[X]) : shift (em p) = em (taylor 1 p) := by
  have h := RatFunc.map_apply_div (taylorAlgHom (1 : K)) (by
    intro p hp
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    simpa using hp) p 1
  simpa [shift, RatFunc.coe_mapRingHom_eq_coe_map, em] using h

section
variable [CharZero K]

/-- A polynomial that is not 0 has no zero among the large integers. -/
lemma ev_ne {q : K[X]} (hq : q ≠ 0) : ∀ᶠ k : ℕ in atTop, q.eval (k : K) ≠ 0 := by
  classical
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
  refine ((q.roots.toFinset.finite_toSet).preimage
    (f := fun k : ℕ => (k : K)) (Nat.cast_injective.injOn)).subset ?_
  intro k hk
  simpa [hq] using hk

lemma val_quot (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    ∀ᶠ k : ℕ in atTop, val (em p / em q) k = p.eval (k : K) / q.eval (k : K) := by
  set r := em p / em q with hr
  have h1 : r.num * q = p * r.denom := by
    apply em_inj
    have := RatFunc.num_div_denom r
    have hd := em_ne r.denom_ne_zero
    have hq' := em_ne hq
    simp only [em, map_mul] at *
    rw [hr] at this
    rwa [div_eq_div_iff hd hq'] at this
  filter_upwards [ev_ne hq, ev_ne r.denom_ne_zero] with k h2 h3
  rw [val, div_eq_div_iff h3 h2]
  simpa using congrArg (Polynomial.eval (k : K)) h1

lemma val_em (p : K[X]) : ∀ᶠ k : ℕ in atTop, val (em p) k = p.eval (k : K) := by
  simpa using val_quot p (one_ne_zero (α := K[X]))

lemma val_mul (r s : RatFunc K) : ∀ᶠ k : ℕ in atTop, val (r * s) k = val r k * val s k := by
  obtain ⟨p, q, hq, rfl⟩ := exists_quot r
  obtain ⟨p', q', hq', rfl⟩ := exists_quot s
  have h : em p / em q * (em p' / em q') = em (p * p') / em (q * q') := by
    simp [em, div_mul_div_comm]
  rw [h]
  filter_upwards [val_quot p hq, val_quot p' hq', val_quot (p * p') (mul_ne_zero hq hq')]
    with k h1 h2 h3
  rw [h1, h2, h3, eval_mul, eval_mul, div_mul_div_comm]

lemma val_sub (r s : RatFunc K) : ∀ᶠ k : ℕ in atTop, val (r - s) k = val r k - val s k := by
  obtain ⟨p, q, hq, rfl⟩ := exists_quot r
  obtain ⟨p', q', hq', rfl⟩ := exists_quot s
  have h : em p / em q - em p' / em q' = em (p * q' - q * p') / em (q * q') := by
    simp [em, div_sub_div _ _ (em_ne hq) (em_ne hq')]
  rw [h]
  filter_upwards [val_quot p hq, val_quot p' hq', val_quot (p * q' - q * p') (mul_ne_zero hq hq'),
    ev_ne hq, ev_ne hq'] with k h1 h2 h3 h4 h5
  rw [h1, h2, h3, div_sub_div _ _ h4 h5]; simp

lemma val_shift (r : RatFunc K) :
    ∀ᶠ k : ℕ in atTop, val (shift r) k = val r ((k + 1 : ℕ) : K) := by
  obtain ⟨p, q, hq, rfl⟩ := exists_quot r
  have hq' : taylor 1 q ≠ 0 := by simpa using hq
  rw [map_div₀, shift_em, shift_em]
  filter_upwards [val_quot (taylor 1 p) hq', (tendsto_add_atTop_nat 1).eventually (val_quot p hq)]
    with k h1 h2
  rw [h1, h2]; simp [taylor_eval]

/-- Two rational functions that agree at infinitely many integers are equal. -/
lemma eq_of_val {r s : RatFunc K} (h : ∃ᶠ k : ℕ in atTop, val r k = val s k) : r = s := by
  by_contra hne
  obtain ⟨p, q, hq, hpq⟩ := exists_quot (r - s)
  have hp : p ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (by simpa [em] using hpq))
  have hs := val_sub r s
  rw [hpq] at hs
  obtain ⟨k, h1, h2, h3, h4, h5⟩ :=
    (h.and_eventually (hs.and ((val_quot p hq).and ((ev_ne hp).and (ev_ne hq))))).exists
  rw [h3, h1, sub_self] at h2
  exact div_ne_zero h4 h5 h2

lemma val_ne {r : RatFunc K} (hr : r ≠ 0) : ∀ᶠ k : ℕ in atTop, val r k ≠ 0 := by
  by_contra h
  refine hr (eq_of_val ?_)
  refine (not_eventually.mp h).mono fun k hk => ?_
  rw [not_not.mp hk]; simp [val]

/-- The rational function `r` is determined by the term. -/
lemma ratio_unique {t : ℕ → K} (ht : ∀ᶠ k in atTop, t k ≠ 0) {r s : RatFunc K}
    (hr : ∀ᶠ k : ℕ in atTop, t (k + 1) = val r k * t k)
    (hs : ∀ᶠ k : ℕ in atTop, t (k + 1) = val s k * t k) : r = s := by
  refine eq_of_val (Eventually.frequently ?_)
  filter_upwards [ht, hr, hs] with k h1 h2 h3
  exact mul_right_cancel₀ h1 (h2.symm.trans h3)

end

/-! ### Factorials of negative numbers -/

/-- `1/m!`, with the value 0 for negative `m`. -/
def invFact (K : Type*) [Field K] (m : ℤ) : K := if m < 0 then 0 else ((m.toNat.factorial : K))⁻¹

@[simp] lemma invFact_nat (m : ℕ) : invFact K (m : ℤ) = ((m.factorial : K))⁻¹ := by
  simp [invFact]

lemma invFact_neg {m : ℤ} (h : m < 0) : invFact K m = 0 := by simp [invFact, h]

variable [CharZero K]

/-- `1/m! = (m+1)/(m+1)!` for all integers `m`. -/
lemma invFact_step (m : ℤ) : invFact K m = (m + 1) * invFact K (m + 1) := by
  rcases lt_trichotomy m (-1) with h | rfl | h
  · rw [invFact_neg (by omega), invFact_neg (by omega), mul_zero]
  · rw [invFact_neg (by omega)]; simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
    have : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [this, invFact_nat, invFact_nat, Nat.factorial_succ]
    have h1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h2 : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    push_cast; field_simp

/-- The binomial coefficient as a quotient of factorials, also outside of its range. -/
lemma choose_eq (n : ℕ) (k : ℕ) :
    (n.choose k : K) = n.factorial * invFact K k * invFact K (n - k) := by
  rcases le_or_gt k n with h | h
  · have : ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) := by push_cast [h]; ring
    rw [this, invFact_nat, invFact_nat, Nat.cast_choose K h]; field_simp
  · rw [Nat.choose_eq_zero_of_lt h, invFact_neg (by omega : (n : ℤ) - k < 0)]; simp

/-- `C(n,k) C(n+k,k)` for integers `k`, with the value 0 for `k < 0`. -/
def T (n : ℕ) (k : ℤ) : ℚ := if k < 0 then 0 else (n.choose k.toNat * (n + k.toNat).choose k.toNat : ℕ)

@[simp] lemma T_nat (n k : ℕ) : T n (k : ℤ) = (n.choose k * (n + k).choose k : ℕ) := by simp [T]

lemma T_neg (n : ℕ) {k : ℤ} (h : k < 0) : T n k = 0 := by simp [T, h]

/-- `C(n,k) C(n+k,k) = (n+k)!/(k!² (n-k)!)` for all `k ≥ 0`. -/
lemma T_eq (n k : ℕ) :
    T n k = (n + k).factorial * invFact ℚ k ^ 2 * invFact ℚ (n - k) := by
  rw [T_nat, Nat.cast_mul, choose_eq n k, choose_eq (n + k) k]
  have : (((n + k : ℕ) : ℤ) - k) = ((n : ℕ) : ℤ) := by push_cast; ring
  rw [this, invFact_nat n]
  have h2 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

/-- The common factor `h = (n+k-1)!/(k!² (n+1-k)!)`. -/
def h (n k : ℕ) : ℚ := (n + k - 1).factorial * invFact ℚ k ^ 2 * invFact ℚ (n + 1 - k)

/-- The four neighbouring terms as polynomials times the common factor `h`. -/
lemma common_factor {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    T (n + 1) k = (n + k) * (n + k + 1) * h n k ∧
    T n k = (n + k) * (n + 1 - k) * h n k ∧
    T (n - 1) k = (n + 1 - k) * (n - k) * h n k ∧
    T n (k - 1) = k ^ 2 * h n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : invFact ℚ ((m + 1 : ℕ) - k) =
      ((m + 1 : ℕ) + 1 - k) * invFact ℚ ((m + 1 : ℕ) + 1 - k) := by
    rw [invFact_step]
    rw [show ((m + 1 : ℕ) - (k : ℤ) + 1) = (m + 1 : ℕ) + 1 - k by ring]
    push_cast; ring
  have e2 : invFact ℚ ((m : ℕ) - k) = ((m + 1 : ℕ) - k) * invFact ℚ ((m + 1 : ℕ) - k) := by
    rw [invFact_step]
    rw [show ((m : ℕ) - (k : ℤ) + 1) = (m + 1 : ℕ) - k by push_cast; ring]
    push_cast; ring
  have f1 : ((m + 1 + 1 + k).factorial : ℚ) = (m + k + 2) * ((m + k + 1) * (m + k).factorial) := by
    rw [show m + 1 + 1 + k = m + k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have f2 : ((m + 1 + k).factorial : ℚ) = (m + k + 1) * (m + k).factorial := by
    rw [show m + 1 + k = m + k + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have f3 : m + 1 + k - 1 = m + k := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [T_eq, h, f3, f1]; push_cast; ring
  · rw [T_eq, h, f3, f2, e1]; push_cast; ring
  · rw [show m + 1 - 1 = m by omega, T_eq, h, f3, e2, e1]; push_cast; ring
  · rcases k with _ | k
    · rw [T_neg _ (by simp)]; simp
    · have g : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) := by push_cast; ring
      have g2 : invFact ℚ k = (k + 1) * invFact ℚ ((k + 1 : ℕ) : ℤ) := by
        rw [invFact_step]; push_cast; ring
      rw [g, T_eq, h, f3, g2,
        show m + (k + 1) = m + 1 + k by ring,
        show (((m + 1 : ℕ) : ℤ) + 1 - (k + 1 : ℕ)) = (m + 1 : ℕ) - k by push_cast; ring]
      push_cast; ring

end
end Arche.Lessons.Hypergeometric.Defs
