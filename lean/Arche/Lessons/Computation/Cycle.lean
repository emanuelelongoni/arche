import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-!
# Equal elements and the first meeting on an eventually periodic path

Certifies `nt.computation.cycle.proof`.
-/

namespace Arche.Lessons.Computation.Cycle

variable {S : Type*} {f : S → S} {x : ℕ → S} {R l : ℕ}

/-- Step 1: from `l` on the sequence has the period `R - l`. -/
lemma periodic (hx : ∀ i, x (i + 1) = f (x i)) (hl : l < R) (hR : x R = x l) {i : ℕ}
    (hi : l ≤ i) : x (i + (R - l)) = x i := by
  induction i, hi using Nat.le_induction with
  | base => rw [Nat.add_sub_cancel' hl.le, hR]
  | succ i _ ih => rw [show i + 1 + (R - l) = i + (R - l) + 1 by omega, hx, hx, ih]

/-- Step 1, used `t` times. -/
lemma rounds (hx : ∀ i, x (i + 1) = f (x i)) (hl : l < R) (hR : x R = x l) {i : ℕ}
    (hi : l ≤ i) (t : ℕ) : x (i + (R - l) * t) = x i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show i + (R - l) * (t + 1) = i + (R - l) * t + (R - l) by ring,
      periodic hx hl hR (by omega), ih]

/-- The index in the first round that belongs to `k`. -/
def rho (R l k : ℕ) : ℕ := if k < l then k else l + (k - l) % (R - l)

lemma rho_lt (hl : l < R) (k : ℕ) : rho R l k < R := by
  unfold rho
  have := Nat.mod_lt (k - l) (show 0 < R - l by omega)
  split_ifs <;> omega

lemma x_rho (hx : ∀ i, x (i + 1) = f (x i)) (hl : l < R) (hR : x R = x l) (k : ℕ) :
    x (rho R l k) = x k := by
  unfold rho
  split_ifs with h
  · rfl
  · have e : k = l + (k - l) % (R - l) + (R - l) * ((k - l) / (R - l)) := by
      have := Nat.mod_add_div (k - l) (R - l)
      omega
    conv_rhs => rw [e]
    exact (rounds hx hl hR (by omega) _).symm

/-- Step 2: which elements of the sequence are equal. -/
lemma equalIff (hx : ∀ i, x (i + 1) = f (x i))
    (hinj : ∀ i < R, ∀ j < R, x i = x j → i = j) (hl : l < R) (hR : x R = x l)
    {i j : ℕ} (hij : i < j) : x i = x j ↔ l ≤ i ∧ R - l ∣ j - i := by
  constructor
  · intro h
    have hr : rho R l i = rho R l j := hinj _ (rho_lt hl i) _ (rho_lt hl j) (by
      rw [x_rho hx hl hR, x_rho hx hl hR, h])
    have hi : l ≤ i := by
      by_contra hi
      unfold rho at hr
      split_ifs at hr <;> omega
    refine ⟨hi, ?_⟩
    have hmod : (i - l) % (R - l) = (j - l) % (R - l) := by
      unfold rho at hr
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hr
      omega
    have := (Nat.modEq_iff_dvd' (show i - l ≤ j - l by omega)).1 hmod
    rwa [show j - l - (i - l) = j - i by omega] at this
  · rintro ⟨hi, t, ht⟩
    rw [show j = i + (R - l) * t by omega, rounds hx hl hR hi]

/-- Step 3: the condition for a meeting at the time `i`. -/
lemma meetingIff (hx : ∀ i, x (i + 1) = f (x i))
    (hinj : ∀ i < R, ∀ j < R, x i = x j → i = j) (hl : l < R) (hR : x R = x l)
    {i : ℕ} (hi : 1 ≤ i) : x i = x (2 * i) ↔ l ≤ i ∧ R - l ∣ i := by
  rw [equalIff hx hinj hl hR (show i < 2 * i by omega), show 2 * i - i = i by omega]

/-- Step 4: there is a positive multiple of `R - l` between `l` and `R`. -/
lemma early (hl : l < R) : ∃ i, 1 ≤ i ∧ R - l ∣ i ∧ l ≤ i ∧ i ≤ R := by
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · exact ⟨R, by omega, by simp [h0], by omega, le_rfl⟩
  · -- one of the consecutive integers `l, …, l + c - 1` is a multiple of `c`
    have hc : 0 < R - l := by omega
    have hm := Nat.mod_add_div (l + (R - l) - 1) (R - l)
    have hlt := Nat.mod_lt (l + (R - l) - 1) hc
    exact ⟨(R - l) * ((l + (R - l) - 1) / (R - l)), by omega, Dvd.intro _ rfl, by omega,
      by omega⟩

/-- Certifies `nt.computation.cycle.proof`. The elements `x 0, …, x (R - 1)` are different and
`x R = x l` with `l < R`; the length of the cycle is `R - l`. Part (b) says that one number is
the least time of a meeting and the least positive multiple of `R - l` that is at least `l`,
and that it is at most `R`. -/
theorem cycle (f : S → S) (x : ℕ → S) (hx : ∀ i, x (i + 1) = f (x i))
    (hinj : ∀ i < R, ∀ j < R, x i = x j → i = j) (hl : l < R) (hR : x R = x l) :
    (∀ i j, i < j → (x i = x j ↔ l ≤ i ∧ R - l ∣ j - i)) ∧
    ∃ m, IsLeast {i | 1 ≤ i ∧ x i = x (2 * i)} m ∧
      IsLeast {i | 1 ≤ i ∧ R - l ∣ i ∧ l ≤ i} m ∧ m ≤ R := by
  refine ⟨fun i j hij => equalIff hx hinj hl hR hij, ?_⟩
  have hset : {i | 1 ≤ i ∧ x i = x (2 * i)} = {i | 1 ≤ i ∧ R - l ∣ i ∧ l ≤ i} := by
    ext i
    constructor
    · rintro ⟨h1, h⟩
      have := (meetingIff hx hinj hl hR h1).1 h
      exact ⟨h1, this.2, this.1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (meetingIff hx hinj hl hR h1).2 ⟨h3, h2⟩⟩
  obtain ⟨i, h1, h2, h3, h4⟩ := early hl
  have hne : {i | 1 ≤ i ∧ R - l ∣ i ∧ l ≤ i}.Nonempty := ⟨i, h1, h2, h3⟩
  have hleast : IsLeast {i | 1 ≤ i ∧ R - l ∣ i ∧ l ≤ i} (sInf {i | 1 ≤ i ∧ R - l ∣ i ∧ l ≤ i}) :=
    ⟨Nat.sInf_mem hne, fun j hj => Nat.sInf_le hj⟩
  exact ⟨_, hset ▸ hleast, hleast, (hleast.2 ⟨h1, h2, h3⟩).trans h4⟩

end Arche.Lessons.Computation.Cycle
