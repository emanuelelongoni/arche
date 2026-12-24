import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Filter Topology
noncomputable section
namespace Arche.Lessons.ComplexDynamics.Newton

/-- The polynomial `(z-a)(z-b)`. -/
def P (a b z : ℂ) : ℂ := (z - a) * (z - b)

/-- One step of Newton's method, `z - P(z)/P'(z)`. It is meant for `z ≠ (a+b)/2`. -/
def N (a b z : ℂ) : ℂ := z - P a b z / deriv (P a b) z

/-- `z` is a sequence of Newton's method: the rule `z (n+1) = N (z n)` holds as long as
none of `z 0, …, z n` is the midpoint. The term `z n` is defined if none of the
earlier terms is the midpoint; the other values of `z` carry no information. -/
def Run (a b : ℂ) (z : ℕ → ℂ) : Prop :=
  ∀ n, (∀ k ≤ n, z k ≠ (a + b) / 2) → z (n + 1) = N a b (z n)

/-- The new coordinate, in which `a` is `0` and `b` is `∞`. -/
def φ (a b z : ℂ) : ℂ := (z - a) / (z - b)

variable {a b : ℂ}

lemma denominator {z : ℂ} (hz : z ≠ (a + b) / 2) : 2 * z - a - b ≠ 0 := by
  intro h
  exact hz (by linear_combination h / 2)

lemma derivative (z : ℂ) : deriv (P a b) z = 2 * z - a - b := by
  have h := ((hasDerivAt_id z).sub_const a).mul ((hasDerivAt_id z).sub_const b)
  have e : deriv (P a b) z = 1 * (z - b) + (z - a) * 1 := h.deriv
  rw [e]; ring

lemma formula {z : ℂ} (hz : z ≠ (a + b) / 2) :
    N a b z = (z ^ 2 - a * b) / (2 * z - a - b) := by
  have h := denominator hz
  rw [N, derivative, P, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  ring

/-- Step 1, the distance from the first zero. -/
lemma first {z : ℂ} (hz : z ≠ (a + b) / 2) :
    N a b z - a = (z - a) ^ 2 / (2 * z - a - b) := by
  have h := denominator hz
  rw [formula hz, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  ring

lemma exchange : N a b = N b a := by
  have e : P a b = P b a := by funext z; simp only [P]; ring
  funext z
  rw [N, N, e]

/-- Step 1, the distance from the second zero, by exchanging `a` and `b`. -/
lemma second {z : ℂ} (hz : z ≠ (a + b) / 2) :
    N a b z - b = (z - b) ^ 2 / (2 * z - a - b) := by
  rw [exchange, first (by rwa [add_comm])]
  congr 1; ring

lemma stays {z : ℂ} (hz : z ≠ (a + b) / 2) (hb : z ≠ b) : N a b z ≠ b := by
  rw [← sub_ne_zero, second hz]
  exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hb)) (denominator hz)

/-- Step 1. In the new coordinate the method is squaring. -/
lemma squares {z : ℂ} (hz : z ≠ (a + b) / 2) :
    φ a b (N a b z) = φ a b z ^ 2 := by
  have h := denominator hz
  rw [φ, first hz, second hz, φ, div_div_div_cancel_right₀ h, div_pow]

lemma middle (ne : a ≠ b) : φ a b ((a + b) / 2) = -1 := by
  have h : (a + b) / 2 - b ≠ 0 := by
    intro h; exact ne (by linear_combination 2 * h)
  rw [φ, div_eq_iff h]; ring

lemma notOne (ne : a ≠ b) {z : ℂ} (hb : z ≠ b) : φ a b z ≠ 1 := by
  intro h
  rw [φ, div_eq_iff (sub_ne_zero.mpr hb), one_mul] at h
  exact ne (sub_right_injective h)

lemma back (ne : a ≠ b) {z : ℂ} (hb : z ≠ b) :
    z = (a - b * φ a b z) / (1 - φ a b z) := by
  rw [eq_div_iff (sub_ne_zero.mpr (notOne ne hb).symm), φ]
  have k := sub_ne_zero.mpr hb
  field_simp
  ring

/-- Step 2. The sequence tends to the closer zero. -/
lemma closer (ne : a ≠ b) {z : ℕ → ℂ} (run : Run a b z) (h : ‖z 0 - a‖ < ‖z 0 - b‖) :
    (∀ n, z n ≠ (a + b) / 2) ∧ Tendsto z atTop (𝓝 a) := by
  have b0 : z 0 ≠ b := by
    intro e
    rw [e, sub_self, norm_zero] at h
    exact (norm_nonneg _).not_gt h
  have small : ‖φ a b (z 0)‖ < 1 := by
    rw [φ, norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr b0))]
    exact h
  have mid {w : ℂ} {n : ℕ} (e : φ a b w = φ a b (z 0) ^ 2 ^ n) : w ≠ (a + b) / 2 := by
    rintro rfl
    have := pow_lt_one₀ (norm_nonneg _) small (pow_ne_zero n two_ne_zero)
    rw [← norm_pow, ← e, middle ne, norm_neg, norm_one] at this
    exact this.false
  have all (n : ℕ) : (∀ k ≤ n, z k ≠ (a + b) / 2) ∧ z n ≠ b ∧
      φ a b (z n) = φ a b (z 0) ^ 2 ^ n := by
    induction n with
    | zero =>
      refine ⟨fun k hk => ?_, b0, by rw [pow_zero, pow_one]⟩
      rw [Nat.le_zero.mp hk]
      exact mid (n := 0) (by rw [pow_zero, pow_one])
    | succ n ih =>
      obtain ⟨d, hb, e⟩ := ih
      have hn := d n le_rfl
      have e' : φ a b (z (n + 1)) = φ a b (z 0) ^ 2 ^ (n + 1) := by
        rw [run n d, squares hn, e, ← pow_mul, pow_succ]
      refine ⟨fun k hk => ?_, by rw [run n d]; exact stays hn hb, e'⟩
      rcases Nat.le_succ_iff.mp hk with hk | rfl
      · exact d k hk
      · exact mid e'
  refine ⟨fun n => (all n).1 n le_rfl, ?_⟩
  have zero : Tendsto (fun n => φ a b (z n)) atTop (𝓝 0) := by
    exact ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).congr fun n => (all n).2.2.symm
  have lim := (tendsto_const_nhds (x := a)).sub (zero.const_mul b) |>.div
    ((tendsto_const_nhds (x := (1 : ℂ))).sub zero) (by simp)
  simp only [mul_zero, sub_zero, div_one] at lim
  exact lim.congr fun n => (back ne (all n).2.1).symm

/-- Equal distances mean that the coordinate has the absolute value 1. -/
lemma onLine (ne : a ≠ b) {z : ℂ} : ‖z - a‖ = ‖z - b‖ ↔ z ≠ b ∧ ‖φ a b z‖ = 1 := by
  constructor
  · intro h
    have hb : z ≠ b := by
      rintro rfl
      rw [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h
      exact ne h.symm
    refine ⟨hb, ?_⟩
    rw [φ, norm_div, h, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb))]
  · rintro ⟨hb, h⟩
    rwa [φ, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb))] at h

/-- Step 3. The line is kept, as long as the terms are defined. -/
lemma line (ne : a ≠ b) {z : ℕ → ℂ} (run : Run a b z) (h : ‖z 0 - a‖ = ‖z 0 - b‖) (n : ℕ)
    (d : ∀ k < n, z k ≠ (a + b) / 2) : ‖z n - a‖ = ‖z n - b‖ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨hb, one⟩ := (onLine ne).mp (ih fun k hk => d k (hk.trans n.lt_succ_self))
    have hn := d n n.lt_succ_self
    rw [run n fun k hk => d k (Nat.lt_succ_of_le hk)]
    exact (onLine ne).mpr ⟨stays hn hb, by rw [squares hn, norm_pow, one, one_pow]⟩

/-- Step 3. There is no limit on the line. -/
lemma noLimit (ne : a ≠ b) {z : ℕ → ℂ} (run : Run a b z) (h : ‖z 0 - a‖ = ‖z 0 - b‖)
    (d : ∀ n, z n ≠ (a + b) / 2) (w : ℂ) : ¬ Tendsto z atTop (𝓝 w) := by
  intro lim
  have on (n : ℕ) := line ne run h n fun k _ => d k
  obtain ⟨hb, one⟩ := (onLine ne).mp (tendsto_nhds_unique
    ((lim.sub_const a).norm.congr on) (lim.sub_const b).norm)
  have t : Tendsto (fun n => φ a b (z n)) atTop (𝓝 (φ a b w)) :=
    (lim.sub_const a).div (lim.sub_const b) (sub_ne_zero.mpr hb)
  have e : φ a b w = φ a b w ^ 2 :=
    tendsto_nhds_unique (t.comp (tendsto_add_atTop_nat 1)) ((t.pow 2).congr fun n => by
      rw [Function.comp_apply, run n fun k _ => d k, squares (d n)])
  have nz : φ a b w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at one; exact zero_ne_one one
  exact notOne ne hb (mul_left_cancel₀ nz (by rw [mul_one, ← sq, ← e]))

/-- ana.complex-dynamics.newton.proof. The formula for `N` and both parts. -/
theorem newton (ne : a ≠ b) :
    (∀ z, z ≠ (a + b) / 2 → deriv (P a b) z ≠ 0 ∧
      N a b z = (z ^ 2 - a * b) / (2 * z - a - b)) ∧
    ∀ z : ℕ → ℂ, Run a b z →
      (‖z 0 - a‖ < ‖z 0 - b‖ → (∀ n, z n ≠ (a + b) / 2) ∧ Tendsto z atTop (𝓝 a)) ∧
      (‖z 0 - b‖ < ‖z 0 - a‖ → (∀ n, z n ≠ (a + b) / 2) ∧ Tendsto z atTop (𝓝 b)) ∧
      (‖z 0 - a‖ = ‖z 0 - b‖ →
        (∀ n, (∀ k < n, z k ≠ (a + b) / 2) → ‖z n - a‖ = ‖z n - b‖) ∧
        ((∀ n, z n ≠ (a + b) / 2) → ¬ ∃ w, Tendsto z atTop (𝓝 w))) := by
  refine ⟨fun z hz => ⟨by rw [derivative]; exact denominator hz, formula hz⟩,
    fun z run => ⟨closer ne run, fun h => ?_, fun h => ⟨line ne run h, fun d => ?_⟩⟩⟩
  · have run' : Run b a z := by
      intro n d
      rw [← exchange]
      exact run n (by simpa only [add_comm b a] using d)
    simpa only [add_comm b a] using closer ne.symm run' h
  · rintro ⟨w, lim⟩
    exact noLimit ne run h d w lim

end Arche.Lessons.ComplexDynamics.Newton
