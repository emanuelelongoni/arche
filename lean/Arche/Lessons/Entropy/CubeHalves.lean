import Mathlib
import Arche.Lessons.Entropy.Shared

noncomputable section
namespace Arche.Lessons.Entropy.CubeHalves
open Finset Real
open Arche.Lessons.FiniteChance.Entropy (two)
open Arche.Lessons.Entropy.Shared
open scoped Classical

/-- `g(m) = m log₂ m / 2`, and `g(0) = 0`. -/
def g (m : ℝ) : ℝ := 1 / 2 * m * (log m / log 2)

/-- The chord of the concave function `h` from `0` to `1/2`. -/
lemma chord {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 2 * t * log 2 ≤ binEntropy t := by
  have c := strictConcave_binEntropy.concaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (2⁻¹ : ℝ) ∈ Set.Icc 0 1 by norm_num) (show 0 ≤ 1 - 2 * t by linarith)
    (show 0 ≤ 2 * t by linarith) (by ring)
  simp only [smul_eq_mul, binEntropy_zero, binEntropy_two_inv, mul_zero, zero_add] at c
  rwa [show 2 * t * 2⁻¹ = t by ring] at c

/-- Step 1. The inequality for two numbers. -/
lemma twoNumbers {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) (ha : 0 < a) :
    g a + g b + b ≤ g (a + b) := by
  rcases hb.eq_or_lt with rfl | hb
  · simp [g]
  have s : 0 < a + b := by linarith
  have c := chord (t := b / (a + b)) (by positivity) (by rw [div_le_iff₀ s]; linarith)
  have e : (a + b) * binEntropy (b / (a + b)) =
      a * (log (a + b) - log a) + b * (log (a + b) - log b) := by
    have o : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    rw [binEntropy, o, inv_div, inv_div, log_div s.ne' hb.ne', log_div s.ne' ha.ne']
    field_simp
    ring
  have d := mul_le_mul_of_nonneg_left c s.le
  rw [e, show (a + b) * (2 * (b / (a + b)) * log 2) = 2 * b * log 2 by field_simp] at d
  have k : g (a + b) - (g a + g b) - b =
      (a * (log (a + b) - log a) + b * (log (a + b) - log b) - 2 * b * log 2) / (2 * log 2) := by
    unfold g
    field_simp [two.ne']
    ring
  have : 0 ≤ g (a + b) - (g a + g b) - b := by
    rw [k]
    exact div_nonneg (by linarith) (by linarith [two])
  linarith

/-- The elements with the last coordinate `b`, without this coordinate. -/
def half {n : ℕ} (A : Finset (Fin (n + 1) → Bool)) (b : Bool) : Finset (Fin n → Bool) :=
  univ.filter fun y => (Fin.snoc y b : Fin (n + 1) → Bool) ∈ A

/-- Count a set by its two halves. -/
lemma halves {n : ℕ} (A : Finset (Fin (n + 1) → Bool)) : #A = #(half A false) + #(half A true) := by
  have e : #A = ∑ x : Fin (n + 1) → Bool, if x ∈ A then 1 else 0 := by simp
  rw [e, ← Equiv.sum_comp (Fin.snocEquiv fun _ => Bool), Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp only [half, card_filter]
  rfl

/-- The edges of `A` are those of the two halves and one for each element of both. -/
lemma cut {n : ℕ} (A : Finset (Fin (n + 1) → Bool)) :
    edges A = edges (half A false) + edges (half A true) + #(half A false ∩ half A true) := by
  have low (i : Fin n) (b : Bool) : half (A.filter fun x => turn x i.castSucc ∈ A) b =
      (half A b).filter fun y => turn y i ∈ half A b := by
    ext y
    have : turn (Fin.snoc y b : Fin (n + 1) → Bool) i.castSucc = Fin.snoc (turn y i) b := by
      simp [turn, Fin.snoc_update]
    simp [half, this]
  have last (b : Bool) : half (A.filter fun x => turn x (Fin.last n) ∈ A) b =
      half A false ∩ half A true := by
    ext y
    have : turn (Fin.snoc y b : Fin (n + 1) → Bool) (Fin.last n) = Fin.snoc y (!b) := by
      simp [turn, Fin.update_snoc_last]
    cases b <;> simp [half, this, and_comm]
  have t := twice A
  rw [Fin.sum_univ_castSucc, halves (A.filter fun x => turn x (Fin.last n) ∈ A), last, last] at t
  simp_rw [halves (A.filter fun x => turn x (Fin.castSucc _) ∈ A), low] at t
  rw [sum_add_distrib, ← twice, ← twice] at t
  omega

/-- Step 2, by induction on the number of coordinates. The empty set is included, since a half
may be empty. -/
lemma induction : ∀ (n : ℕ) (A : Finset (Fin n → Bool)), (edges A : ℝ) ≤ g #A := by
  intro n
  induction n with
  | zero =>
    intro A
    have z : edges A = 0 := by simpa using twice A
    have c : #A ≤ 1 := card_le_one_of_subsingleton A
    interval_cases h : #A <;> simp [g, z]
  | succ n ih =>
    intro A
    have join {a b e f i : ℕ} (he : (e : ℝ) ≤ g a) (hf : (f : ℝ) ≤ g b) (hi : i ≤ b)
        (h : b ≤ a) : ((e + f + i : ℕ) : ℝ) ≤ g (a + b : ℕ) := by
      rcases Nat.eq_zero_or_pos a with rfl | pos
      · obtain rfl : b = 0 := by omega
        obtain rfl : i = 0 := by omega
        simp only [g, Nat.cast_zero, mul_zero, zero_mul] at he hf
        simp [g]
        linarith
      · have hi : (i : ℝ) ≤ b := by exact_mod_cast hi
        push_cast
        linarith [twoNumbers (a := a) (b := b) (by positivity) (by exact_mod_cast h)
          (by exact_mod_cast pos)]
    rw [cut, halves A]
    rcases le_total #(half A true) #(half A false) with h | h
    · exact join (ih _) (ih _) (card_le_card inter_subset_right) h
    · rw [add_comm (edges _) (edges _), add_comm #(half A false)]
      exact join (ih _) (ih _) (card_le_card inter_subset_left) h

/-- prob.entropy.cube.proof-by-halves: the bound by induction, and the case of equality. -/
theorem result {n : ℕ} : (∀ A : Finset (Fin n → Bool), A.Nonempty →
      (edges A : ℝ) ≤ 1 / 2 * #A * (log #A / log 2)) ∧
    ∀ (K : Finset (Fin n)) (v : Fin n → Bool),
      (edges (fixed K v) : ℝ) = 1 / 2 * #(fixed K v) * (log #(fixed K v) / log 2) :=
  ⟨fun A _ => induction n A, fixedEquality⟩
end Arche.Lessons.Entropy.CubeHalves
