import Arche.Lessons.Next.N12Walks.FewerStreets
import Arche.Lessons.Next.N12Walks.Visits

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets4.Transition

open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical

noncomputable section

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {G : SimpleGraph V} [LF G] {a : V} {X : ℕ → Ω → V}

def step (G : SimpleGraph V) [LF G] (x y : V) : ℝ≥0∞ :=
  if G.Adj x y then (deg G x : ℝ≥0∞)⁻¹ else 0

def p (G : SimpleGraph V) [LF G] : ℕ → V → V → ℝ≥0∞
  | 0, x, y => if x = y then 1 else 0
  | n + 1, x, y => ∑' z, step G x z * p G n z y

theorem step_finite_sum (x : V) (f : V → ℝ≥0∞) :
    (∑' z, step G x z * f z) = (∑ z ∈ nb G x, f z) / (deg G x : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := nb G x)]
  · simp only [div_eq_mul_inv, mul_comm _ ((deg G x : ℝ≥0∞)⁻¹), Finset.mul_sum]
    exact Finset.sum_congr rfl fun z hz => by rw [step, ite_eq_left (mem_nb.mp hz)]
  · intro z hz
    rw [step, ite_eq_right (fun adj => hz (mem_nb.mpr adj)), zero_mul]

theorem p_le_one (positive : ∀ x, 0 < deg G x) (n : ℕ) (x y : V) : p G n x y ≤ 1 := by
  induction n generalizing x y with
  | zero => by_cases h : x = y <;> simp [p, h]
  | succ n ih =>
    rw [p, step_finite_sum]
    have h : (∑ z ∈ nb G x, p G n z y) ≤ ∑ _z ∈ nb G x, (1 : ℝ≥0∞) :=
      Finset.sum_le_sum fun z _ => ih z y
    have d : (deg G x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (positive x).ne'
    have h' : (∑ z ∈ nb G x, p G n z y) * (deg G x : ℝ≥0∞)⁻¹ ≤
        (∑ _z ∈ nb G x, (1 : ℝ≥0∞)) * (deg G x : ℝ≥0∞)⁻¹ := by gcongr
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h'
    change _ ≤ (deg G x : ℝ≥0∞) * (deg G x : ℝ≥0∞)⁻¹ at h'
    simpa [div_eq_mul_inv, ENNReal.mul_inv_cancel d (ENNReal.natCast_ne_top _)] using h'

theorem composition (m n : ℕ) (x y : V) :
    p G (m + n) x y = ∑' z, p G m x z * p G n z y := by
  induction m generalizing x with
  | zero =>
    simp only [zero_add, p]
    rw [tsum_eq_single x]
    · simp
    · intro z hz; simp [Ne.symm hz]
  | succ m ih =>
    simp only [Nat.succ_add, p]
    simp_rw [ih, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    simp_rw [mul_assoc]

theorem symmetry (regular : ∀ x y, deg G x = deg G y) (n : ℕ) (x y : V) :
    p G n x y = p G n y x := by
  have stepSym (x y : V) : step G x y = step G y x := by
    by_cases h : G.Adj x y
    · simp [step, h, h.symm, regular x y]
    · have h' : ¬ G.Adj y x := fun hy => h hy.symm
      rw [step, ite_eq_right h, step, ite_eq_right h']
  have first (x y : V) : p G 1 x y = step G x y := by
    simp only [p]
    rw [tsum_eq_single y]
    · simp
    · intro z hz; simp [hz]
  induction n generalizing x y with
  | zero => simp [p, eq_comm]
  | succ n ih =>
    rw [composition n 1 x y]
    have e : p G (n + 1) y x = ∑' z, step G y z * p G n z x := rfl
    rw [e]
    apply tsum_congr
    intro z
    rw [first, stepSym z y, ih x z, mul_comm]

lemma toReal_step (positive : ∀ x, 0 < deg G x) (n : ℕ) (x y : V) :
    (p G (n + 1) x y).toReal = (∑ z ∈ nb G x, (p G n z y).toReal) / deg G x := by
  rw [p, step_finite_sum, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  exact fun z _ => ne_top_of_le_ne_top ENNReal.one_ne_top (p_le_one positive n z y)

theorem at_time [Countable V] (walk : IsWalk G a μ X) (positive : ∀ x, 0 < deg G x)
    (n : ℕ) (y : V) : μ {ω | X n ω = y} = p G n a y := by
  have := walk.prob
  have after (j k : ℕ) (x : ℕ → V) :
      μ.real (Pre X x k ∩ {ω | X (k + j) ω = y}) =
        μ.real (Pre X x k) * (p G j (x k) y).toReal := by
    induction j generalizing k x with
    | zero =>
      simp only [Nat.add_zero, p]
      by_cases eq : x k = y
      · have sub : Pre X x k ⊆ {ω | X k ω = y} := fun ω hw => (hw k le_rfl).trans eq
        simp [eq, inter_eq_left.mpr sub]
      · have disj : Disjoint (Pre X x k) {ω | X k ω = y} :=
          disjoint_left.mpr fun ω hw hy => eq ((hw k le_rfl).symm.trans hy)
        simp [eq, disjoint_iff_inter_eq_empty.mp disj]
    | succ j ih =>
      rw [show k + (j + 1) = (k + 1) + j by omega,
        walk.split positive x k (walk.meas _ y), toReal_step positive]
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      rw [ih, pre_update, Function.update_self]
      have h := walk.step k x z (mem_nb.mp hz)
      change μ.real (Pre X x k ∩ {ω | X (k + 1) ω = z}) = μ.real (Pre X x k) / deg G (x k) at h
      rw [h]
      ring
  have one : μ.real (Pre X (fun _ => a) 0) = 1 := by simpa using walk.pre_zero univ
  have e := after n 0 (fun _ => a)
  rw [walk.pre_zero, one, one_mul, zero_add] at e
  have finite := ne_top_of_le_ne_top ENNReal.one_ne_top (p_le_one positive n a y)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) finite).mp e

end

end Arche.Lessons.Astra.ProbWalksChanceAndNets4.Transition
