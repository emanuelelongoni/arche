import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic

/-!
Definitions of `prob.ising.model`: spins on a finite set, weights, averages, the Ising model
with couplings and fields, and boundary conditions on finite subsets of the grid.
The spin 1 is `true`, the spin -1 is `false`.
-/

noncomputable section
namespace Arche.Lessons.IsingModel
open Finset

variable {V : Type*}

/-- The spin as a real number. -/
def sp (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sp_true : sp true = 1 := rfl
@[simp] lemma sp_false : sp false = -1 := by simp [sp]
@[simp] lemma sp_not (b : Bool) : sp (!b) = -sp b := by cases b <;> simp
@[simp] lemma sp_mul_self (b : Bool) : sp b * sp b = 1 := by cases b <;> simp
lemma sp_beq (a b : Bool) : sp (a == b) = sp a * sp b := by cases a <;> cases b <;> simp
lemma sp_eq (b : Bool) : sp b = 1 ∨ sp b = -1 := by cases b <;> simp
lemma sp_le (b : Bool) : sp b ≤ 1 := by cases b <;> norm_num
lemma le_sp (b : Bool) : -1 ≤ sp b := by cases b <;> norm_num

/-- The product of the spins in `A`. -/
def mon (σ : V → Bool) (A : Finset V) : ℝ := ∏ x ∈ A, sp (σ x)

@[simp] lemma mon_empty (σ : V → Bool) : mon σ ∅ = 1 := by simp [mon]
@[simp] lemma mon_singleton (σ : V → Bool) (x : V) : mon σ {x} = sp (σ x) := by simp [mon]
lemma mon_pair [DecidableEq V] (σ : V → Bool) {x y : V} (h : x ≠ y) :
    mon σ {x, y} = sp (σ x) * sp (σ y) := by simp [mon, prod_pair h]
lemma mon_eq (σ : V → Bool) (A : Finset V) : mon σ A = 1 ∨ mon σ A = -1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [mon, prod_insert ha] at *
    rcases ih with h | h <;> rcases sp_eq (σ a) with k | k <;> simp [h, k]
lemma mon_le (σ : V → Bool) (A : Finset V) : mon σ A ≤ 1 := by
  rcases mon_eq σ A with h | h <;> rw [h]; norm_num
lemma le_mon (σ : V → Bool) (A : Finset V) : -1 ≤ mon σ A := by
  rcases mon_eq σ A with h | h <;> rw [h]; norm_num

variable [Fintype V] [DecidableEq V]

/-- The weight of a configuration for the interaction `J`. The value `J ∅` is not used. -/
def weight (J : Finset V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (∑ A with A.Nonempty, J A * mon σ A)

/-- The partition function. -/
def part (J : Finset V → ℝ) : ℝ := ∑ σ, weight J σ

/-- The average of a function of the configuration. -/
def avg (J : Finset V → ℝ) (f : (V → Bool) → ℝ) : ℝ := (∑ σ, f σ * weight J σ) / part J

omit [DecidableEq V] in
lemma weight_pos (J : Finset V → ℝ) (σ : V → Bool) : 0 < weight J σ := Real.exp_pos _
lemma part_pos (J : Finset V → ℝ) : 0 < part J :=
  sum_pos (fun σ _ => weight_pos J σ) univ_nonempty

/-- The interaction of an Ising model with couplings `K` and fields `h`. -/
def ising (K : V → V → ℝ) (h : V → ℝ) (A : Finset V) : ℝ :=
  if A.card = 1 then ∑ x ∈ A, h x
  else if A.card = 2 then (∑ x ∈ A, ∑ y ∈ A.erase x, K x y) / 2
  else 0

omit [Fintype V] in
@[simp] lemma ising_singleton (K : V → V → ℝ) (h : V → ℝ) (x : V) : ising K h {x} = h x := by
  simp [ising]

omit [Fintype V] in
lemma ising_pair {K : V → V → ℝ} (sym : ∀ x y, K x y = K y x) (h : V → ℝ) {x y : V}
    (ne : x ≠ y) : ising K h {x, y} = K x y := by
  have e1 : ({x, y} : Finset V).erase x = {y} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]; grind
  have e2 : ({x, y} : Finset V).erase y = {x} := by
    ext z; simp only [mem_erase, mem_insert, mem_singleton]; grind
  rw [ising, card_pair ne, ite_eq_right (by norm_num), ite_eq_left rfl, sum_pair ne, e1, e2]
  simp [sym y x]

omit [Fintype V] in
lemma ising_other (K : V → V → ℝ) (h : V → ℝ) {A : Finset V} (h1 : A.card ≠ 1)
    (h2 : A.card ≠ 2) : ising K h A = 0 := by simp [ising, h1, h2]

private lemma pick {a b : V} (ne : a ≠ b) (c : ℝ) :
    ∑ x, ∑ y ∈ univ.erase x, (if x = a then if y = b then c else 0 else 0) = c := by
  rw [sum_eq_single a (by intro x _ hx; simp [hx]) (by simp)]
  simp [ne.symm]

/-- The sum in the exponent is the usual one: pairs count once. -/
lemma ising_energy (K : V → V → ℝ) (h : V → ℝ) (σ : V → Bool) :
    ∑ A with A.Nonempty, ising K h A * mon σ A =
      (∑ x, ∑ y ∈ univ.erase x, K x y * sp (σ x) * sp (σ y)) / 2 + ∑ x, h x * sp (σ x) := by
  have split (A : Finset V) : (if A.Nonempty then ising K h A * mon σ A else 0) =
      (∑ x, ∑ y ∈ univ.erase x, if A = {x, y} then K x y * sp (σ x) * sp (σ y) else 0) / 2 +
        ∑ x, if A = {x} then h x * sp (σ x) else 0 := by
    by_cases h1 : A.card = 1
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
      have z : ∀ x, ∀ y ∈ univ.erase x,
          (if ({a} : Finset V) = {x, y} then K x y * sp (σ x) * sp (σ y) else 0) = 0 := by
        intro x y hy
        rw [ite_eq_right]
        intro e
        have := congrArg card e
        rw [card_pair (ne_of_mem_erase hy).symm] at this
        simp at this
      rw [sum_congr rfl fun x _ => sum_eq_zero (z x)]
      simp [ising_singleton]
    · have s1 : ∀ x : V, A ≠ {x} := by rintro x rfl; simp at h1
      by_cases h2 : A.card = 2
      · obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp h2
        have q : ∀ x, ∀ y ∈ univ.erase x,
            (if ({a, b} : Finset V) = {x, y} then K x y * sp (σ x) * sp (σ y) else 0) =
            (if x = a then if y = b then K a b * sp (σ a) * sp (σ b) else 0 else 0) +
            (if x = b then if y = a then K b a * sp (σ b) * sp (σ a) else 0 else 0) := by
          intro x y hy
          have hxy := (ne_of_mem_erase hy).symm
          have iff : ({a, b} : Finset V) = {x, y} ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
            constructor
            · intro e
              have ha : a ∈ ({x, y} : Finset V) := e ▸ by simp
              have hb : b ∈ ({x, y} : Finset V) := e ▸ by simp
              simp only [mem_insert, mem_singleton] at ha hb
              grind
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · rfl
              · exact pair_comm _ _
          by_cases c : (x = a ∧ y = b)
          · obtain ⟨rfl, rfl⟩ := c; simp [ne]
          · by_cases c' : (x = b ∧ y = a)
            · obtain ⟨rfl, rfl⟩ := c'; simp [ne.symm, pair_comm]
            · rw [ite_eq_right (by rw [iff]; tauto)]
              have : (if x = a then if y = b then K a b * sp (σ a) * sp (σ b) else 0 else 0) = 0 := by
                split_ifs <;> tauto
              have : (if x = b then if y = a then K b a * sp (σ b) * sp (σ a) else 0 else 0) = 0 := by
                split_ifs <;> tauto
              linarith
        rw [sum_congr rfl fun x _ => sum_congr rfl (q x)]
        have e1 : ({a, b} : Finset V).erase a = {b} := by
          ext z; simp only [mem_erase, mem_insert, mem_singleton]; grind
        have e2 : ({a, b} : Finset V).erase b = {a} := by
          ext z; simp only [mem_erase, mem_insert, mem_singleton]; grind
        have e3 : ∀ x : V, ({a, b} : Finset V) ≠ {x} := s1
        rw [ite_eq_left (by simp), ising, ite_eq_right h1, ite_eq_left h2, sum_pair ne, e1, e2, mon_pair σ ne]
        simp only [sum_add_distrib, sum_singleton, e3, ite_false, sum_const_zero, add_zero]
        rw [pick ne, pick ne.symm]
        ring
      · have s2 : ∀ x, ∀ y ∈ univ.erase x,
            (if A = {x, y} then K x y * sp (σ x) * sp (σ y) else 0) = 0 := by
          intro x y hy
          rw [ite_eq_right]
          rintro rfl
          exact h2 (card_pair (ne_of_mem_erase hy).symm)
        rw [sum_congr rfl fun x _ => sum_eq_zero (s2 x)]
        simp [s1, ising_other K h h1 h2]
  rw [sum_filter, sum_congr rfl fun A _ => split A, sum_add_distrib, ← sum_div, sum_comm]
  congr 1
  · congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by simp
  · rw [sum_comm]
    exact sum_congr rfl fun y _ => by simp

lemma weight_ising (K : V → V → ℝ) (h : V → ℝ) (σ : V → Bool) :
    weight (ising K h) σ =
      Real.exp ((∑ x, ∑ y ∈ univ.erase x, K x y * sp (σ x) * sp (σ y)) / 2 +
        ∑ x, h x * sp (σ x)) := by
  rw [weight, ising_energy]

omit [Fintype V] in
/-- Nonnegative couplings and fields give a nonnegative interaction. -/
lemma ising_nonneg {K : V → V → ℝ} {h : V → ℝ} (hK : ∀ x y, 0 ≤ K x y) (hh : ∀ x, 0 ≤ h x)
    (A : Finset V) : 0 ≤ ising K h A := by
  unfold ising
  split_ifs
  · exact sum_nonneg fun x _ => hh x
  · exact div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => hK x y) (by norm_num)
  · exact le_rfl

omit [Fintype V] in
lemma ising_mono {K K' : V → V → ℝ} {h h' : V → ℝ} (hK : ∀ x y, K x y ≤ K' x y)
    (hh : ∀ x, h x ≤ h' x) (A : Finset V) : ising K h A ≤ ising K' h' A := by
  unfold ising
  split_ifs
  · exact sum_le_sum fun x _ => hh x
  · exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => sum_le_sum fun y _ => hK x y)
      (by norm_num)
  · exact le_rfl

/-! ### The grid and boundary conditions -/

/-- Neighbours in the grid: points at distance 1. -/
def Nb {d : ℕ} (x y : Fin d → ℤ) : Prop := ∑ i, |x i - y i| = 1

instance {d : ℕ} (x y : Fin d → ℤ) : Decidable (Nb x y) :=
  inferInstanceAs (Decidable (∑ i, |x i - y i| = 1))

lemma Nb.symm {d : ℕ} {x y : Fin d → ℤ} (h : Nb x y) : Nb y x := by
  unfold Nb at *; simpa only [abs_sub_comm] using h

lemma nb_comm {d : ℕ} (x y : Fin d → ℤ) : Nb x y ↔ Nb y x := ⟨Nb.symm, Nb.symm⟩

lemma Nb.ne {d : ℕ} {x y : Fin d → ℤ} (h : Nb x y) : x ≠ y := by
  rintro rfl; simp [Nb] at h

/-- The finite set of the neighbours of `x`. -/
def nbs {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) := (Icc (x - 1) (x + 1)).filter (Nb x)

@[simp] lemma mem_nbs {d : ℕ} {x y : Fin d → ℤ} : y ∈ nbs x ↔ Nb x y := by
  rw [nbs, mem_filter, and_iff_right_iff_imp]
  intro h
  have b (i : Fin d) : |x i - y i| ≤ 1 :=
    h ▸ single_le_sum (f := fun i => |x i - y i|) (fun i _ => abs_nonneg _) (mem_univ i)
  rw [mem_Icc]
  constructor <;> intro i <;> have := abs_le.mp (b i) <;> simp <;> omega

/-- The interaction on `Λ` with inverse temperature `β` and boundary condition `η`. -/
def bc {d : ℕ} (Λ : Finset (Fin d → ℤ)) (β : ℝ) (η : (Fin d → ℤ) → Bool) : Finset Λ → ℝ :=
  ising (fun x y => if Nb x.1 y.1 then β else 0)
    (fun x => β * ∑ y ∈ (nbs x.1).filter (· ∉ Λ), sp (η y))

/-- Plus boundary conditions. -/
def plus {d : ℕ} : (Fin d → ℤ) → Bool := fun _ => true

/-- Minus boundary conditions. -/
def minus {d : ℕ} : (Fin d → ℤ) → Bool := fun _ => false

end Arche.Lessons.IsingModel
