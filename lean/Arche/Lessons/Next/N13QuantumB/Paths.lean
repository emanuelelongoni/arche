import Arche.Lessons.Next.N13QuantumB.Shared
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! An amplitude counts paths. -/

open Matrix
open scoped ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Shared2 Arche.Lessons.Quantum.DeutschJozsa
open Arche.Lessons.Next.N13QuantumB.Shared

noncomputable section
namespace Arche.Lessons.Next.N13QuantumB.Paths

variable {n h : ℕ}

/-- A list of steps with exactly `h` coin steps; the step written last is carried out last. -/
inductive Steps (n : ℕ) : ℕ → Type
  | none : Steps n 0
  | coin {h : ℕ} (l : Steps n h) (i : Fin n) : Steps n (h + 1)
  | rev {h : ℕ} (l : Steps n h) (π : Equiv.Perm (Str n)) : Steps n h

/-- The operator of a reversible step, `e_x ↦ e_{π x}`. -/
def move (π : Equiv.Perm (Str n)) : Op (Str n) := of fun y x => if y = π x then 1 else 0

theorem move_basis (π : Equiv.Perm (Str n)) (x : Str n) : move π *ᵥ e x = e (π x) := by
  ext y
  simp [move, Pi.single_apply]

theorem move_unitary (π : Equiv.Perm (Str n)) : (move π)ᴴ * move π = 1 := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, move, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π x) (fun u _ hu => by simp [hu]) (by simp)]
  simp

namespace Steps

/-- The steps, one after the other, applied to a vector. -/
def run : {h : ℕ} → Steps n h → (Str n → ℂ) → Str n → ℂ
  | _, none, v => v
  | _, coin l i, v => Shared.coin i *ᵥ l.run v
  | _, rev l π, v => move π *ᵥ l.run v

/-- The place where the path from `x` with the choices `w` ends. At the coin step number `k` it
goes on with the bit `w k`. -/
def walk : {h : ℕ} → Steps n h → Str n → (Fin h → Fin 2) → Str n
  | _, none, x, _ => x
  | _, coin l i, x, w => Function.update (l.walk x (Fin.init w)) i (w (Fin.last _))
  | _, rev l π, x, w => π (l.walk x w)

/-- All places of the path, the last one first. -/
def places : {h : ℕ} → Steps n h → Str n → (Fin h → Fin 2) → List (Str n)
  | _, none, x, _ => [x]
  | _, coin l i, x, w => (coin l i).walk x w :: l.places x (Fin.init w)
  | _, rev l π, x, w => (rev l π).walk x w :: l.places x w

/-- The number of the coin steps at which the bit is `1` before and after the step. -/
def ones : {h : ℕ} → Steps n h → Str n → (Fin h → Fin 2) → ℕ
  | _, none, _, _ => 0
  | _, coin l i, x, w => l.ones x (Fin.init w) +
      if l.walk x (Fin.init w) i = 1 ∧ (coin l i).walk x w i = 1 then 1 else 0
  | _, rev l _, x, w => l.ones x w

/-- `a_z`: the number of the even paths that end at `z`. -/
def even (l : Steps n h) (x z : Str n) : ℕ :=
  (Finset.univ.filter fun w => l.walk x w = z ∧ Even (l.ones x w)).card

/-- `b_z`: the number of the odd paths that end at `z`. -/
def odd (l : Steps n h) (x z : Str n) : ℕ :=
  (Finset.univ.filter fun w => l.walk x w = z ∧ Odd (l.ones x w)).card

end Steps

open Steps

/-- Different choices give different paths. -/
theorem places_injective (l : Steps n h) (x : Str n) : Function.Injective (l.places x) := by
  induction l with
  | none => exact fun w w' _ => Subsingleton.elim _ _
  | coin l i ih =>
    intro w w' e
    obtain ⟨e1, e2⟩ := List.cons.inj e
    have init := ih e2
    have last : w (Fin.last _) = w' (Fin.last _) := by
      have := congrFun e1 i
      simpa [walk] using this
    rw [← Fin.snoc_init_self w, ← Fin.snoc_init_self w', init, last]
  | rev l π ih => exact fun w w' e => ih (List.cons.inj e).2

/-- Step 1. -/
theorem count (l : Steps n h) (x : Str n) : ∑ z, (l.even x z + l.odd x z) = 2 ^ h := by
  have split (z : Str n) : l.even x z + l.odd x z =
      (Finset.univ.filter fun w => l.walk x w = z).card := by
    rw [even, odd, ← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      have := Nat.even_or_odd (l.ones x w)
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_filter]
      rintro w _ ⟨_, a⟩ ⟨_, b⟩
      exact (Nat.not_even_iff_odd.2 b) a
  simp only [split]
  rw [← Finset.card_eq_sum_card_fiberwise (fun w _ => Finset.mem_univ (l.walk x w))]
  simp

/-- Step 2: each path is one summand with its sign. The induction adds one step at the end. -/
theorem summands (l : Steps n h) (x : Str n) :
    l.run (e x) = r ^ h • ∑ w, (-1 : ℂ) ^ l.ones x w • e (l.walk x w) := by
  induction l with
  | none => simp [run, walk, ones]
  | rev l π ih => simp only [run, ih, mulVec_smul, mulVec_sum, move_basis, ones, walk]
  | @coin h l i ih =>
    have next (w : Fin h → Fin 2) (b : Fin 2) :
        (-1 : ℂ) ^ (Steps.coin l i).ones x (Fin.snoc (α := fun _ => Fin 2) w b) •
          e ((Steps.coin l i).walk x (Fin.snoc (α := fun _ => Fin 2) w b)) =
        (-1 : ℂ) ^ l.ones x w • (-1 : ℂ) ^ ((l.walk x w i : ℕ) * (b : ℕ)) •
          e (Function.update (l.walk x w) i b) := by
      simp only [ones, walk, Fin.init_snoc, Fin.snoc_last, Function.update_self]
      rw [pow_add, mul_smul]
      congr 2
      generalize l.walk x w i = c
      fin_cases b <;> fin_cases c <;> simp
    rw [run, ih, mulVec_smul, mulVec_sum, pow_succ, mul_smul]
    congr 1
    rw [← (Fin.snocEquiv fun _ : Fin (h + 1) => Fin 2).sum_comp, Fintype.sum_prod_type_right,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fin.sum_univ_two]
    change _ = r • ((-1 : ℂ) ^ (Steps.coin l i).ones x (Fin.snoc (α := fun _ => Fin 2) w 0) •
          e ((Steps.coin l i).walk x (Fin.snoc (α := fun _ => Fin 2) w 0)) +
        (-1 : ℂ) ^ (Steps.coin l i).ones x (Fin.snoc (α := fun _ => Fin 2) w 1) •
          e ((Steps.coin l i).walk x (Fin.snoc (α := fun _ => Fin 2) w 1)))
    rw [next, next, mulVec_smul, coin_isCoin, ← smul_add, smul_comm r]
    simp

/-- The paths that end at `z`, added with their signs. -/
theorem signed (l : Steps n h) (x z : Str n) :
    ∑ w with l.walk x w = z, (-1 : ℤ) ^ l.ones x w = l.even x z - l.odd x z := by
  have term (w : Fin h → Fin 2) : (-1 : ℤ) ^ l.ones x w =
      (if Even (l.ones x w) then 1 else 0) - if Odd (l.ones x w) then 1 else 0 := by
    rcases Nat.even_or_odd (l.ones x w) with a | a
    · simp [a.neg_one_pow, a, Nat.not_odd_iff_even.2 a]
    · simp [a.neg_one_pow, a, Nat.not_even_iff_odd.2 a]
  simp only [term, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_filter, even, odd]

/-- Part (b), with `(1/√2)^h`. -/
theorem amplitudes (l : Steps n h) (x z : Str n) :
    l.run (e x) z = r ^ h * ((l.even x z - l.odd x z : ℤ) : ℂ) := by
  rw [summands, ← signed, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]

/-- The steps are unitary, so the vector has the length `1`. -/
theorem run_unit (l : Steps n h) (x : Str n) : IsUnitVec (l.run (e x)) := by
  induction l with
  | none => exact (standard_orthonormal x x).trans (ite_eq_left rfl)
  | coin l i ih => exact isometry_unit (coin_unitary i) ih
  | rev l π ih => exact isometry_unit (move_unitary π) ih

theorem r_pow_sq (h : ℕ) : ‖r ^ h‖ ^ 2 = (2 ^ h : ℝ)⁻¹ := by
  have : ‖r‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [r, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, this, inv_pow]

theorem r_pow_rpow (h : ℕ) : r ^ h = (((2 : ℝ) ^ (-(h : ℝ) / 2) : ℝ) : ℂ) := by
  rw [r, ← Complex.ofReal_pow]
  congr 1
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

theorem square (l : Steps n h) (x z : Str n) :
    ‖l.run (e x) z‖ ^ 2 = (2 ^ h : ℝ)⁻¹ * ((l.even x z : ℝ) - l.odd x z) ^ 2 := by
  rw [amplitudes, norm_mul, mul_pow, r_pow_sq, Complex.norm_intCast, sq_abs]
  push_cast
  rfl

/-- Part (c), first half. -/
theorem total (l : Steps n h) (x : Str n) :
    ∑ z, ((l.even x z : ℤ) - l.odd x z) ^ 2 = 2 ^ h := by
  have one : ∑ z, ‖l.run (e x) z‖ ^ 2 = 1 := by
    have : ((∑ z, ‖l.run (e x) z‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← run_unit l x, dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    exact_mod_cast this
  simp only [square, ← Finset.mul_sum] at one
  have := (inv_mul_eq_one₀ (by positivity)).1 one
  exact_mod_cast this.symm

/-- The probability that the outcome lies in `Z`. -/
theorem in_set (l : Steps n h) (x : Str n) (Z : Finset (Str n)) :
    mean (ketbra (l.run (e x))) (∑ z ∈ Z, ketbra (e z)) =
      (((2 ^ h)⁻¹ * ∑ z ∈ Z, ((l.even x z : ℝ) - l.odd x z) ^ 2 : ℝ) : ℂ) := by
  rw [mean, Finset.mul_sum, trace_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← square]
  exact prob_coord _ z

/-- ana.quantum.paths.proof. -/
theorem paths (_hn : 1 ≤ n) (l : Steps n h) (x : Str n) :
    -- the operators of the two kinds of steps
    (∀ i : Fin n, IsCoin i (coin i) ∧ (coin i)ᴴ * coin i = 1) ∧
    (∀ π : Equiv.Perm (Str n), (∀ y, move π *ᵥ e y = e (π y)) ∧ (move π)ᴴ * move π = 1) ∧
    -- (a)
    Set.ncard (Set.range (l.places x)) = 2 ^ h ∧ Function.Injective (l.places x) ∧
    ∑ z, (l.even x z + l.odd x z) = 2 ^ h ∧
    -- (b)
    l.run (e x) = (((2 : ℝ) ^ (-(h : ℝ) / 2) : ℝ) : ℂ) •
      ∑ z, ((l.even x z - l.odd x z : ℤ) : ℂ) • e z ∧
    -- (c)
    ∑ z, ((l.even x z : ℤ) - l.odd x z) ^ 2 = 2 ^ h ∧
    IsState (ketbra (l.run (e x))) ∧
    ∀ Z : Finset (Str n), mean (ketbra (l.run (e x))) (∑ z ∈ Z, ketbra (e z)) =
      (((2 ^ h)⁻¹ * ∑ z ∈ Z, ((l.even x z : ℝ) - l.odd x z) ^ 2 : ℝ) : ℂ) := by
  refine ⟨fun i => ⟨coin_isCoin i, coin_unitary i⟩, fun π => ⟨move_basis π, move_unitary π⟩, ?_,
    places_injective l x, count l x, ?_, total l x, ketbra_state (run_unit l x), in_set l x⟩
  · rw [Set.ncard_range_of_injective (places_injective l x)]
    simp
  · ext z
    rw [amplitudes, r_pow_rpow]
    simp [Finset.sum_apply, Pi.single_apply]

end Arche.Lessons.Next.N13QuantumB.Paths
