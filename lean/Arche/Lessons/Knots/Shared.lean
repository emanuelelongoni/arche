import TauCeti.KnotTheory.PDCode.VertexResolution
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
import Mathlib.Tactic.LinearCombination

/-!
# State sums of planar diagram codes: common tools

A diagram is given by its PD code (`TauCeti.PDCode`): the half-edges at each crossing in
counterclockwise order, joined in pairs, and the number of circles without crossings.
`stateLoopCount s` is the number `|s|` of closed curves of the state `s`, and
`kauffmanBracket` is the state sum. The file relates the smoothings and the weights to the words of
the atom `top.knots.bracket`, and has the one identity on which the second and third move rest.
-/

namespace Arche.Lessons.Knots.Shared
open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb Equiv Equiv.Perm

variable {n : ℕ} {R : Type*} [CommRing R]

/-! ### The smoothings are those of the atom -/

/-- The corner `j` of a crossing is the region between the slots `j` and `j + 1`. If the upper
strand is turned counterclockwise until it lies on the lower one, it sweeps the corners that begin
at a slot of the upper strand. The `A`-smoothing cuts off with its two arcs exactly the corners that
are not swept, so it joins the two regions of the swept pair. -/
theorem A_smoothing (D : PDCode n) (s : Fin n → Bool) (i : Fin n) (hs : s i = true)
    (j : Fin 4) :
    slotSmoothing (D.smoothingChoice s i) j = j + 1 ↔ D.isOver i j = false := by
  rw [smoothingChoice_of_true D hs, isOver_def]
  generalize D.overPair i = o
  revert j
  cases o <;> simp only [slotSmoothing_true, slotSmoothing_false] <;> decide

/-- The `B`-smoothing cuts off the corners that are swept, and joins the other two. -/
theorem B_smoothing (D : PDCode n) (s : Fin n → Bool) (i : Fin n) (hs : s i = false)
    (j : Fin 4) :
    slotSmoothing (D.smoothingChoice s i) j = j + 1 ↔ D.isOver i j = true := by
  rw [smoothingChoice_of_false D hs, isOver_def]
  generalize D.overPair i = o
  revert j
  cases o <;> simp only [Bool.not_true, Bool.not_false, slotSmoothing_true, slotSmoothing_false] <;> decide

/-- The weight of a state is `A ^ (a(s) - b(s))`. -/
theorem weight_eq (s : Fin n → Bool) (a : Rˣ) :
    stateWeight s a = a ^ (((Finset.univ.filter fun i => s i = true).card : ℤ) -
      (Finset.univ.filter fun i => s i = false).card) := by
  have h : ∀ i, (bif s i then a else a⁻¹) =
      (if s i = true then a else 1) * (if s i = false then a⁻¹ else 1) := fun i => by
    cases s i <;> simp
  rw [stateWeight_def, Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib,
    Finset.prod_ite, Finset.prod_ite]
  simp [zpow_sub]

/-- The state sum in the form of the atom. -/
theorem bracket_eq (D : PDCode n) (a : Rˣ) :
    D.kauffmanBracket a = ∑ s : Fin n → Bool,
      ((a ^ (((Finset.univ.filter fun i => s i = true).card : ℤ) -
        (Finset.univ.filter fun i => s i = false).card) : Rˣ) : R) *
        (-(a : R) ^ 2 - ((a⁻¹ : Rˣ) : R) ^ 2) ^ (D.stateLoopCount s - 1) := by
  rw [kauffmanBracket_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [weight_eq, jonesDelta_def]
  congr 2
  ring

/-! ### Sums over the states -/

/-- The weight of a single choice: `A` for `true`, `A⁻¹` for `false`. -/
def wt (a : Rˣ) (x : Bool) : R := if x then (a : R) else ((a⁻¹ : Rˣ) : R)

@[simp] theorem wt_true (a : Rˣ) : wt a true = (a : R) := rfl
@[simp] theorem wt_false (a : Rˣ) : wt a false = ((a⁻¹ : Rˣ) : R) := rfl

theorem weight_prod (s : Fin n → Bool) (a : Rˣ) : (stateWeight s a : R) = ∏ i, wt a (s i) := by
  rw [stateWeight_def, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases s i <;> rfl

theorem weight_snoc (s : Fin n → Bool) (x : Bool) (a : Rˣ) :
    (stateWeight (Fin.snoc (α := fun _ => Bool) s x) a : R) = wt a x * stateWeight s a := by
  simp only [weight_prod, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_comm]

/-- Expand the last crossing. -/
theorem sum_snoc (F : (Fin (n + 1) → Bool) → R) :
    ∑ s, F s = ∑ s : Fin n → Bool, (F (Fin.snoc (α := fun _ => Bool) s true) +
      F (Fin.snoc (α := fun _ => Bool) s false)) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

/-! ### The value of the circle is forced -/

/-- The four states of two crossings that lie over each other: the picture `P` once with the factor
`A * A⁻¹`, and the picture `Q` with the factors `A ^ 2`, `A⁻¹ ^ 2` and `δ`. Only `P` is left. -/
theorem four_states (a : Rˣ) (P Q : R) :
    (a : R) * (a⁻¹ : Rˣ) * P + (a : R) * (a⁻¹ : Rˣ) * (jonesDelta a * Q) + (a : R) * a * Q +
      ((a⁻¹ : Rˣ) : R) * (a⁻¹ : Rˣ) * Q = P := by
  rw [a.mul_inv, jonesDelta_def]
  ring

/-- `A * δ + A⁻¹ = - A ^ 3`. -/
theorem loop_pos (a : Rˣ) :
    (a : R) * jonesDelta a + ((a⁻¹ : Rˣ) : R) = ((-a ^ 3 : Rˣ) : R) := by
  rw [jonesDelta_def, Units.val_neg, Units.val_pow_eq_pow_val]
  linear_combination (-((a⁻¹ : Rˣ) : R)) * a.mul_inv

/-- `A⁻¹ * δ + A = - A⁻¹ ^ 3`. -/
theorem loop_neg (a : Rˣ) :
    ((a⁻¹ : Rˣ) : R) * jonesDelta a + (a : R) = (((-a ^ 3)⁻¹ : Rˣ) : R) := by
  have h : ((-a ^ 3)⁻¹ : Rˣ) = -(a⁻¹) ^ 3 := by rw [inv_neg, inv_pow]
  rw [jonesDelta_def, h, Units.val_neg, Units.val_pow_eq_pow_val]
  linear_combination (-(a : R)) * a.mul_inv

/-! ### Forgetting a point of a closed curve -/

/-- Take the point `p` out of its orbit. -/
theorem orbitCount_forget {β : Type*} [Finite β] [DecidableEq β] (σ : Perm β) (p : β) :
    orbitCount (swap p (σ p) * σ) = orbitCount σ + if σ p = p then 0 else 1 := by
  split_ifs with h
  · rw [h, swap_self]; rfl
  · exact orbitCount_swap_mul_of_sameCycle (Ne.symm h) ⟨1, by simp⟩

end Arche.Lessons.Knots.Shared
