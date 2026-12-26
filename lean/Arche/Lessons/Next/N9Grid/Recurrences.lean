import Arche.Lessons.Next.N9Grid.SequencesFunctions

/-!
# A determinant that changes with the field

Certificate for `x.mod.grid.recurrences.solution`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Grid.Recurrences

open Polynomial Module Constants Divisible SequencesFunctions Matrix

variable (K : Type*) [Field K]

/-- The pairs with `x (j+2) = x (j+1) + y j` and `y (j+2) = x j + y (j+1)`. -/
def pairsA : Submodule K ((ℕ → K) × (ℕ → K)) where
  carrier := {p | ∀ j, p.1 (j + 2) = p.1 (j + 1) + p.2 j ∧ p.2 (j + 2) = p.1 j + p.2 (j + 1)}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, (hp j).1, (hp j).2, (hq j).1, (hq j).2]
    constructor <;> ring
  smul_mem' := by
    intro c p hp j
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, (hp j).1, (hp j).2, smul_add, and_self]

/-- The pairs with `x (j+1) + y (j+1) = x j` and `x (j+1) + y (j+1) = y j`. -/
def pairsB : Submodule K ((ℕ → K) × (ℕ → K)) where
  carrier := {p | ∀ j, p.1 (j + 1) + p.2 (j + 1) = p.1 j ∧ p.1 (j + 1) + p.2 (j + 1) = p.2 j}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [← (hp j).1, ← (hq j).1]
    refine ⟨by ring, ?_⟩
    rw [← (hp j).2, ← (hq j).2]
    ring
  smul_mem' := by
    intro c p hp j
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, ← smul_add]
    exact ⟨congrArg _ (hp j).1, congrArg _ (hp j).2⟩

def matrixA : Matrix (Fin 2) (Fin 2) K[X] := !![X ^ 2 - X, -1; -1, X ^ 2 - X]
def matrixB : Matrix (Fin 2) (Fin 2) K[X] := !![X - 1, X; X, X - 1]
def matrixC : Matrix (Fin 2) (Fin 1) K[X] := !![X; X ^ 2]

theorem detA : (matrixA K).det = (X ^ 2 - X) ^ 2 - 1 := by
  rw [matrixA, det_fin_two_of]
  ring

theorem degreeA : (matrixA K).det.natDegree = 4 := by
  rw [detA]
  compute_degree!

theorem detB : (matrixB K).det = 1 - 2 * X := by
  rw [matrixB, det_fin_two_of]
  ring

/-- The matrix of (a) gives the system of (a). -/
theorem systemA (x y : ℕ → K) : (x, y) ∈ pairsA K ↔
    ∀ i, aeval (shift K) (matrixA K i 0) x + aeval (shift K) (matrixA K i 1) y = 0 := by
  rw [Fin.forall_fin_two, funext_iff, funext_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  simp only [matrixA, of_apply, cons_val_zero, cons_val_one, map_sub, map_pow, map_neg, map_one, aeval_X,
    Pi.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, one_apply_eq_self, Pi.sub_apply,
    Pi.neg_apply, shift_pow, shift_apply, Pi.zero_apply]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · rw [h]; ring
  · linear_combination h
  · rw [h]; ring
  · linear_combination h

theorem systemB (x y : ℕ → K) : (x, y) ∈ pairsB K ↔
    ∀ i, aeval (shift K) (matrixB K i 0) x + aeval (shift K) (matrixB K i 1) y = 0 := by
  rw [Fin.forall_fin_two, funext_iff, funext_iff, ← forall_and]
  refine forall_congr' fun j => ?_
  simp only [matrixB, of_apply, cons_val_zero, cons_val_one, map_sub, map_one, aeval_X,
    Pi.add_apply, LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply, shift_apply, Pi.zero_apply]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩ <;> linear_combination h

/-- Step 1. The solutions of (a) form a space of dimension `4`, over every field. -/
theorem countA : Module.rank K (pairsA K) = 4 := by
  rw [(pairsEquiv _ _ _ (systemA K)).rank_eq,
    (constants (sequences K).count).2.1 2 (matrixA K) fun h => ?_, degreeA]
  · rfl
  · have := degreeA K
    rw [h, natDegree_zero] at this
    omega

/-- Step 1. The terms `x 0, x 1, y 0, y 1` can be chosen, and determine the solution. -/
theorem chooseA (v : Fin 4 → K) :
    ∃! p, p ∈ pairsA K ∧ p.1 0 = v 0 ∧ p.1 1 = v 1 ∧ p.2 0 = v 2 ∧ p.2 1 = v 3 := by
  let start : pairsA K →ₗ[K] (Fin 4 → K) :=
    { toFun := fun p => ![p.1.1 0, p.1.1 1, p.1.2 0, p.1.2 1]
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun c p => by ext i; fin_cases i <;> rfl }
  have inj : Function.Injective start := by
    refine (injective_iff_map_eq_zero start).2 fun p hp => ?_
    have h (j : ℕ) : (p.1.1 j = 0 ∧ p.1.1 (j + 1) = 0) ∧ p.1.2 j = 0 ∧ p.1.2 (j + 1) = 0 := by
      induction j with
      | zero => exact ⟨⟨congrFun hp 0, congrFun hp 1⟩, congrFun hp 2, congrFun hp 3⟩
      | succ j ih =>
        obtain ⟨⟨a, b⟩, c, d⟩ := ih
        exact ⟨⟨b, by rw [(p.2 j).1, b, c, add_zero]⟩, d, by rw [(p.2 j).2, a, d, add_zero]⟩
    exact Subtype.ext (Prod.ext (funext fun j => (h j).1.1) (funext fun j => (h j).2.1))
  have fin : Module.Finite K (pairsA K) := Module.finite_of_rank_eq_nat (n := 4) (countA K)
  have surj : Function.Surjective start := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 inj
    rw [finrank_fin_fun, finrank, countA]
    exact Cardinal.toNat_natCast 4
  obtain ⟨p, hp⟩ := surj v
  refine ⟨p.1, ⟨p.2, congrFun hp 0, congrFun hp 1, congrFun hp 2, congrFun hp 3⟩, ?_⟩
  rintro q ⟨hq, h₀, h₁, h₂, h₃⟩
  refine congrArg Subtype.val (inj (a₁ := ⟨q, hq⟩) (hp.symm ▸ ?_))
  funext i
  fin_cases i
  exacts [h₀, h₁, h₂, h₃]

/-- The answer to (a). -/
theorem sixteen : Nat.card (pairsA (ZMod 2)) = 16 := by
  have fin : Module.Finite (ZMod 2) (pairsA (ZMod 2)) :=
    Module.finite_of_rank_eq_nat (n := 4) (countA _)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank, countA, Nat.card_zmod,
    show Cardinal.toNat 4 = 4 from Cardinal.toNat_natCast 4]
  norm_num

theorem countB (h : (matrixB K).det ≠ 0) :
    Module.rank K (pairsB K) = (matrixB K).det.natDegree := by
  rw [(pairsEquiv _ _ _ (systemB K)).rank_eq, (constants (sequences K).count).2.1 2 (matrixB K) h]

/-- Step 2. Over `ℚ` the determinant has degree `1`. -/
theorem rationalB : Module.rank ℚ (pairsB ℚ) = 1 := by
  have deg : (matrixB ℚ).det.natDegree = 1 := by
    rw [detB]
    compute_degree!
  rw [countB ℚ fun h => ?_, deg, Nat.cast_one]
  rw [h, natDegree_zero] at deg
  omega

/-- Step 2. The solutions are `x = y` with `2 x (j+1) = x j`, over every field. -/
theorem solutionsB (x y : ℕ → K) : (x, y) ∈ pairsB K ↔ x = y ∧ ∀ j, 2 * x (j + 1) = x j := by
  constructor
  · intro h
    have e : x = y := funext fun j => (h j).1.symm.trans (h j).2
    subst e
    exact ⟨rfl, fun j => (two_mul _).trans (h j).1⟩
  · rintro ⟨rfl, h⟩ j
    exact ⟨(two_mul _).symm.trans (h j), (two_mul _).symm.trans (h j)⟩

theorem detB_two [CharP K 2] : (matrixB K).det = 1 := by
  rw [detB, show (2 : K[X]) = 0 from CharP.cast_eq_zero K[X] 2, zero_mul, sub_zero]

/-- Step 2. In characteristic `2` the determinant is `1`, and only the zero sequences are left. -/
theorem zeroB [CharP K 2] : pairsB K = ⊥ := by
  rw [← Submodule.rank_eq_zero, countB K (by rw [detB_two]; exact one_ne_zero), detB_two, natDegree_one,
    Nat.cast_zero]

/-- Step 3. The rows that kill the column `(t, t ^ 2)` are the multiples of `(t, -1)`. -/
theorem rowsC (u : Fin 2 → K[X]) : u ᵥ* matrixC K = 0 ↔ ∃ q : K[X], u = q • ![X, -1] := by
  have e : u ᵥ* matrixC K = 0 ↔ u 0 * X + u 1 * X ^ 2 = 0 := by
    rw [funext_iff, Fin.forall_fin_one]
    simp [matrixC, vecMul, dotProduct, Fin.sum_univ_two]
  rw [e]
  constructor
  · intro h
    refine ⟨-u 1, funext fun i => ?_⟩
    have h0 : u 0 = -u 1 * X := by
      refine mul_right_cancel₀ (X_ne_zero : (X : K[X]) ≠ 0) ?_
      linear_combination h
    fin_cases i
    · simpa using h0
    · simp
  · rintro ⟨q, rfl⟩
    simp
    ring

/-- Step 3. By `mod.grid.divisible` the condition is `S f - g = 0`. -/
theorem conditionC (f g : ℕ → K) :
    (∃ x : ℕ → K, ∀ j, x (j + 1) = f j ∧ x (j + 2) = g j) ↔ shift K f - g = 0 := by
  let o := AEval'.of (shift K)
  have left : (∃ x : ℕ → K, ∀ j, x (j + 1) = f j ∧ x (j + 2) = g j) ↔
      ∃ y : Fin 1 → AEval' (shift K), act (matrixC K) y = ![o f, o g] := by
    have key (x : ℕ → K) : (∀ j, x (j + 1) = f j ∧ x (j + 2) = g j) ↔
        act (matrixC K) (fun _ : Fin 1 => o x) = ![o f, o g] := by
      rw [funext_iff, Fin.forall_fin_two, forall_and]
      simp only [o, act_of (shift K) (matrixC K) (fun _ => x), Fin.sum_univ_one]
      refine and_congr ?_ ?_
      · refine Iff.trans ?_ (AEval'.of (shift K)).injective.eq_iff.symm
        rw [funext_iff]
        simp [matrixC, shift_apply]
      · refine Iff.trans ?_ (AEval'.of (shift K)).injective.eq_iff.symm
        rw [funext_iff]
        simp [matrixC, shift_pow]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨_, (key x).1 hx⟩
    · rintro ⟨y, hy⟩
      refine ⟨o.symm (y 0), (key _).2 ?_⟩
      rw [← hy]
      congr 1
      funext i
      rw [LinearEquiv.apply_symm_apply, Subsingleton.elim i 0]
  have row (q : K[X]) : ∑ i, (q • ![X, -1] : Fin 2 → K[X]) i • (![o f, o g] : Fin 2 → AEval' (shift K)) i
      = q • o (shift K f - g) := by
    have hX : (X : K[X]) • o f = o (shift K f) := by simp only [o, poly_smul, aeval_X]
    simp only [Fin.sum_univ_two, Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul, mul_smul, hX,
      neg_smul, one_smul, smul_neg, sub_eq_add_neg, map_add, map_neg, smul_add]
  rw [left, Divisible.divisible (sequences K).divisible]
  constructor
  · intro h
    have := h ((1 : K[X]) • ![X, -1]) ((rowsC K _).2 ⟨1, rfl⟩)
    rw [row, one_smul] at this
    exact o.map_eq_zero_iff.1 this
  · intro h u hu
    obtain ⟨q, rfl⟩ := (rowsC K u).1 hu
    rw [row, h, map_zero, smul_zero]

/-- `x.mod.grid.recurrences.solution`.
(a) Over the field with two elements there are `16` pairs. The determinant has degree `4`, and over
every field the solutions form a space of dimension `4` in which `x 0, x 1, y 0, y 1` can be chosen.
(b) The determinant is `1 - 2 t`. Over `ℚ` the dimension is `1`; the solutions are `x = y` with
`2 x (j+1) = x j`; over the field with two elements the determinant is `1` and only the pair of zero
sequences is left.
(c) There is a solution exactly if `f (j+1) = g j` for all `j`. The rows that kill the matrix are the
multiples of `(t, -1)`, and if the condition holds, `x (j+1) = f j` with any `x 0` is a solution. -/
theorem recurrences :
    (Nat.card (pairsA (ZMod 2)) = 16 ∧
      ∀ (K : Type*) [Field K], (matrixA K).det = (X ^ 2 - X) ^ 2 - 1 ∧ (matrixA K).det.natDegree = 4 ∧
        Module.rank K (pairsA K) = 4 ∧
        ∀ v : Fin 4 → K,
          ∃! p, p ∈ pairsA K ∧ p.1 0 = v 0 ∧ p.1 1 = v 1 ∧ p.2 0 = v 2 ∧ p.2 1 = v 3) ∧
    (Module.rank ℚ (pairsB ℚ) = 1 ∧ (matrixB (ZMod 2)).det = 1 ∧
      (∀ p, p ∈ pairsB (ZMod 2) ↔ p = (0, 0)) ∧
      ∀ (K : Type*) [Field K], (matrixB K).det = 1 - 2 * X ∧
        ∀ x y : ℕ → K, (x, y) ∈ pairsB K ↔ x = y ∧ ∀ j, 2 * x (j + 1) = x j) ∧
    (∀ (K : Type*) [Field K],
      (∀ u : Fin 2 → K[X], u ᵥ* matrixC K = 0 ↔ ∃ q : K[X], u = q • ![X, -1]) ∧
      ∀ f g : ℕ → K,
        ((∃ x : ℕ → K, ∀ j, x (j + 1) = f j ∧ x (j + 2) = g j) ↔ ∀ j, f (j + 1) = g j) ∧
        ((∀ j, f (j + 1) = g j) → ∀ a : K, ∃ x : ℕ → K, x 0 = a ∧
          ∀ j, x (j + 1) = f j ∧ x (j + 2) = g j)) := by
  refine ⟨⟨sixteen, fun K _ => ⟨detA K, degreeA K, countA K, chooseA K⟩⟩,
    ⟨rationalB, detB_two _, fun p => ?_, fun K _ => ⟨detB K, solutionsB K⟩⟩,
    fun K _ => ⟨rowsC K, fun f g => ⟨?_, fun h a => ?_⟩⟩⟩
  · rw [zeroB, Submodule.mem_bot]
    rfl
  · rw [conditionC, sub_eq_zero, funext_iff]
    rfl
  · exact ⟨fun n => Nat.casesOn n a f, rfl, fun j => ⟨rfl, h j⟩⟩

end Arche.Lessons.Next.N9Grid.Recurrences
