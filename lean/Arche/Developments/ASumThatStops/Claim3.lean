import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.ASumThatStops.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.cancel.paths.a-sum-that-stops`, stated under
"When the powers do not end".
-/

/-- The `3 × 3` matrix over the rationals with all entries `1`. -/
def A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun _ _ => 1

/-- `A² = 3A`. -/
theorem A_sq : A ^ 2 = 3 • A := by
  ext i j
  simp [sq, A, Matrix.mul_apply]

/-- All entries of `A^(k+1)` are `3^k`. -/
theorem A_pow (k : ℕ) : A ^ (k + 1) = (3 : ℕ) ^ k • A := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, smul_mul_assoc, ← sq, A_sq, smul_smul, pow_succ]

/-- The sequence `v 0, …, v k` of points is a path with `k` steps from `i` to `j`, each step along
an arrow. -/
def IsPath {V : Type*} (arrow : V → V → Prop) (k : ℕ) (i j : V) (v : Fin (k + 1) → V) : Prop :=
  v 0 = i ∧ v (Fin.last k) = j ∧ ∀ r : Fin k, arrow (v r.castSucc) (v r.succ)

/-- The claim `m3`. The clock with five hours is `ZMod 5`. The network with all nine arrows on three
points has an arrow from every point to every point, itself included. -/
theorem certificate :
    ((∀ n : ℕ, (2 : ZMod 5) ^ n ≠ 0) ∧ (1 - 2 : ZMod 5) * (1 - 2) = 1) ∧
    (A ^ 2 = 3 • A ∧ (1 - A) * (1 - (1 / 2 : ℚ) • A) = 1 ∧ (1 - (1 / 2 : ℚ) • A) * (1 - A) = 1 ∧
      ∀ k : ℕ, A ^ k ≠ 0) ∧
    (∀ (k : ℕ) (i j : Fin 3),
      (∃ v, IsPath (fun _ _ : Fin 3 => True) k i j v) ↔ ¬ (k = 0 ∧ i ≠ j)) := by
  have key : ∀ x y : Matrix (Fin 3) (Fin 3) ℚ, x = A → y = A * A → y = (3 : ℚ) • x := by
    rintro _ _ rfl rfl
    rw [← sq, A_sq]
    ext i j
    simp
  have hA := key _ _ rfl rfl
  refine ⟨⟨fun n h => ?_, by decide⟩, ⟨A_sq, ?_, ?_, fun k h => ?_⟩, fun k i j => ⟨?_, fun h => ?_⟩⟩
  · have h1 : (2 : ZMod 5) ^ n * 3 ^ n = 1 := by
      rw [← mul_pow, show (2 * 3 : ZMod 5) = 1 by decide, one_pow]
    rw [h, zero_mul] at h1
    exact absurd h1 (by decide)
  · rw [sub_mul, one_mul, mul_sub, mul_one, mul_smul_comm, hA, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, hA, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rcases k with _ | k
    · have := congrFun (congrFun h 0) 0
      simp at this
    · rw [A_pow] at h
      have := congrFun (congrFun h 0) 0
      simp [A] at this
  · rintro ⟨v, h0, h1, -⟩ ⟨rfl, hij⟩
    exact hij (h0.symm.trans h1)
  · rcases k with _ | k
    · have hij : i = j := by simpa using h
      exact ⟨fun _ => i, rfl, hij, fun r => r.elim0⟩
    · refine ⟨Fin.snoc (α := fun _ => Fin 3) (fun _ => i) j, ?_, Fin.snoc_last _ _,
        fun _ => trivial⟩
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]

end Arche.Developments.ASumThatStops.Claim3
