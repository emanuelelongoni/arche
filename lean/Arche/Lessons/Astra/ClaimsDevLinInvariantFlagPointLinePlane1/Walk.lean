import Arche.Lessons.Astra.ClaimsDevLinInvariantFlagPointLinePlane1.Rotate
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinInvariantFlagPointLinePlane1.Walk
open Matrix
variable {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)

def weight : (k : ℕ) → (Fin (k+1) → Fin n) → Fin n → ℕ
  | 0, w, y => A (w 0) y
  | k+1, w, y => A (w 0) (w 1) * weight k (fun i => w i.succ) y

theorem split (f : (Fin (k+1) → Fin n) → ℕ) :
    ∑ w, f w = ∑ i : Fin n, ∑ v : Fin k → Fin n, f (Fin.cons i v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem paths (k : ℕ) (x y : Fin n) :
    (A^(k+1)) x y = ∑ v : Fin k → Fin n, weight A k (Fin.cons x v) y := by
  induction k generalizing x with
  | zero => simp [weight]
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply,split]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [weight]
    rfl

def Good (w : Fin (k+1) → Fin n) (y : Fin n) : Prop :=
  (∀ i : Fin k, A (w i.castSucc) (w i.succ) = 1) ∧ A (w (Fin.last k)) y = 1

theorem indicator (bits : ∀ i j, A i j = 0 ∨ A i j = 1)
    (k : ℕ) (w : Fin (k+1) → Fin n) (y : Fin n) :
    weight A k w y = 0 ∧ ¬ Good A w y ∨ weight A k w y = 1 ∧ Good A w y := by
  induction k with
  | zero =>
    simp [Good,weight]
    rcases bits (w 0) y with h|h <;> simp [h]
  | succ k ih =>
    have e : Good A w y ↔ A (w 0) (w 1) = 1 ∧ Good A (fun i : Fin (k+1) => w i.succ) y := by
      simp only [Good,Fin.forall_fin_succ,Fin.castSucc_zero,Fin.castSucc_succ,
        Fin.succ_last, and_assoc]
      rfl
    rw [weight,e]
    rcases bits (w 0) (w 1) with h|h
    · simp [h]
    · simpa [h] using ih (fun i => w i.succ)

theorem cycle (w : Fin (k+1) → Fin n) :
    Good A w (w 0) ↔ ∀ i, A (w i) (w (i+1)) = 1 := by
  rw [Fin.forall_fin_succ']
  simp [Good, Fin.coeSucc_eq_succ]

theorem count (bits : ∀ i j, A i j = 0 ∨ A i j = 1) (k : ℕ) (hk : 1 ≤ k) :
    (A^k).trace = Nat.card {w : ZMod k → Fin n // ∀ i, A (w i) (w (i+1)) = 1} := by
  cases k with
  | zero => omega
  | succ k =>
    change (A^(k+1)).trace =
      Nat.card {w : Fin (k+1) → Fin n // ∀ i, A (w i) (w (i+1)) = 1}
    calc
      _ = ∑ w : Fin (k+1) → Fin n, weight A k w (w 0) := by
        rw [split]
        simp only [Matrix.trace,diag_apply,paths,Fin.cons_zero]
      _ = _ := by
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro w _
        rcases indicator A bits k w (w 0) with ⟨e,h⟩|⟨e,h⟩
        · exact e.trans (ite_eq_right (fun u => h ((cycle A w).mpr u))).symm
        · exact e.trans (ite_eq_left ((cycle A w).mp h)).symm

def exampleMatrix : Matrix (Fin 3) (Fin 3) ℕ := !![0,0,1;1,0,1;0,1,0]

theorem certificate (bits : ∀ i j, A i j = 0 ∨ A i j = 1) :
    (∀ k : ℕ, 1 ≤ k →
      (A^k).trace = Nat.card {w : ZMod k → Fin n // ∀ i, A (w i) (w (i+1)) = 1}) ∧
    (∀ p : ℕ, p.Prime → (A^p).trace ≡ A.trace [MOD p]) ∧
    (exampleMatrix^10).trace = 17 := by
  refine ⟨count A bits,?_,?_⟩
  · intro p hp
    have loops : A.trace = Nat.card {x : Fin n // A x x = 1} := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases bits i i with h|h <;> simp [diag_apply,h]
    rw [count A bits p hp.pos,loops]
    exact Rotate.rotate hp A
  · decide +kernel

end Arche.Lessons.Astra.ClaimsDevLinInvariantFlagPointLinePlane1.Walk
