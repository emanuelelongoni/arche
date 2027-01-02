import Arche.Lessons.CertFour.PermSign.AdjacentLength
import Arche.Lessons.Astra.LinearBorelAndBruhat1.Common


namespace Arche.Lessons.Astra.LinearBorelAndBruhat1.Shared

open Matrix Equiv Arche.Lessons.CertFour.LinEuclidean.Monomial
open Arche.Lessons.CertFour.PermSign.Shared Arche.Lessons.CertFour.PermSign.AdjacentLength
variable {n : ℕ} {F : Type*} [Field F]

lemma left (w : Perm (Fin n)) (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (pm (F := F) w * M) (w i) j = M i j := by simp [Matrix.mul_apply, pm]

lemma right (w : Perm (Fin n)) (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (M * pm (F := F) w) i j = M i (w j) := by simp [Matrix.mul_apply, pm]

lemma entry (w : Perm (Fin n)) (M : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (pm (F := F) w * M * pm (F := F) w⁻¹) (w i) (w j) = M i j := by rw [right, left]; simp

lemma inv_inverse (w : Perm (Fin n)) : inv w⁻¹ = inv w := by
  apply Finset.card_nbij' (fun p => (w⁻¹ p.2, w⁻¹ p.1)) (fun p => (w p.2, w p.1))
  · intro p h; simpa [mem_inversions, and_comm] using h
  · intro p h; simpa [mem_inversions, and_comm] using h
  · intro p _; simp
  · intro p _; simp

lemma step (w : Perm (Fin n)) {i j : Fin n} (e : j.val = i.val + 1) :
    (w⁻¹ i < w⁻¹ j → inv (swap i j * w) = inv w + 1) ∧
    (w⁻¹ j < w⁻¹ i → inv (swap i j * w) + 1 = inv w) := by
  rw [← inv_inverse (swap i j * w), _root_.mul_inv_rev, swap_inv, ← inv_inverse w]
  exact inv_mul_adjacent w⁻¹ e

lemma conjE (w : Perm (Fin n)) (a b : Fin n) (c : F) :
    pm (F := F) w * transvection a b c * pm (F := F) w⁻¹ = transvection (w a) (w b) c := by
  ext i j
  obtain ⟨i,rfl⟩ := w.surjective i
  obtain ⟨j,rfl⟩ := w.surjective j
  rw [entry]
  simp [transvection, Matrix.one_apply, Matrix.single_apply]

theorem certificate (F : Type*) [Field F] (w v : Perm (Fin n)) :
    Function.Injective (P (F := F) (n := n)) ∧ P (F := F) w * P v = P (w*v) ∧
    P (F := F) (1 : Perm (Fin n)) = 1 ∧ (P (F := F) w)⁻¹ = P w⁻¹ ∧
    (∀ M : Matrix (Fin n) (Fin n) F, ∀ a b, (pm (F := F) w * M * pm (F := F) w⁻¹) (w a) (w b) = M a b) ∧
    (∀ a b (c : F), pm (F := F) w * transvection a b c * pm (F := F) w⁻¹ = transvection (w a) (w b) c) ∧
    (∀ t : Fin n → F, pm (F := F) w * diagonal t * pm (F := F) w⁻¹ = diagonal (t ∘ ⇑(w⁻¹))) ∧
    inv w⁻¹ = inv w ∧
    (∀ i j : Fin n, j.val = i.val + 1 →
      (w⁻¹ i < w⁻¹ j → inv (swap i j * w) = inv w + 1) ∧
      (w⁻¹ j < w⁻¹ i → inv (swap i j * w) + 1 = inv w)) ∧
    (w ≠ 1 → ∃ i j : Fin n, j.val = i.val + 1 ∧ w⁻¹ j < w⁻¹ i) := by
  refine ⟨P_injective, (map_mul _ _ _).symm, map_one _, rfl, entry w, conjE w, ?_,
    inv_inverse w, fun _ _ e => step w e, fun h => exists_descent (inv_ne_one.mpr h)⟩
  intro t
  ext i j
  obtain ⟨i,rfl⟩ := w.surjective i
  obtain ⟨j,rfl⟩ := w.surjective j
  rw [entry]
  simp [diagonal_apply]

end Arche.Lessons.Astra.LinearBorelAndBruhat1.Shared
