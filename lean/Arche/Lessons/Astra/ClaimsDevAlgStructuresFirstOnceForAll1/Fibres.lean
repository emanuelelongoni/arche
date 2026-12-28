import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAlgStructuresFirstOnceForAll1.Fibres

/-- Grade cutoffs may coincide, and an endpoint grade may be absent. -/
noncomputable def grade (p q : ℝ) (x : Fin 21) : Fin 3 :=
  if (x.val : ℝ) < p then 0 else if (x.val : ℝ) < q then 1 else 2

private theorem exam (p q : ℝ) : Monotone (grade p q) := by
  intro x y h
  have hxy : (x.val : ℝ) ≤ y.val := by exact_mod_cast (show x.val ≤ y.val from h)
  unfold grade
  split_ifs <;> first | decide | linarith

set_option maxHeartbeats 1500000 in
private theorem clock : ∀ a : ZMod 12, let g := Nat.gcd a.val 12
    (∀ y : ZMod 12, (∃ x, a * x = y) ↔ g ∣ y.val) ∧
    (∀ y : ZMod 12, g ∣ y.val → (Finset.univ.filter fun x => a * x = y).card = g) ∧
    (∀ x : ZMod 12, a * x = 0 ↔ 12 / g ∣ x.val) := by
  decide

theorem certificate (k : ℤ) :
    let g := Int.gcd k 12
    (∀ y : ZMod 12, (∃ x : ZMod 12, (k : ZMod 12) * x = y) ↔ g ∣ y.val) ∧
    (∀ y : ZMod 12, g ∣ y.val →
      (Finset.univ.filter fun x => (k : ZMod 12) * x = y).card = g) ∧
    (∀ x : ZMod 12, (k : ZMod 12) * x = 0 ↔ 12 / g ∣ x.val) ∧
    (∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 20 → ∀ x y : Fin 21,
      grade p q (min x y) = min (grade p q x) (grade p q y) ∧
      grade p q (max x y) = max (grade p q x) (grade p q y)) := by
  have hg : Int.gcd k 12 = Nat.gcd (k : ZMod 12).val 12 := by
    rw [← Int.gcd_emod, ← show ((k : ZMod 12).val : ℤ) = k % 12 from ZMod.val_intCast k]
    rfl
  rw [hg]
  obtain ⟨image, count, zero⟩ := clock (k : ZMod 12)
  exact ⟨image, count, zero, fun p q _ _ _ x y =>
    ⟨(exam p q).map_min, (exam p q).map_max⟩⟩

end Arche.Lessons.Astra.ClaimsDevAlgStructuresFirstOnceForAll1.Fibres
