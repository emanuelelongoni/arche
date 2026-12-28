import Mathlib
import Arche.Drills.Items.CubeAndTetrahedron

namespace Arche.Lessons.Astra.ClaimsDevLinTensorsRingsCubeAndTetrahedron1.Cyclic

open Arche.Drills.Items.CubeAndTetrahedron
open scoped TensorProduct

theorem cyclic (m n : ℕ) (hm : 1 ≤ m) (_hn : 1 ≤ n) :
    (∃ e : (ZMod m ⊗[ℤ] ZMod n) ≃ₗ[ℤ] ZMod (m.gcd n),
      ∀ a b : ℤ, e ((a : ZMod m) ⊗ₜ[ℤ] (b : ZMod n)) = (a * b : ℤ)) ∧
    Finite (ZMod m ⊗[ℤ] ZMod n) ∧ Nat.card (ZMod m ⊗[ℤ] ZMod n) = m.gcd n ∧
    (Subsingleton (ZMod m ⊗[ℤ] ZMod n) ↔ m.Coprime n) := by
  have hd : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n hm
  have : Finite (ZMod m ⊗[ℤ] ZMod n) :=
    Nat.finite_of_card_ne_zero ((card_tensor m n).symm ▸ hd.ne')
  refine ⟨?_, inferInstance, card_tensor m n, ?_⟩
  · obtain ⟨s, hs⟩ := exists_mul_mod (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)
    have hb : Function.Bijective s := by
      refine (Nat.bijective_iff_surjective_and_card s).2 ⟨?_, by rw [card_tensor, Nat.card_zmod]⟩
      intro x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨(k : ZMod m) ⊗ₜ[ℤ] ((1 : ℤ) : ZMod n), by simpa only [mul_one] using hs k 1⟩
    exact ⟨LinearEquiv.ofBijective s.toIntLinearMap hb, hs⟩
  · change _ ↔ m.gcd n = 1
    rw [← card_tensor, Nat.card_eq_one_iff_unique]
    exact ⟨fun h => ⟨h, ⟨0⟩⟩, And.left⟩

end Arche.Lessons.Astra.ClaimsDevLinTensorsRingsCubeAndTetrahedron1.Cyclic
