import Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Obstruction
import Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Enlarge

namespace Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Leavitt
noncomputable section
open _root_.Set Function Module
open Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared


variable {m n : ℕ}

theorem ranks (hm : 3 ≤ m) :
    HasSize m n ↔ 1 ≤ n ∧ n ≡ 1 [MOD m-1] :=
  ⟨Obstruction.necessary hm,fun ⟨a,b⟩ => Enlarge.suffices_size hm a b⟩

theorem powers : Nonempty ((R m) ≃ₗ[R m] (Fin n → R m)) ↔ HasSize m n :=
  ⟨fun ⟨e⟩ => ⟨Basis.ofEquivFun e⟩,fun ⟨b⟩ => ⟨b.equivFun⟩⟩

theorem threes :
    (∀ t, HasSize 3 (2*t+1)) ∧ ¬HasSize 3 2 ∧
    Nonempty ((R 3) ≃ₗ[R 3] (Fin 3 → R 3)) ∧
    ¬Nonempty ((R 3) ≃ₗ[R 3] (Fin 2 → R 3)) := by
  have odd (t : ℕ) : HasSize 3 (2*t+1) := Enlarge.all_steps (m := 3) (by decide) t
  have no : ¬HasSize 3 2 := by rw [ranks (by decide)]; decide
  exact ⟨odd,no,powers.mpr (odd 1),fun u => no (powers.mp u)⟩

/-- mod.first.rank-steps.proof. Here `R m` is the unital subring generated
by the insertion and deletion endomorphisms on the countable free module.
The additive functional is witnessed together with its uniform block formula. -/
theorem certificate :
    (∀ m : ℕ, 3 ≤ m →
      (∀ i j : Fin m, P i * S j = if i = j then 1 else 0) ∧
      (∑ i : Fin m, S i * P i) = 1 ∧
      (∃ x y : R m, x*y ≠ y*x) ∧
      (∀ f : R m, ∃ l : List (Word m × Word m), (l.map (fun d => term d.1 d.2)).sum = f) ∧
      (∃ τ : R m →+ K m,
        (∀ f, ∃ L, ∀ N ≥ L, ∀ u ≥ 1, block f N u = τ f) ∧
        (∀ a b : Word m, τ (term a b) = if a = b then 1 else 0) ∧
        (∀ f g, τ (f*g) = τ (g*f)) ∧ τ 1 = 1) ∧
      (∀ n, HasSize m n ↔ 1 ≤ n ∧ n ≡ 1 [MOD m-1]) ∧
      (∀ n, Nonempty ((R m) ≃ₗ[R m] (Fin n → R m)) ↔ 1 ≤ n ∧ n ≡ 1 [MOD m-1])) ∧
    (∀ t, HasSize 3 (2*t+1)) ∧ ¬HasSize 3 2 ∧
    Nonempty ((R 3) ≃ₗ[R 3] (Fin 3 → R 3)) ∧
    ¬Nonempty ((R 3) ≃ₗ[R 3] (Fin 2 → R 3)) := by
  refine ⟨fun m hm => ?_,threes⟩
  exact ⟨Relations.pi_sj,Relations.resolution hm,Obstruction.noncommuting hm,
    Words.representation hm,
    ⟨Trace.τ hm,Trace.stable hm,Trace.value hm,Trace.cyclic hm,Trace.identity hm⟩,
    fun _ => ranks hm,fun _ => powers.trans (ranks hm)⟩
end
end Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Leavitt
