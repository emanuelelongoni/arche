import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Abel
import Mathlib.Data.Int.Basic

namespace Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check09

def linear (a b : ℤ) : ℤ × ℤ →+ ℤ where
  toFun p := a*p.1 - b*p.2
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]; abel

def N : Set (ℤ × ℤ) := Set.range fun k : ℤ => (2*k,k)

theorem certificate :
    (↑(linear 1 1).ker : Set _) ≠ N ∧
    (Function.Surjective (linear 1 2) ∧ (↑(linear 1 2).ker : Set _) = N) ∧
    (↑(linear 2 1).ker : Set _) ≠ N ∧
    (↑(linear 2 4).ker : Set _) = N ∧ ¬ Function.Surjective (linear 2 4) ∧
    Set.range (linear 2 4) = {z | 2 ∣ z} := by
  have m : (2,1) ∈ N := ⟨1, rfl⟩
  refine ⟨fun h => ?_, ⟨fun z => ⟨(z,0), by simp [linear]⟩, ?_⟩, fun h => ?_, ?_, fun h => ?_, ?_⟩
  · rw [← h] at m
    change 1*2 - 1*(1:ℤ) = 0 at m
    omega
  · ext ⟨x,y⟩
    simp [N, linear, Set.mem_range, AddMonoidHom.mem_ker]; omega
  · rw [← h] at m
    change 2*2 - 1*(1:ℤ) = 0 at m
    omega
  · ext ⟨x,y⟩
    simp [N, linear, Set.mem_range, AddMonoidHom.mem_ker]; omega
  · obtain ⟨⟨x,y⟩, e⟩ := h 1
    change 2*x - 4*y = 1 at e
    omega
  · ext z
    constructor
    · rintro ⟨⟨x,y⟩, rfl⟩
      exact ⟨x-2*y, by change 2*x-4*y = 2*(x-2*y); omega⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(k,0), by simp [linear]⟩

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check09
