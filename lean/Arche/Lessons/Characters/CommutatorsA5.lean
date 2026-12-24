import Mathlib
import Arche.Lessons.Characters.Commutators

noncomputable section
namespace Arche.Lessons.Characters.CommutatorsA5
open Representation Finset Module
open scoped Classical
open Commutators (word pairs commutators)

variable {G : Type*} [Group G] [Fintype G]

variable {W : (ConjClasses G) → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)] (R : ∀ i, Representation ℂ G (W i))
  [∀ i, IsIrreducible (R i)]
  (sep : ∀ i j, Nonempty (Representation.Equiv (R i) (R j)) → i = j)

def table (p : ℂ) : Fin 5 → Fin 5 → ℂ :=
  ![![1,1,1,1,1], ![3,-1,0,p,1-p], ![3,-1,0,1-p,p], ![4,0,1,-1,-1], ![5,1,-1,0,0]]

def answer : Fin 5 → ℕ := ![300,32,63,65,65]
def sizes : Fin 5 → ℕ := ![1,15,20,12,12]

lemma columns (p : ℂ) (j : Fin 5) :
    60 * ∑ i, table p i j / table p i 0 = (answer j : ℂ) := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,table,answer] <;> ring

include sep in
/-- x.grp.chars.commutators-a5.solution. Apply Frobenius to the five supplied columns. -/
theorem fiveCounts (order : Nat.card G = 60) (rows : Fin 5 ≃ ConjClasses G)
    (col : G → Fin 5) (idcol : col 1 = 0) (p : ℂ)
    (data : ∀ i g, (R (rows i)).character g = table p i (col g)) :
    (∀ g, (pairs g).card = answer (col g) ∧ ∃ x y : G, x*y*x⁻¹*y⁻¹ = g) ∧
    ∑ j, sizes j * answer j = Nat.card G ^ 2 := by
  constructor
  · intro g
    have h := (commutators R sep g).1
    rw [order, ← Equiv.sum_comp rows] at h
    simp only [data,idcol,Nat.cast_ofNat,columns] at h
    have n : (pairs g).card = answer (col g) := by exact_mod_cast h
    refine ⟨n,?_⟩
    have pos : 0 < (pairs g).card := by
      rw [n]; generalize col g = j; fin_cases j <;> decide
    obtain ⟨⟨x,y⟩,hp⟩ := card_pos.mp pos
    exact ⟨x,y,by simpa [word,mul_assoc] using (mem_filter.mp hp).2⟩
  · rw [order]; decide
