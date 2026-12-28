import Arche.Lessons.Next.N2Letters.Nails
namespace Arche.Lessons.Astra.GrpLettersBoxesAndNails2.Bundles
noncomputable section
open Arche.Lessons.Next.N2Letters.Nails (commutator)
open Finset
abbrev Word (n : ℕ) := List (Fin n × Bool)
variable {n : ℕ}

def remove (A : Finset (Fin n)) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (fun i => if i ∈ A then 1 else FreeGroup.of i)

def strike (A : Finset (Fin n)) (w : Word n) := w.filter fun t => t.1 ∉ A

lemma fall (A : Finset (Fin n)) (w : Word n) :
    remove A (FreeGroup.mk w) = 1 ↔ FreeGroup.reduce (strike A w) = [] := by
  have e : remove A (FreeGroup.mk w) = FreeGroup.mk (strike A w) := by
    induction w with
    | nil => exact map_one _
    | cons t w ih =>
      obtain ⟨i,b⟩ := t
      change remove A (FreeGroup.mk [(i,b)] * FreeGroup.mk w) = _
      rw [map_mul,ih]
      cases b <;> by_cases h : i ∈ A <;>
        simp [remove, strike, h, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of,
          FreeGroup.lift_apply_of] <;> rfl
  rw [e, ← FreeGroup.toWord_eq_nil_iff, FreeGroup.toWord_mk]

/-- Indices 0,1 are red and 2,3 blue. -/
def bundle : Word 4 := commutator [(0,true),(1,true)] [(2,true),(3,true)]
def pair (a b : Fin n) : Word n := commutator [(a,true)] [(b,true)]
def pairs : List (Fin 4 × Fin 4) := [(0,2),(0,3),(1,2),(1,3)]
def general : Word 4 := pairs.flatMap fun p => pair p.1 p.2
def triangle : Word 3 := pair 0 1 ++ pair 1 2 ++ pair 2 0
def short : Word 3 :=
  [(0,true),(1,true),(0,false),(2,true),(1,false),(0,true),(2,false),(0,false)]

def rule (A : Finset (Fin 4)) := (0 ∈ A ∧ 1 ∈ A) ∨ (2 ∈ A ∧ 3 ∈ A)
instance (A : Finset (Fin 4)) : Decidable (rule A) := by unfold rule; infer_instance

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

theorem certificate :
    bundle.length = 8 ∧ FreeGroup.reduce bundle = bundle ∧
    (∀ A : Finset (Fin 4),
      (¬rule A ∧ ∀ B : Finset (Fin 4), A ⊂ B → rule B) ↔
        ∃ p ∈ pairs, univ \ A = ({p.1,p.2} : Finset (Fin 4))) ∧
    general.length = 16 ∧ FreeGroup.reduce general = general ∧
    (∀ A : Finset (Fin 4), (remove A (FreeGroup.mk bundle) = 1 ↔ rule A) ∧
      (remove A (FreeGroup.mk general) = 1 ↔ rule A) ∧
      (¬ rule A → FreeGroup.reduce (strike A bundle) = strike A bundle)) ∧
    (∀ A : Finset (Fin 3),
      (A.card < 2 ∧ ∀ B : Finset (Fin 3), A ⊂ B → 2 ≤ B.card) ↔
        univ \ A ∈ ([{0,1},{1,2},{2,0}] : List (Finset (Fin 3)))) ∧
    triangle.length = 12 ∧ FreeGroup.reduce triangle = short ∧ short.length = 8 ∧
    FreeGroup.reduce short = short ∧
    (∀ A : Finset (Fin 3), remove A (FreeGroup.mk short) = 1 ↔ 2 ≤ A.card) := by
  simp only [fall]
  decide +kernel

end
end Arche.Lessons.Astra.GrpLettersBoxesAndNails2.Bundles
