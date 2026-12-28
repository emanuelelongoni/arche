import Mathlib

namespace Arche.Lessons.Astra.ClaimsCatBidualDual1.Binary
open scoped symmDiff
open Module

-- Index i represents the element numbered i+1 in the question.
abbrev Sets := Finset (Fin 3)
abbrev Vectors := Fin 3 → ZMod 2

def bits (s : Sets) : Vectors := fun i => if i ∈ s then 1 else 0

def Functional (f : Sets → ZMod 2) : Prop :=
  ∃ L : Dual (ZMod 2) Vectors, ∀ s, L (bits s) = f s

lemma encode : Function.Bijective bits := by
  constructor
  · intro s t h
    ext i
    have hi := congrFun h i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [bits]
  · intro v
    refine ⟨Finset.univ.filter fun i => v i = 1,?_⟩
    funext i
    have h : ∀ x : ZMod 2, (if x = 1 then 1 else 0 : ZMod 2) = x := by decide
    simpa [bits] using h (v i)

lemma add (s t : Sets) : bits (s ∆ t) = bits s + bits t := by
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [bits,Finset.mem_symmDiff,hs,ht]; decide

private lemma counter {f : Sets → ZMod 2} (hf : f {0,1} ≠ f {0} + f {1}) : ¬ Functional f := by
  rintro ⟨L,hL⟩
  apply hf
  rw [← hL,← hL,← hL,show ({0,1} : Sets) = {0} ∆ {1} by decide,add,map_add]

theorem subsets :
    Function.Bijective bits ∧ (∀ s t, bits (s ∆ t) = bits s + bits t) ∧
    Functional (fun s => if 0 ∈ s then 1 else 0) ∧
    Functional (fun s => if Odd s.card then 1 else 0) ∧
    ¬ Functional (fun s => if s ≠ ∅ then 1 else 0) ∧
    ¬ Functional (fun s => if 0 ∈ s ∧ 1 ∈ s then 1 else 0) := by
  refine ⟨encode,add,⟨LinearMap.proj 0,fun _ => rfl⟩,?_,counter (by decide),counter (by decide)⟩
  refine ⟨∑ i : Fin 3, LinearMap.proj i,fun s => ?_⟩
  rw [LinearMap.sum_apply]
  exact (show ∀ t : Sets, ∑ i : Fin 3, bits t i = if Odd t.card then 1 else 0 by decide) s

theorem count_functionals {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (h : finrank (ZMod 2) V = 3) {v : V} (hv : v ≠ 0) :
    Nat.card (Dual (ZMod 2) V) = 8 ∧ Nat.card {f : Dual (ZMod 2) V // f v = 0} = 4 := by
  have : Module.Finite (ZMod 2) V := Module.finite_of_finrank_pos (by omega)
  let W := Submodule.span (ZMod 2) ({v} : Set V)
  have r : finrank (ZMod 2) W.dualAnnihilator = 2 := by
    have e := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    have eq : finrank (ZMod 2) W = 1 := finrank_span_singleton hv
    omega
  constructor
  · rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Subspace.dual_finrank_eq,h,Nat.card_zmod]; decide
  · have e : {f : Dual (ZMod 2) V | f v = 0} = (W.dualAnnihilator : Set (Dual (ZMod 2) V)) := by
      simp [W,Submodule.coe_dualAnnihilator_span]
    change Nat.card ↥{f : Dual (ZMod 2) V | f v = 0} = 4
    rw [e]
    change Nat.card W.dualAnnihilator = 4
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),r,Nat.card_zmod]; decide

end Arche.Lessons.Astra.ClaimsCatBidualDual1.Binary
