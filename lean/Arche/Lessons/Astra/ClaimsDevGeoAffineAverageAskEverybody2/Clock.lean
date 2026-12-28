import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Clock

def fair (n : ℕ) := ∃ s : ZMod 6, (∑ _ : Fin n, s) = 1

theorem fair_clock :
    (∀ n, fair n ↔ Nat.Coprime n 6) ∧
    (∀ n ∈ [3,4,5,6,7,9], fair n ↔ n = 5 ∨ n = 7) ∧
    (5 * 5 : ZMod 6) = 1 ∧ (7 * 1 : ZMod 6) = 1 ∧
    (∀ y : ZMod 6, (∃ s, 4*s = y) ↔ y = 0 ∨ y = 2 ∨ y = 4) ∧
    (∀ y : ZMod 6, (∃ s, 9*s = y) ↔ y = 0 ∨ y = 3) := by
  have eq (n) : fair n ↔ Nat.Coprime n 6 := by
    simp only [fair,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← isUnit_iff_exists_inv, ZMod.isUnit_iff_coprime]
  refine ⟨eq,?_,by decide,by decide,by decide,by decide⟩
  intro n hn
  rw [eq]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

abbrev T := ZMod 5
abbrev Triple := Fin 3 → T

def fixedByAll : Set Triple :=
  {p | p 0 + p 1 + p 2 = 1 ∧ ∀ σ : Equiv.Perm (Fin 3), p ∘ σ = p}

def fixedBySwap : Set Triple :=
  {p | p 0 + p 1 + p 2 = 1 ∧ p ∘ Equiv.swap 0 1 = p}

def symmetric (x : T) : Triple := ![x,x,1-2*x]

theorem how_many_fair :
    fixedByAll = {fun _ => 2} ∧ fixedByAll.ncard = 1 ∧
    fixedBySwap = Set.range symmetric ∧ fixedBySwap.ncard = 5 := by
  have all : fixedByAll = {fun _ => 2} := by
    ext p
    constructor
    · rintro ⟨sum,h⟩
      have e : ∀ i, p i = p 0 := by
        intro i
        simpa using congrFun (h (Equiv.swap 0 i)) 0
      rw [e 1,e 2] at sum
      have h2 := (by decide : ∀ x : T, x+x+x = 1 → x = 2) (p 0) sum
      exact funext fun i => (e i).trans h2
    · rintro (rfl : p = fun _ => 2)
      exact ⟨by decide,fun _ => rfl⟩
  have sw : fixedBySwap = Set.range symmetric := by
    ext p
    constructor
    · rintro ⟨sum,h⟩
      have e : p 1 = p 0 := by simpa using congrFun h 0
      rw [e] at sum
      refine ⟨p 0,?_⟩
      funext i
      fin_cases i
      · rfl
      · exact e.symm
      · change 1 - 2 * p 0 = p 2
        linear_combination -sum
    · rintro ⟨x,rfl⟩
      constructor
      · change x+x+(1-2*x) = 1
        ring
      · funext i
        fin_cases i <;> simp [Equiv.swap_apply_def,symmetric]
  have inj : Function.Injective symmetric := fun a b eq => congrFun eq 0
  exact ⟨all,by rw [all,Set.ncard_singleton],sw,by
    rw [sw, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, ZMod.card]⟩

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Clock
