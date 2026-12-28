import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein1.Maps
noncomputable section

open Function

theorem sandwich {α : Type*} {X Y Z : Set α} (h : X ⊆ Y) (k : Y ⊆ Z) (e : X ≃ Z) :
    Nonempty (X ≃ Y) ∧ Nonempty (Y ≃ Z) := by
  obtain ⟨f,hf⟩ := Embedding.schroeder_bernstein (Set.inclusion_injective h)
    (e.symm.injective.comp (Set.inclusion_injective k))
  let p := Equiv.ofBijective f hf
  exact ⟨⟨p⟩,⟨p.symm.trans e⟩⟩

variable {X Y : Type*}

theorem onto_both (f : X → Y) (g : Y → X) (hf : Surjective f) (hg : Surjective g) :
    (∃ i : Y → X, RightInverse i f ∧ Injective i) ∧
    (∃ j : X → Y, RightInverse j g ∧ Injective j) ∧ Nonempty (X ≃ Y) := by
  obtain ⟨p,hp⟩ := Embedding.schroeder_bernstein (injective_surjInv hg) (injective_surjInv hf)
  exact ⟨⟨_,rightInverse_surjInv hf,injective_surjInv hf⟩,
    ⟨_,rightInverse_surjInv hg,injective_surjInv hg⟩,⟨Equiv.ofBijective p hp⟩⟩

theorem finite_sets [Finite X] [Finite Y] {f : X → Y} {g : Y → X}
    (hf : Injective f) (hg : Injective g) :
    Nat.card X = Nat.card Y ∧ Bijective f ∧ Bijective g ∧
    (∀ x, ∃ n > 0, (g ∘ f)^[n] x = x) ∧ (∀ y, ∃ n > 0, (f ∘ g)^[n] y = y) := by
  have a := hg.comp hf
  have b := hf.comp hg
  have s : Surjective f := Surjective.of_comp (Finite.surjective_of_injective b)
  have t : Surjective g := Surjective.of_comp (Finite.surjective_of_injective a)
  exact ⟨Nat.card_congr (Equiv.ofBijective f ⟨hf,s⟩),⟨hf,s⟩,⟨hg,t⟩,
    a.mem_periodicPts,b.mem_periodicPts⟩

/-- True means that following predecessors from this entry reaches zero
in the same row. Each step to the parent switches rows. -/
def sameRow : ℕ → Bool
  | 0 => true
  | n+1 => !(sameRow n)

def partner (n : ℕ) := if sameRow n then n+1 else n-1

theorem two_copies :
    (∀ n, sameRow n = true ↔ Even n) ∧
    (∀ n, partner n = n+1 ∨ partner n + 1 = n) ∧ Bijective partner ∧
    sameRow 4 = true ∧ sameRow 5 = false ∧ partner 4 = 5 ∧ partner 5 = 4 := by
  have ev (n : ℕ) : sameRow n = true ↔ Even n := by
    induction n with
    | zero => simp [sameRow]
    | succ n ih => simp [sameRow,Nat.even_add_one,← ih]
  have next (n : ℕ) : partner n = n+1 ∨ partner n + 1 = n := by
    cases n with
    | zero => decide
    | succ n => cases e : sameRow n <;> simp [partner,sameRow,e]
  have back : Involutive partner := by
    intro n
    by_cases h : sameRow n = true
    · simp [partner,h,sameRow]
    · cases n with
      | zero => simp [sameRow] at h
      | succ n => simp [partner,h,show sameRow n = true by simpa [sameRow] using h]
  exact ⟨ev,next,back.bijective,rfl,rfl,rfl,rfl⟩

open scoped Classical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def move (x : V) := if ∃ k : ℕ, ‖x‖ = 1 / (2:ℝ)^k then (1/2:ℝ) • x else x

theorem plate_points (x : V) :
    (‖x‖ = 1/4 → move x = (1/2:ℝ) • x ∧ ‖move x‖ = 1/8) ∧
    (‖x‖ = 1/3 → move x = x ∧ ‖move x‖ = 1/3) := by
  constructor
  · intro h
    have e : ∃ k : ℕ, ‖x‖ = 1 / (2:ℝ)^k := ⟨2,by norm_num [h]⟩
    rw [move,ite_eq_left e,norm_smul,h]
    norm_num
  · intro h
    have e : ¬ ∃ k : ℕ, ‖x‖ = 1 / (2:ℝ)^k := by
      rintro ⟨k,hk⟩
      rw [h, div_eq_div_iff (by norm_num) (by positivity)] at hk
      by_cases small : k < 2
      · interval_cases k <;> norm_num at hk
      have le : (2:ℝ)^2 ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [move,ite_eq_right e]
    exact ⟨rfl,h⟩

end
end Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein1.Maps
