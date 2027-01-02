import Mathlib
namespace Arche.Lessons.Astra.ClaimsOneArgument1.Safe

def safe {α : Type*} (S : α → Set α) : Set α :=
  {a | ¬ ∃ w : ℕ → α, w 0 = a ∧ ∀ n, w (n+1) ∈ S (w n)}

def diagonal {α : Type*} (S : α → Set α) := {a | a ∉ S a}

theorem certificate {α : Type*} (S : α → Set α) :
    (∀ a, safe S ≠ S a) ∧ safe S ⊆ diagonal S ∧
    ∃ T : Bool → Set Bool, safe T = ∅ ∧ diagonal T = Set.univ := by
  have sub : safe S ⊆ diagonal S :=
    fun a ha e => ha ⟨fun _ => a,rfl,fun _ => e⟩
  refine ⟨?_,sub,fun a => {(!a)},?_,?_⟩
  · intro a e
    have h : a ∈ safe S := by
      rintro ⟨w,rfl,hw⟩
      have m := hw 0
      rw [← e] at m
      exact m ⟨fun n => w (n+1),rfl,fun n => hw (n+1)⟩
    exact sub h (e ▸ h : a ∈ S a)
  · apply Set.eq_empty_of_forall_notMem
    intro a ha
    exact ha ⟨fun n => (fun b : Bool => !b)^[n] a,rfl,fun n =>
      Set.mem_singleton_iff.mpr (Function.iterate_succ_apply' _ _ _)⟩
  · ext a
    cases a <;> simp [diagonal]
end Arche.Lessons.Astra.ClaimsOneArgument1.Safe
