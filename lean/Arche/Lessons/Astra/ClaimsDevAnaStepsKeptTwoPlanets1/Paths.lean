import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Paths
open Function

theorem returns {α : Type*} (f : α → α) (hf : Bijective f) (x : α)
    (s : Set α) (hs : s.Finite) (h : ∀ n : ℕ, f^[n] x ∈ s) :
    ∃ n : ℕ, 0 < n ∧ f^[n] x = x ∧
      (∀ i j : ℕ, i < j → j < n → f^[i] x ≠ f^[j] x) ∧
      (∀ i : ℕ, i < n → f^[i] x = f^[n] x → i = 0) := by
  classical
  let _ := hs.fintype
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => (⟨_,h k⟩ : s))
  have e : f^[i] x = f^[j] x := congrArg Subtype.val eq
  have ex : ∃ k : ℕ, 0 < k ∧ f^[k] x = x := by
    rcases ne.lt_or_gt with lt|lt
    · exact ⟨j-i, by omega, iterate_cancel hf.1 e.symm⟩
    · exact ⟨i-j, by omega, iterate_cancel hf.1 e⟩
  have hn := Nat.find_spec ex
  refine ⟨Nat.find ex, hn.1, hn.2, ?_, ?_⟩
  · intro a b hab hb he
    have := Nat.find_min' ex (m := b-a) ⟨by omega, iterate_cancel hf.1 he.symm⟩
    omega
  · intro a ha he
    by_contra ne
    exact ha.not_ge (Nat.find_min' ex ⟨Nat.pos_of_ne_zero ne,he.trans hn.2⟩)

noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def leap (a b : V → V) (h : ℝ) (x : V × V) :=
  let p := x.2 + (h/2) • b x.1
  let q := x.1 + h • a p
  (q, p + (h/2) • b q)

lemma undo (a b : V → V) (h : ℝ) : LeftInverse (leap a b (-h)) (leap a b h) := by
  rintro ⟨q,p⟩
  simp [leap,neg_div]

theorem reversible (a b : V → V) (h : ℝ) :
    LeftInverse (leap a b (-h)) (leap a b h) ∧ RightInverse (leap a b (-h)) (leap a b h) :=
  ⟨undo a b h, by intro x; simpa using undo a b (-h) x⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets1.Paths

