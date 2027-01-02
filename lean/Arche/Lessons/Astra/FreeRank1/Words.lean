import Mathlib
namespace Arche.Lessons.Astra.FreeRank1.Words
open Cardinal FreeGroup
noncomputable section
universe u

variable (X : Type u)

/-- Group reduced words by length. A length k word has k signed letters. -/
lemma byLength : #(FreeGroup X) ≤ Cardinal.sum fun k : ℕ => #(X × Bool) ^ k := by
  classical
  rw [← mk_list_eq_sum_pow]
  exact mk_le_of_injective toWord_injective

lemma noLetters [IsEmpty X] : #(FreeGroup X) = 1 := by
  classical
  have empty (g : FreeGroup X) : g = 1 := by
    apply toWord_eq_nil_iff.mp
    cases toWord g with
    | nil => rfl
    | cons l _ => exact isEmptyElim l.1
  have : Unique (FreeGroup X) := ⟨⟨1⟩,empty⟩
  exact mk_eq_one _

lemma finiteLetters [Finite X] [Nonempty X] : #(FreeGroup X) = ℵ₀ := by
  classical
  apply le_antisymm
  · apply (byLength X).trans_eq
    rw [←mk_list_eq_sum_pow,mk_list_eq_aleph0]
  · obtain ⟨x⟩ := ‹Nonempty X›
    have h : Function.Injective (fun n : ℕ => FreeGroup.of x ^ n) := by
      intro i j e
      have eq := congrArg (fun g : FreeGroup X => g.toWord.length) e
      simpa only [toWord_of_pow,List.length_replicate] using eq
    exact aleph0_le_mk_iff.mpr (Infinite.of_injective _ h)

lemma infiniteLetters [Infinite X] : #(FreeGroup X) = #X := by
  refine le_antisymm ((byLength X).trans_eq ?_) (mk_le_of_injective FreeGroup.of_injective)
  rw [←mk_list_eq_sum_pow,mk_list_eq_mk]
  simp only [mk_prod,lift_uzero,mk_fintype,Fintype.card_bool,Nat.cast_ofNat,lift_ofNat]
  exact Cardinal.mul_eq_left (aleph0_le_mk X)
    (natCast_le_aleph0.trans (aleph0_le_mk X)) two_ne_zero

theorem certificate :
    (IsEmpty X → #(FreeGroup X) = 1) ∧
    (Finite X → Nonempty X → #(FreeGroup X) = ℵ₀) ∧
    (Infinite X → #(FreeGroup X) = #X) :=
  ⟨fun _ => noLetters X,fun _ _ => finiteLetters X,fun _ => infiniteLetters X⟩

end
end Arche.Lessons.Astra.FreeRank1.Words
