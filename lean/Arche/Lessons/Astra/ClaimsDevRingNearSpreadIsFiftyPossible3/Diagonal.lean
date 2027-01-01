import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible3.Diagonal
open Matrix

abbrev Entries := Fin 100 → ℤ
noncomputable def rankOver (d : Entries) (K : Type) [Field K] :=
  ((diagonal d).map (Int.castRingHom K)).rank

theorem count (d : Entries) (K : Type) [Field K] [DecidableEq K] :
    rankOver d K = (Finset.univ.filter fun i => (d i : K) ≠ 0).card := by
  have he : (diagonal d).map (Int.castRingHom K) = diagonal (fun i => (d i : K)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [rankOver,he,rank_diagonal,Fintype.card_subtype]

theorem upper (d : Entries) (K : Type) [Field K] : rankOver d K ≤ rankOver d ℝ := by
  classical
  rw [count,count]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  intro h
  exact hi (by rw [show d i = 0 by exact_mod_cast h, Int.cast_zero])

theorem countPrefix (d : Entries) (K : Type) [Field K] (r : ℕ) (hr : r ≤ 100)
    (h : ∀ i, (d i : K) ≠ 0 ↔ i.val < r) : rankOver d K = r := by
  classical
  rw [count]
  rcases hr.eq_or_lt with rfl|lt
  · simp [h]
  · have e : (Finset.univ.filter fun i => (d i : K) ≠ 0) = Finset.Iio (⟨r,lt⟩ : Fin 100) := by
      ext i
      simp [h, Fin.lt_def]
    rw [e, Fin.card_Iio]

def build (a b c n : ℕ) (i : Fin 100) : ℤ :=
  if i.val < n then
    (if i.val < a then 1 else 2) * (if i.val < b then 1 else 3) * (if i.val < c then 1 else 5)
  else 0

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxHeartbeats 1800000 in
theorem certificate (a b c n : ℕ) (ha : a ≤ 100) (hb : b ≤ 100) (hc : c ≤ 100) (hn : n ≤ 100) :
    (∃ d : Entries, rankOver d (ZMod 2) = a ∧ rankOver d (ZMod 3) = b ∧
      rankOver d (ZMod 5) = c ∧ rankOver d ℝ = n) ↔ a ≤ n ∧ b ≤ n ∧ c ≤ n := by
  constructor
  · rintro ⟨d,rfl,rfl,rfl,rfl⟩
    exact ⟨upper d _,upper d _,upper d _⟩
  rintro ⟨h1,h2,h3⟩
  refine ⟨build a b c n,countPrefix _ _ a ha ?_,countPrefix _ _ b hb ?_,
    countPrefix _ _ c hc ?_,countPrefix _ _ n hn ?_⟩
  all_goals
    intro i
    unfold build
    split_ifs <;> norm_num <;> first | omega | (apply iff_of_true <;> first | decide | omega) | (apply iff_of_false <;> first | decide | omega)

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible3.Diagonal
