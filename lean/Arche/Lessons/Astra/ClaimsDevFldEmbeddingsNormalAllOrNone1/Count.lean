import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevFldEmbeddingsNormalAllOrNone1.Count

/-- Count images by their fibres. Opposite roots can coincide in an image precisely
in the even case, when each fibre has two elements. -/
theorem count {E B : Type} [Fintype E] (n : ℕ) (hn : Fintype.card E = n) (s : E → ℂ)
    (hs : Function.Injective s) (roots : ∀ z : ℂ, z ^ n = 2 ↔ ∃ x, s x = z)
    (f : E → B) (hf : ∀ x y, f x = f y ↔ s y = s x ∨ s y = -s x) :
    (Set.range f).ncard = if Odd n then n else n / 2 := by
  classical
  have root (x : E) : s x ^ n = 2 := (roots _).mpr ⟨x, rfl⟩
  split_ifs with odd
  · have inj : Function.Injective f := by
      intro x y e
      rcases (hf x y).mp e with h | h
      · exact hs h.symm
      · have := root y
        rw [h, odd.neg_pow, root x] at this
        norm_num at this
    rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, hn]
  · have even := Nat.not_odd_iff_even.mp odd
    let T := Finset.univ.image f
    have card (b : B) (hb : b ∈ T) : (Finset.univ.filter fun x => f x = b).card = 2 := by
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨y,hy⟩ := (roots (-s x)).mp (by rw [even.neg_pow, root x])
      have ne : x ≠ y := by
        rintro rfl
        have h0 : s x = 0 := by linear_combination hy / 2
        have h := root x
        rw [h0] at h
        by_cases hn0 : n = 0
        · norm_num [hn0] at h
        · norm_num [zero_pow hn0] at h
      have fibre : (Finset.univ.filter fun z => f z = f x) = {x, y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [eq_comm (a := f z), hf, ← hy, hs.eq_iff, hs.eq_iff]
      rw [fibre, Finset.card_pair ne]
    have sum : n = T.card * 2 := by
      calc
        n = Finset.univ.card (α := E) := hn.symm
        _ = ∑ b ∈ T, (Finset.univ.filter fun x => f x = b).card :=
          Finset.card_eq_sum_card_image f _
        _ = ∑ _b ∈ T, 2 := Finset.sum_congr rfl card
        _ = _ := by simp
    have range_eq : Set.range f = (T : Set B) := by simp [T]
    rw [range_eq, Set.ncard_coe_finset]
    omega

end Arche.Lessons.Astra.ClaimsDevFldEmbeddingsNormalAllOrNone1.Count
