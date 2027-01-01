import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Classify

open IntermediateField

theorem classify (c : ℝ) (hc : 0 < c) (h4 : c^4 = 2) (S : Set ℂ)
    (hs : S ⊆ {(↑(Real.sqrt 2) : ℂ), Complex.I, (c : ℂ), Complex.I * c}) :
    adjoin ℚ S = (⊥ : IntermediateField ℚ ℂ) ∨
    adjoin ℚ S = ℚ⟮(↑(Real.sqrt 2) : ℂ)⟯ ∨
    adjoin ℚ S = ℚ⟮Complex.I⟯ ∨
    adjoin ℚ S = ℚ⟮(↑(Real.sqrt 2) : ℂ), Complex.I⟯ ∨
    adjoin ℚ S = ℚ⟮(c : ℂ)⟯ ∨
    adjoin ℚ S = ℚ⟮Complex.I * (c : ℂ)⟯ ∨
    adjoin ℚ S = ℚ⟮(c : ℂ), Complex.I⟯ := by
  let r : ℂ := ↑(Real.sqrt 2)
  let a : ℂ := ↑c
  let i := Complex.I
  let L := adjoin ℚ S
  have ha : a ^ 2 = r := by
    have h : c ^ 2 = Real.sqrt 2 := by
      calc
        c ^ 2 = Real.sqrt ((c ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg c)).symm
        _ = Real.sqrt 2 := by rw [← pow_mul, h4]
    unfold a r
    exact_mod_cast h
  have hia : -((i * a) ^ 2) = r := by
    rw [mul_pow, ha, show i ^ 2 = -1 from Complex.I_sq]
    ring
  have upper (K : IntermediateField ℚ ℂ)
      (hr : r ∈ L → r ∈ K) (hi : i ∈ L → i ∈ K)
      (hx : a ∈ L → a ∈ K) (hy : i * a ∈ L → i * a ∈ K) : L ≤ K := by
    refine adjoin_le_iff.mpr fun x h => ?_
    have hL : x ∈ L := subset_adjoin ℚ S h
    rcases (show x = r ∨ x = i ∨ x = a ∨ x = i * a by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hs h) with
      rfl | rfl | rfl | rfl
    · exact hr hL
    · exact hi hL
    · exact hx hL
    · exact hy hL
  have pair (x y : ℂ) (hx : x ∈ L) (hy : y ∈ L) : ℚ⟮x, y⟯ ≤ L := by
    rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hx, hy⟩
  by_cases hx : a ∈ L
  · by_cases hi : i ∈ L
    · right; right; right; right; right; right
      refine le_antisymm ?_ (pair a i hx hi)
      have h₁ := mem_adjoin_pair_left ℚ a i
      have h₂ := mem_adjoin_pair_right ℚ a i
      exact upper _ (fun _ => ha ▸ pow_mem h₁ 2) (fun _ => h₂) (fun _ => h₁)
        (fun _ => mul_mem h₂ h₁)
    · right; right; right; right; left
      refine le_antisymm ?_ (adjoin_simple_le_iff.mpr hx)
      have h₁ := mem_adjoin_simple_self ℚ a
      have hy : i * a ∉ L := by
        intro h
        have hn : a ≠ 0 := by unfold a; exact_mod_cast hc.ne'
        exact hi (by simpa [hn] using div_mem h hx)
      exact upper _ (fun _ => ha ▸ pow_mem h₁ 2) (fun h => (hi h).elim)
        (fun _ => h₁) (fun h => (hy h).elim)
  by_cases hy : i * a ∈ L
  · right; right; right; right; right; left
    refine le_antisymm ?_ (adjoin_simple_le_iff.mpr hy)
    have h₁ := mem_adjoin_simple_self ℚ (i * a)
    have hi : i ∉ L := by
      intro h
      exact hx (by simpa [i, Complex.I_ne_zero] using div_mem hy h)
    exact upper _ (fun _ => hia ▸ neg_mem (pow_mem h₁ 2)) (fun h => (hi h).elim)
      (fun h => (hx h).elim) (fun _ => h₁)
  by_cases hr : r ∈ L
  · by_cases hi : i ∈ L
    · right; right; right; left
      refine le_antisymm ?_ (pair r i hr hi)
      exact upper _ (fun _ => mem_adjoin_pair_left ℚ r i) (fun _ => mem_adjoin_pair_right ℚ r i)
        (fun h => (hx h).elim) (fun h => (hy h).elim)
    · right; left
      refine le_antisymm ?_ (adjoin_simple_le_iff.mpr hr)
      exact upper _ (fun _ => mem_adjoin_simple_self ℚ r) (fun h => (hi h).elim)
        (fun h => (hx h).elim) (fun h => (hy h).elim)
  by_cases hi : i ∈ L
  · right; right; left
    refine le_antisymm ?_ (adjoin_simple_le_iff.mpr hi)
    exact upper _ (fun h => (hr h).elim) (fun _ => mem_adjoin_simple_self ℚ i)
      (fun h => (hx h).elim) (fun h => (hy h).elim)
  left
  exact eq_bot_iff.mpr (upper _ (fun h => (hr h).elim) (fun h => (hi h).elim)
    (fun h => (hx h).elim) (fun h => (hy h).elim))

end Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Classify
