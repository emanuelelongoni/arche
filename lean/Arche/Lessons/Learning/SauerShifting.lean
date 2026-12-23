import Arche.Lessons.Learning.SharedA

/-!
# The lemma of Sauer and Shelah by shifting

`prob.learning.sauer.proof-by-shifting`.
-/

namespace Arche.Lessons.Learning.SauerShifting

open Finset Shatter SharedA

variable {X : Type*} [DecidableEq X]

/-- What the shift at `x` does to one member. -/
def move (x : X) (𝒜 : Finset (Finset X)) (A : Finset X) : Finset X :=
  if x ∈ A ∧ A.erase x ∉ 𝒜 then A.erase x else A

/-- The shift of a family at `x`. -/
def shift (x : X) (𝒜 : Finset (Finset X)) : Finset (Finset X) := 𝒜.image (move x 𝒜)

theorem move_subset (x : X) (𝒜 : Finset (Finset X)) (A : Finset X) : move x 𝒜 A ⊆ A := by
  unfold move
  split_ifs
  · exact erase_subset _ _
  · exact subset_rfl

/-- Step 1, the size: different members stay different. -/
theorem card_shift (x : X) (𝒜 : Finset (Finset X)) : #(shift x 𝒜) = #𝒜 := by
  apply card_image_of_injOn
  intro A hA B hB e
  have hA : A ∈ 𝒜 := hA
  have hB : B ∈ 𝒜 := hB
  simp only [move] at e
  split_ifs at e with h1 h2 h2
  · -- two replaced sets differ outside `x`
    rw [← insert_erase h1.1, e, insert_erase h2.1]
  · -- a replaced set was not in the family
    exact absurd (e ▸ hB) h1.2
  · exact absurd (e ▸ hA) h2.2
  · exact e

/-- Step 1, the shattered sets. -/
theorem cuts_of_shift {x : X} {𝒜 : Finset (Finset X)} {T : Finset X} (h : Cuts (shift x 𝒜) T) :
    Cuts 𝒜 T := by
  by_cases hx : x ∈ T
  · -- a member of the shifted family that contains `x` was not replaced
    have key : ∀ B ⊆ T, x ∈ B → (∃ A ∈ 𝒜, A ∩ T = B) ∧ ∃ A ∈ 𝒜, A ∩ T = B.erase x := by
      intro B hB hxB
      obtain ⟨A', hA', e⟩ := h B hB
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
      have hxA : x ∈ move x 𝒜 A := (mem_inter.1 (e.symm ▸ hxB)).1
      have hstay : ¬ (x ∈ A ∧ A.erase x ∉ 𝒜) := by
        intro hc
        rw [move, ite_eq_left hc] at hxA
        exact notMem_erase x A hxA
      rw [move, ite_eq_right hstay] at hxA e
      refine ⟨⟨A, hA, e⟩, A.erase x, ?_, ?_⟩
      · by_contra hc
        exact hstay ⟨hxA, hc⟩
      · rw [erase_inter, e]
    intro B hB
    by_cases hxB : x ∈ B
    · exact (key B hB hxB).1
    · have := (key (insert x B) (insert_subset hx hB) (mem_insert_self x B)).2
      rwa [erase_insert hxB] at this
  · -- the two families have the same trace on `T`
    intro B hB
    obtain ⟨A', hA', e⟩ := h B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
    refine ⟨A, hA, ?_⟩
    rw [← e]
    unfold move
    split_ifs
    · rw [erase_inter, erase_eq_of_notMem fun h => hx (mem_inter.1 h).2]
    · rfl

/-- A shift that changes the family lowers the sum of the sizes. -/
theorem sum_shift_lt {x : X} {𝒜 : Finset (Finset X)} (h : shift x 𝒜 ≠ 𝒜) :
    ∑ A ∈ shift x 𝒜, #A < ∑ A ∈ 𝒜, #A := by
  have inj : Set.InjOn (move x 𝒜) 𝒜 := card_image_iff.1 (card_shift x 𝒜)
  rw [shift, sum_image inj]
  apply sum_lt_sum
  · exact fun A _ => card_le_card (move_subset x 𝒜 A)
  · by_contra hc
    push Not at hc
    apply h
    have : ∀ A ∈ 𝒜, move x 𝒜 A = A := fun A hA => eq_of_subset_of_card_le (move_subset x 𝒜 A) (hc A hA)
    rw [shift, image_congr (g := id) (fun A hA => this A hA), image_id]

/-- Step 2: a family of the same size that contains all subsets of its members and shatters
nothing new. It stays inside `S`. -/
theorem exists_down (S : Finset X) (𝒜 : Finset (Finset X)) (hS : ∀ A ∈ 𝒜, A ⊆ S) :
    ∃ 𝒢 : Finset (Finset X), #𝒢 = #𝒜 ∧ (∀ A ∈ 𝒢, A ⊆ S) ∧ (∀ A ∈ 𝒢, ∀ B ⊆ A, B ∈ 𝒢) ∧
      ∀ T, Cuts 𝒢 T → Cuts 𝒜 T := by
  induction hm : ∑ A ∈ 𝒜, #A using Nat.strong_induction_on generalizing 𝒜 with
  | _ m ih =>
    by_cases hc : ∃ x, shift x 𝒜 ≠ 𝒜
    · obtain ⟨x, hx⟩ := hc
      obtain ⟨𝒢, h1, h2, h3, h4⟩ := ih _ (hm ▸ sum_shift_lt hx) (shift x 𝒜) (by
        intro A' hA'
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
        exact (move_subset x 𝒜 A).trans (hS A hA)) rfl
      exact ⟨𝒢, h1.trans (card_shift x 𝒜), h2, h3, fun T hT => cuts_of_shift (h4 T hT)⟩
    · push Not at hc
      have one : ∀ A ∈ 𝒜, ∀ x ∈ A, A.erase x ∈ 𝒜 := by
        intro A hA x hx
        by_contra hn
        have : move x 𝒜 A ∈ shift x 𝒜 := mem_image_of_mem _ hA
        rw [move, ite_eq_left ⟨hx, hn⟩, hc x] at this
        exact hn this
      refine ⟨𝒜, rfl, hS, ?_, fun _ h => h⟩
      -- remove the elements one at a time
      intro A
      induction A using Finset.strongInduction with
      | _ A iA =>
        intro hA B hB
        by_cases e : B = A
        · exact e ▸ hA
        · obtain ⟨x, hxA, hxB⟩ := exists_of_ssubset (hB.ssubset_of_ne e)
          exact iA _ (erase_ssubset hxA) (one A hA x hxA) B (subset_erase.2 ⟨hB, hxB⟩)

/-- `prob.learning.sauer.proof-by-shifting`. The lemma of Sauer and Shelah: a family of subsets
of a finite set `S` with more than `∑_{i ≤ d} (|S| choose i)` members shatters a subset of `S`
with `d + 1` elements. -/
theorem sauer {X : Type*} (S : Finset X) (F : Set (Set X)) (hF : ∀ A ∈ F, A ⊆ (S : Set X)) (d : ℕ)
    (h : ∑ i ∈ range (d + 1), (#S).choose i < F.ncard) :
    ∃ T ⊆ S, #T = d + 1 ∧ Shatters F T := by
  classical
  obtain ⟨𝒢, h1, h2, h3, h4⟩ := exists_down S (members F S) fun A hA => (mem_members.1 hA).1
  -- some member has at least `d + 1` elements
  obtain ⟨A, hA, hd⟩ : ∃ A ∈ 𝒢, d < #A := by
    by_contra hc
    push Not at hc
    have : #𝒢 ≤ #{A ∈ S.powerset | #A ≤ d} :=
      card_le_card fun A hA => mem_filter.2 ⟨mem_powerset.2 (h2 A hA), hc A hA⟩
    rw [card_small, h1, card_members hF] at this
    omega
  obtain ⟨T, hT, e⟩ := exists_subset_card_eq (Nat.succ_le_iff.2 hd)
  refine ⟨T, hT.trans (h2 A hA), e, (h4 T ?_).shatters⟩
  exact fun B hB => ⟨B, h3 A hA B (hB.trans hT), inter_eq_left.2 hB⟩

end Arche.Lessons.Learning.SauerShifting
