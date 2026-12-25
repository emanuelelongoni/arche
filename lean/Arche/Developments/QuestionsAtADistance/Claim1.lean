import Mathlib.Data.Set.Image
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.QuestionsAtADistance.Claim1

/-!
Certificate for the claim `m1` of `dev.set.maps.there-and-back.questions-at-a-distance`, stated in
the opening and its pause.
-/

/-- Squaring, as a map from the integers to the integers. -/
def s (n : ℤ) : ℤ := n ^ 2

/-- Two integers have the same square exactly if they agree up to the sign. -/
theorem s_eq_iff (n k : ℤ) : s n = k ^ 2 ↔ n = k ∨ n = -k := sq_eq_sq_iff_eq_or_eq_neg

/-- No integer has the square 2 or 3. -/
theorem s_ne (n : ℤ) : ¬ (s n = 2 ∨ s n = 3) := by
  unfold s
  intro h
  have h1 : n ≤ 1 := by rcases h with h | h <;> nlinarith
  have h2 : -1 ≤ n := by rcases h with h | h <;> nlinarith
  interval_cases n <;> omega

/-- An element has only one value. If this lies in `B`, it does not lie in `B'`. -/
theorem preimages_disjoint {X Y : Type*} (f : X → Y) (B B' : Set Y) (h : B ∩ B' = ∅) :
    f ⁻¹' B ∩ f ⁻¹' B' = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h1 : f x ∈ B ∩ B' := hx
  rw [h] at h1
  exact h1

/-- The claim `m1`. -/
theorem certificate :
    (∀ n, s n = n ^ 2) ∧
    -- two sets without a common element have the same image
    (({-3, -2, -1} : Set ℤ) ∩ {1, 2, 3} = ∅ ∧
      s '' {-3, -2, -1} = {1, 4, 9} ∧ s '' {1, 2, 3} = {1, 4, 9}) ∧
    -- the preimages of `{1, 4}`, of `{9, 16}` and of `{2, 3}`
    (s ⁻¹' {1, 4} = {-2, -1, 1, 2} ∧ s ⁻¹' {9, 16} = {-4, -3, 3, 4} ∧ s ⁻¹' {2, 3} = ∅) ∧
    -- for every map, the preimages of disjoint sets are disjoint
    ∀ (X Y : Type*) (f : X → Y) (B B' : Set Y), B ∩ B' = ∅ → f ⁻¹' B ∩ f ⁻¹' B' = ∅ := by
  refine ⟨fun _ => rfl, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun X Y f B B' => preimages_disjoint f B B'⟩
  · ext n
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    omega
  · rw [Set.image_insert_eq, Set.image_pair]
    ext m
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rw [Set.image_insert_eq, Set.image_pair]
    ext m
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · ext n
    have h1 := s_eq_iff n 1
    have h2 := s_eq_iff n 2
    norm_num at h1 h2
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2]
    omega
  · ext n
    have h1 := s_eq_iff n 3
    have h2 := s_eq_iff n 4
    norm_num at h1 h2
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2]
    omega
  · exact Set.eq_empty_of_forall_notMem s_ne

end Arche.Developments.QuestionsAtADistance.Claim1
