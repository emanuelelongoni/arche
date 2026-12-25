import Arche.Lessons.First.W1Maps.ThereAndBack

set_option autoImplicit false

namespace Arche.Developments.QuestionsAtADistance.Claim3

/-!
Certificate for the claim `m3` of `dev.set.maps.there-and-back.questions-at-a-distance`, stated in
the section "There and back" and its pause.
-/

open Arche.Lessons.First.W1Maps

/-- `F` and `G` answer each other: `F(A) ⊆ B` holds exactly if `A ⊆ G(B)` holds. -/
def Answer {X Y : Type*} (F : Set X → Set Y) (G : Set Y → Set X) : Prop :=
  ∀ A B, F A ⊆ B ↔ A ⊆ G B

section
variable {X Y : Type*} {F : Set X → Set Y} {G : Set Y → Set X}

/-- For `B` take `F(A)`. The left side is then true. -/
theorem sub_back (h : Answer F G) (A : Set X) : A ⊆ G (F A) := (h A (F A)).1 fun _ hy => hy

/-- For `A` take `G(B)`. The right side is then true. -/
theorem forth_sub (h : Answer F G) (B : Set Y) : F (G B) ⊆ B := (h (G B) B).2 fun _ hx => hx

theorem F_mono (h : Answer F G) {A A' : Set X} (hA : A ⊆ A') : F A ⊆ F A' :=
  (h A (F A')).2 (hA.trans (sub_back h A'))

theorem G_mono (h : Answer F G) {B B' : Set Y} (hB : B ⊆ B') : G B ⊆ G B' :=
  (h (G B) B').1 ((forth_sub h B).trans hB)

/-- The third journey brings nothing new. -/
theorem third_journey (h : Answer F G) (A : Set X) : F (G (F A)) = F A :=
  Set.Subset.antisymm (forth_sub h (F A)) (F_mono h (sub_back h A))

end

/-- Squaring, as a map from the integers to the integers. -/
def s (n : ℤ) : ℤ := n ^ 2

/-- Two integers have the same square exactly if they agree up to the sign. -/
theorem s_eq_iff (n k : ℤ) : s n = k ^ 2 ↔ n = k ∨ n = -k := sq_eq_sq_iff_eq_or_eq_neg

/-- No integer has the square 5. -/
theorem s_ne_five (n : ℤ) : s n ≠ 5 := by
  unfold s
  intro h
  have h1 : n ≤ 2 := by nlinarith
  have h2 : -2 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- The claim `m3`. -/
theorem certificate :
    -- for all maps `F` and `G` between the subsets of `X` and those of `Y` that answer each other
    (∀ (X Y : Type*) (F : Set X → Set Y) (G : Set Y → Set X), (∀ A B, F A ⊆ B ↔ A ⊆ G B) →
      (∀ A, A ⊆ G (F A)) ∧ (∀ B, F (G B) ⊆ B) ∧
      (∀ A A', A ⊆ A' → F A ⊆ F A') ∧ (∀ B B', B ⊆ B' → G B ⊆ G B') ∧
      ∀ A, F (G (F A)) = F A) ∧
    -- image and preimage are such a pair, and so the image does not change on the third journey
    (∀ (X Y : Type*) (f : X → Y), (∀ (A : Set X) (B : Set Y), f '' A ⊆ B ↔ A ⊆ f ⁻¹' B) ∧
      ∀ A : Set X, f '' (f ⁻¹' (f '' A)) = f '' A) ∧
    -- squares of integers: `{3}` becomes `{9}` and then `{-3, 3}`
    ((∀ n, s n = n ^ 2) ∧ s '' {3} = {9} ∧ s ⁻¹' {9} = {-3, 3}) ∧
    -- `{4, 5}` becomes `{-2, 2}` and then `{4}`
    (s ⁻¹' {4, 5} = {-2, 2} ∧ s '' {-2, 2} = {4}) := by
  refine ⟨fun X Y F G h => ⟨sub_back h, forth_sub h, fun _ _ => F_mono h, fun _ _ => G_mono h,
    third_journey h⟩, fun X Y f => ⟨ThereAndBack.image_sub_iff f,
    third_journey (ThereAndBack.image_sub_iff f)⟩, ⟨fun _ => rfl, ?_, ?_⟩, ?_, ?_⟩
  · rw [Set.image_singleton]
    rfl
  · ext n
    have h1 := s_eq_iff n 3
    norm_num at h1
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, h1]
    omega
  · ext n
    have h1 := s_eq_iff n 2
    norm_num at h1
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, h1, s_ne_five,
      or_false]
    omega
  · rw [Set.image_pair]
    exact Set.pair_eq_singleton 4

end Arche.Developments.QuestionsAtADistance.Claim3
