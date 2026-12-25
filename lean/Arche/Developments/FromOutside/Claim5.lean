import Arche.Lessons.First.W4Topology.Fourteen

set_option autoImplicit false

open Set

namespace Arche.Developments.FromOutside

open Arche.Lessons.First.W4Topology.Fourteen (ByKC E at_most_fourteen example_fourteen byKC_iff
  seven fourteen)

/-!
Certificate for the claim `m5` of `dev.top.nearness.touching.from-outside`, stated in "The end of the
game". `ByKC A B` says that `B` arises from `A` by repeated use of closure and complement, in any order.
-/

variable {X : Type*} [TopologicalSpace X]

/-- The row that begins with `A`: the sets `A`, `kA`, `U = ckA`, `kU`, `ckU`, `kckU`, `ckckU`. -/
def row (A : Set X) : List (Set X) :=
  let U := (closure A)ᶜ
  [A, closure A, U, closure U, (closure U)ᶜ, closure (closure U)ᶜ, (closure (closure U)ᶜ)ᶜ]

/-- Swap, add, swap gives the interior. -/
theorem ckc (B : Set X) : (closure Bᶜ)ᶜ = interior B := by rw [closure_compl, compl_compl]

/-- For an open set `U` the move `k` after `ckckU` leads back to `kU`. -/
theorem comes_back {U : Set X} (hU : IsOpen U) :
    closure (closure (closure U)ᶜ)ᶜ = closure U := by
  rw [ckc]
  exact Subset.antisymm (closure_minimal interior_subset isClosed_closure)
    (closure_mono (interior_maximal subset_closure hU))

theorem closure_row (A : Set X) {B : Set X} (h : B ∈ row A) : closure B ∈ row A := by
  have back := comes_back (isClosed_closure (s := A)).isOpen_compl
  simp only [row, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [row, back, closure_closure, List.mem_cons, true_or, or_true]

theorem compl_row (A : Set X) {B : Set X} (h : B ∈ row A) : B = A ∨ Bᶜ ∈ row A := by
  simp only [row, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [row, compl_compl, List.mem_cons, true_or, or_true]

theorem byKC_row (A B : Set X) : ByKC A B ↔ B ∈ row A ∨ B ∈ row Aᶜ := by
  have arise (C : Set X) (hC : ByKC A C) {B : Set X} (h : B ∈ row C) : ByKC A B := by
    simp only [row, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hC, hC.k, hC.k.c, hC.k.c.k, hC.k.c.k.c, hC.k.c.k.c.k, hC.k.c.k.c.k.c]
  have first (C : Set X) : C ∈ row C := by simp [row]
  constructor
  · intro h
    induction h with
    | start => exact .inl (first A)
    | k _ ih => exact ih.imp (closure_row A) (closure_row Aᶜ)
    | c _ ih =>
      rcases ih with h | h
      · rcases compl_row A h with rfl | k
        exacts [.inr (first _), .inl k]
      · rcases compl_row Aᶜ h with rfl | k
        · exact .inl (by rw [compl_compl]; exact first A)
        · exact .inr k
  · rintro (h | h)
    exacts [arise A .start h, arise Aᶜ (.c .start) h]

/-- The seven sets of the picture, for the set `E` of the example. -/
def bars : List (Set ℝ) :=
  [E, Icc 0 2 ∪ {3} ∪ Icc 4 5, Ioo 0 1 ∪ Ioo 1 2, Ioo 0 2 ∪ Ioo 4 5, Icc 0 2, Icc 0 2 ∪ Icc 4 5,
    Ioo 0 2]

theorem Claim5.certificate :
    (∀ (X : Type*) [TopologicalSpace X],
      (∀ B : Set X, (closure Bᶜ)ᶜ = interior B) ∧
      (∀ U : Set X, IsOpen U → closure (closure (closure U)ᶜ)ᶜ = closure U) ∧
      -- the sets that arise are those of the two rows, so there are at most fourteen
      ∀ A : Set X, (∀ B, ByKC A B ↔ B ∈ row A ∨ B ∈ row Aᶜ) ∧
        (row A).length = 7 ∧ {B | ByKC A B}.Finite ∧ {B | ByKC A B}.ncard ≤ 14) ∧
    -- the example
    (∀ x : ℝ, x ∈ E ↔ (0 < x ∧ x < 1) ∨ (1 < x ∧ x < 2) ∨ x = 3 ∨
      ((∃ q : ℚ, (q : ℝ) = x) ∧ 4 ≤ x ∧ x ≤ 5)) ∧
    (closure E = Icc 0 2 ∪ {3} ∪ Icc 4 5 ∧
      interior E = Ioo 0 1 ∪ Ioo 1 2 ∧
      interior (closure E) = Ioo 0 2 ∪ Ioo 4 5 ∧
      closure (interior E) = Icc 0 2 ∧
      closure (interior (closure E)) = Icc 0 2 ∪ Icc 4 5 ∧
      interior (closure (interior E)) = Ioo 0 2) ∧
    (∀ B, ByKC E B ↔ B ∈ bars ∨ ∃ C ∈ bars, B = Cᶜ) ∧ {B | ByKC E B}.ncard = 14 := by
  obtain ⟨sets, -, -, -, card⟩ := example_fourteen
  refine ⟨fun X _ => ⟨ckc, fun U hU => comes_back hU, fun A => ⟨byKC_row A, rfl,
    (at_most_fourteen A).2.2.2⟩⟩, fun x => ?_, sets, fun B => ?_, card⟩
  · simp only [E, mem_union, mem_Ioo, mem_singleton_iff, mem_inter_iff, mem_range, mem_Icc,
      or_assoc]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sets
    have : seven E = bars := by rw [seven, h6, h5, h3, h4, h1, h2, bars]
    rw [← this]
    exact (at_most_fourteen E).2.2.1 B

end Arche.Developments.FromOutside
