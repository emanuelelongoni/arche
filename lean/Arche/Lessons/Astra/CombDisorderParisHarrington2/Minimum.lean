import Mathlib

namespace Arche.Lessons.Astra.CombDisorderParisHarrington2.Minimum

open Finset

abbrev Domain (N r : ℕ) := {S : Finset ℕ // S ⊆ Icc 1 N ∧ S.card = r}

private theorem domain_nonempty {N r : ℕ} (hr : 0 < r) (S : Domain N r) : S.val.Nonempty := by
  apply card_pos.mp
  rw [S.property.2]
  exact hr

def minimum {N r : ℕ} (hr : 0 < r) (S : Domain N r) : ℕ :=
  S.val.min' (domain_nonempty hr S)

theorem minimum_range {N r : ℕ} (hr : 0 < r) (hN : r < N) :
    Set.range (minimum (N := N) hr) = Set.Icc 1 (N - r + 1) := by
  ext m
  constructor
  · rintro ⟨S, rfl⟩
    change 1 ≤ minimum hr S ∧ minimum hr S ≤ N - r + 1
    have mem : minimum hr S ∈ S.val := min'_mem _ _
    have h₁ := mem_Icc.mp (S.property.1 mem)
    have hsub : S.val ⊆ Icc (minimum hr S) N := by
      intro x hx
      exact mem_Icc.mpr ⟨min'_le _ _ hx, (mem_Icc.mp (S.property.1 hx)).2⟩
    have count := card_le_card hsub
    rw [S.property.2, Nat.card_Icc] at count
    exact ⟨h₁.1, by omega⟩
  · rintro ⟨low, high⟩
    have endpoint : m + r - 1 ≤ N := by omega
    let S : Domain N r := ⟨Icc m (m + r - 1), by
      constructor
      · intro x hx
        have h := mem_Icc.mp hx
        exact mem_Icc.mpr ⟨low.trans h.1, h.2.trans endpoint⟩
      · rw [Nat.card_Icc]
        omega⟩
    refine ⟨S, le_antisymm ?_ ?_⟩
    · have h : m ∈ S.val := by
        change m ∈ Icc m (m + r - 1)
        exact mem_Icc.mpr ⟨le_rfl, by omega⟩
      exact min'_le _ _ h
    · exact (mem_Icc.mp (min'_mem _ (domain_nonempty hr S))).1

private theorem erasures {N r : ℕ} (hr : 0 < r)
    (H : Finset ℕ) (hH : H ⊆ Icc 1 N) (size : H.card = r + 1) :
    ∃ (h : H.Nonempty) (A B : Domain N r),
      A.val = H.erase (H.min' h) ∧ B.val = H.erase (H.max' h) ∧
      A.val ⊆ H ∧ B.val ⊆ H ∧ minimum hr B = H.min' h ∧ minimum hr B < minimum hr A := by
  have h : H.Nonempty := card_pos.mp (by omega)
  let x := H.min' h
  let y := H.max' h
  have hx : x ∈ H := min'_mem _ _
  have hy : y ∈ H := max'_mem _ _
  have distinct : x ≠ y := by
    intro same
    have all : H ⊆ {x} := by
      intro z hz
      have lo : x ≤ z := min'_le _ _ hz
      have hi : z ≤ x := same ▸ le_max' H z hz
      exact mem_singleton.mpr (le_antisymm hi lo)
    have tiny := card_le_card all
    rw [size, card_singleton] at tiny
    omega
  let A : Domain N r := ⟨H.erase x, (erase_subset _ _).trans hH, by
    rw [card_erase_of_mem hx, size]; omega⟩
  let B : Domain N r := ⟨H.erase y, (erase_subset _ _).trans hH, by
    rw [card_erase_of_mem hy, size]; omega⟩
  have xB : x ∈ B.val := mem_erase.mpr ⟨distinct, hx⟩
  have lowB : minimum hr B = x := le_antisymm (min'_le _ _ xB)
    (min'_le _ _ (mem_of_mem_erase (min'_mem _ (domain_nonempty hr B))))
  have Amin : minimum hr A ∈ H.erase x := min'_mem _ _
  have higher : x < minimum hr A :=
    lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase Amin)) (ne_of_mem_erase Amin).symm
  exact ⟨h, A, B, rfl, rfl, erase_subset _ _, erase_subset _ _, lowB, lowB ▸ higher⟩

theorem example_claims (r N : ℕ) (hr : 1 ≤ r) (hN : r < N) :
    (∀ S : Domain N r, minimum hr S ∈ Set.Icc 0 (S.val.min' (domain_nonempty hr S))) ∧
    Set.range (minimum (N := N) hr) = Set.Icc 1 (N - r + 1) ∧
    ∀ H : Finset ℕ, H ⊆ Icc 1 N → H.card = r + 1 →
      ∃ (h : H.Nonempty) (A B : Domain N r),
        A.val = H.erase (H.min' h) ∧ B.val = H.erase (H.max' h) ∧
        A.val ⊆ H ∧ B.val ⊆ H ∧ minimum hr B = H.min' h ∧ minimum hr B < minimum hr A :=
  ⟨fun _ => ⟨Nat.zero_le _, le_rfl⟩, minimum_range hr hN, erasures hr⟩

theorem refutes (r : ℕ) (hr : 1 ≤ r) :
    ¬ ∃ N : ℕ, r < N ∧
      ∀ f : Domain N r → ℕ,
        (∀ S : Domain N r, f S ∈ Set.Icc 0 (S.val.min' (domain_nonempty hr S))) →
        ∃ H : Finset ℕ, H ⊆ Icc 1 N ∧ H.card = r + 1 ∧
          ∀ A B : Domain N r, A.val ⊆ H → B.val ⊆ H → f A = f B := by
  rintro ⟨N, hN, alleged⟩
  have witness := example_claims r N hr hN
  obtain ⟨H, hH, size, constant⟩ := alleged (minimum hr) witness.1
  obtain ⟨_, A, B, _, _, hA, hB, _, different⟩ := witness.2.2 H hH size
  exact (ne_of_lt different) (constant B A hB hA)

end Arche.Lessons.Astra.CombDisorderParisHarrington2.Minimum
