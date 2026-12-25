import Arche.Lessons.First.W7Symmetry.Square

set_option autoImplicit false

namespace Arche.Developments.WhichPermutations.Claim1

/-!
Certificate for the claim `m1` of `dev.fld.symmetry.relations.which-permutations`, stated in the
opening.

The four numbers are numbered by `Fin 4`, so that a permutation of them is a permutation of the
places 0, 1, 2, 3, and "first plus third" is `root c 0 + root c 2`.
-/

open Arche.Lessons.First.W7Embeddings Arche.Lessons.First.W7Symmetry
open Complex (I)

/-- The four numbers `c`, `ic`, `-c`, `-ic`, in this order. -/
noncomputable def root (c : ℝ) : Fin 4 → ℂ := ![c, I * c, -c, -(I * c)]

/-- They are the corners of the atom `fld.symmetry.eg-square`. -/
theorem corner_eq (c : ℝ) (i : Fin 4) : (Square.corner c i : ℂ) = root c i := by
  fin_cases i <;> rfl

/-- They are different. -/
theorem root_injective {c : ℝ} (hpos : 0 < c) : Function.Injective (root c) := fun i j h =>
  Square.corner_injective hpos (Subtype.ext (by rw [corner_eq, corner_eq, h]))

/-- Two of them have the sum 0 exactly if they are opposite. -/
theorem sum_zero {c : ℝ} (hpos : 0 < c) (i j : Fin 4) : root c i + root c j = 0 ↔ j = i + 2 := by
  have h : root c (i + 2) = -root c i := by
    rw [← corner_eq, ← corner_eq, Square.opposite]
    rfl
  rw [← (root_injective hpos).eq_iff, h, eq_neg_iff_add_eq_zero, add_comm]

/-- To keep the sums 0 is to keep opposite corners opposite. -/
theorem keeps_iff {c : ℝ} (hpos : 0 < c) (π : Equiv.Perm (Fin 4)) :
    (∀ i j, root c i + root c j = 0 → root c (π i) + root c (π j) = 0) ↔ Square.IsSymmetry π := by
  simp only [sum_zero hpos]
  rfl

/-- The claim `m1`. -/
theorem certificate :
    -- there is exactly one positive real number `c` with `c⁴ = 2`
    (∃! c : ℝ, 0 < c ∧ c ^ 4 = 2) ∧
    ∀ c : ℝ, 0 < c → c ^ 4 = 2 →
      -- the complex solutions of `X⁴ = 2` are the four numbers, and these are different
      (∀ x : ℂ, x ^ 4 = 2 ↔ x = c ∨ x = I * c ∨ x = -c ∨ x = -(I * c)) ∧
      Function.Injective (root c) ∧
      -- first plus third is 0; after the exchange of `c` and `ic` the sum is `ic - c`, not 0
      root c 0 + root c 2 = 0 ∧
      root c (Equiv.swap 0 1 0) + root c (Equiv.swap 0 1 2) = I * c - c ∧ I * c - (c : ℂ) ≠ 0 ∧
      -- eight of the 24 permutations send pairs with the sum 0 to pairs with the sum 0
      Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
      Nat.card {π : Equiv.Perm (Fin 4) //
        ∀ i j, root c i + root c j = 0 → root c (π i) + root c (π j) = 0} = 8 ∧
      -- they are the permutations that keep all distances
      ∀ π : Equiv.Perm (Fin 4),
        (∀ i j, root c i + root c j = 0 → root c (π i) + root c (π j) = 0) ↔
          ∀ i j, ‖root c (π i) - root c (π j)‖ = ‖root c i - root c j‖ := by
  have fourth : (√√2 : ℝ) ^ 4 = 2 := by
    rw [show (√√2 : ℝ) ^ 4 = (√√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num)]
  refine ⟨⟨√√2, ⟨by positivity, fourth⟩, fun d hd =>
    (pow_left_inj₀ hd.1.le (Real.sqrt_nonneg _) (by norm_num)).mp (hd.2.trans fourth.symm)⟩,
    fun c hpos hc => ⟨fun x => ?_, root_injective hpos, ?_, ?_, ?_, ?_, ?_, fun π => ?_⟩⟩
  · rw [← FourthRoot.mem_roots, FourthRoot.roots_eq hc]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · exact (sum_zero hpos 0 2).mpr rfl
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    exact (sub_eq_add_neg _ _).symm
  · exact sub_ne_zero.mpr ((root_injective hpos).ne (show (1 : Fin 4) ≠ 0 by decide))
  · rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (keeps_iff hpos)), Square.card_symmetries]
  · rw [keeps_iff hpos, Square.distances hpos]
    simp only [corner_eq]

end Arche.Developments.WhichPermutations.Claim1
