import Arche.Lessons.Sumsets.Kneser

/-!
# Fewer than three halves

`x.nt.sumsets.three-halves.solution`: count the cosets of the group of periods that the set meets.
-/

open scoped Pointwise
open Finset
open Arche.Lessons.Sumsets.Kneser

namespace Arche.Lessons.Sumsets.ThreeHalves

universe u

/-- The conclusion of part (a): `A + A` is a coset of a finite subgroup `H`, and `A` lies in a
coset of `H` and contains more than two thirds of its elements. -/
def FillsCoset {G : Type u} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Prop :=
  ∃ H : AddSubgroup G, (H : Set G).Finite ∧
    (∃ g : G, ((A + A : Finset G) : Set G) = g +ᵥ (H : Set G)) ∧
    ∃ a : G, (A : Set G) ⊆ a +ᵥ (H : Set G) ∧ (2 / 3 : ℚ) * (H : Set G).ncard < #A

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

/-- Step 1. The set meets one coset of the group of periods. -/
lemma one_coset (A : Finset G) (hA : A.Nonempty) (h : 2 * #(A + A) < 3 * #A)
    [DecidableEq (G ⧸ Per (A + A))] :
    #(A.image (QuotientAddGroup.mk : G → G ⧸ Per (A + A))) = 1 := by
  have hC := hA.add hA
  have hk := (kneser A A hA hA).2.2.2.1
  have hc := card_add_subgroup (Per (A + A)) (periods (A + A)) A (fun x => mem_periods hC)
  have h0 : (0 : G) ∈ periods (A + A) := (mem_periods hC).2 (zero_mem _)
  have hle : #A ≤ #(A + periods (A + A)) :=
    card_le_card fun y hy => mem_add.2 ⟨y, hy, 0, h0, add_zero y⟩
  have hpos : 0 < #(A.image (QuotientAddGroup.mk : G → G ⧸ Per (A + A))) :=
    card_pos.2 (hA.image _)
  rw [hc] at hk hle
  generalize #(A.image (QuotientAddGroup.mk : G → G ⧸ Per (A + A))) = k at *
  generalize #(periods (A + A)) = n at *
  by_contra hne
  have : 2 * n ≤ k * n := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Step 2, part (a). -/
lemma partA (A : Finset G) (hA : A.Nonempty) (h : 2 * #(A + A) < 3 * #A) : FillsCoset A := by
  classical
  have hC := hA.add hA
  have hone := one_coset A hA h
  obtain ⟨a, ha⟩ := hA
  -- `A ⊆ a + H`
  have hsub : ∀ x ∈ A, x - a ∈ Per (A + A) := fun x hx => by
    have := card_le_one.1 hone.le _ (mem_image_of_mem QuotientAddGroup.mk ha)
      _ (mem_image_of_mem QuotientAddGroup.mk hx)
    have := QuotientAddGroup.eq.1 this
    rwa [neg_add_eq_sub] at this
  -- `A + A = 2a + H`
  have hcoset : ((A + A : Finset G) : Set G) = (a + a) +ᵥ (Per (A + A) : Set G) := by
    ext y
    simp only [Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
    constructor
    · intro hy
      obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.1 (mem_coe.1 hy)
      exact ⟨_, add_mem (hsub b hb) (hsub c hc), by abel⟩
    · rintro ⟨p, hp, rfl⟩
      rw [add_comm (a + a) p]
      exact mem_Per.1 hp _ (add_mem_add ha ha)
  refine ⟨Per (A + A), finite_Per hC, ⟨a + a, hcoset⟩, a, fun x hx => ?_, ?_⟩
  · exact Set.mem_vadd_set.2 ⟨x - a, hsub x hx, by simp⟩
  · have : #(A + A) = (Per (A + A) : Set G).ncard := by
      rw [← Set.ncard_coe_finset, hcoset, Set.ncard_vadd_set]
    rw [← this]
    have h' : (2 * #(A + A) : ℚ) < 3 * #A := by exact_mod_cast h
    linarith

/-- Step 3, part (b): the set `{0, 1}` of integers. -/
lemma partB : #(({0, 1} : Finset ℤ) + {0, 1}) = 3 ∧ ¬ FillsCoset ({0, 1} : Finset ℤ) := by
  have h3 : #(({0, 1} : Finset ℤ) + {0, 1}) = 3 := by decide
  refine ⟨h3, ?_⟩
  rintro ⟨H, hfin, ⟨g, hg⟩, -⟩
  -- the only finite subgroup of `ℤ` is `0`
  have hH : (H : Set ℤ) = {0} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨H.zero_mem, fun x hx => ?_⟩
    by_contra hx0
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℤ) * x)
      (fun a b hab => ?_) (fun n => ?_) hfin
    · exact_mod_cast mul_right_cancel₀ hx0 hab
    · have := H.nsmul_mem hx n
      simpa using this
  rw [← Set.ncard_coe_finset, hg, hH, Set.ncard_vadd_set, Set.ncard_singleton] at h3
  omega

/-- `x.nt.sumsets.three-halves.solution`. (a) If `|A + A| < 3/2 |A|`, then `A + A` is a coset of a
finite subgroup `H`, and `A` lies in a coset of `H` and has more than `2/3` of its elements.
(b) This can fail if `|A + A| = 3/2 |A|`. -/
theorem threeHalves :
    (∀ (G : Type u) [AddCommGroup G] [DecidableEq G] (A : Finset G), A.Nonempty →
      (#(A + A) : ℚ) < 3 / 2 * #A → FillsCoset A) ∧
    ∃ A : Finset ℤ, A.Nonempty ∧ (#(A + A) : ℚ) = 3 / 2 * #A ∧ ¬ FillsCoset A := by
  refine ⟨fun G _ _ A hA h => partA A hA ?_, {0, 1}, by simp, ?_, partB.2⟩
  · have : (2 * #(A + A) : ℚ) < 3 * #A := by linarith
    exact_mod_cast this
  · rw [partB.1]; norm_num

end Arche.Lessons.Sumsets.ThreeHalves
