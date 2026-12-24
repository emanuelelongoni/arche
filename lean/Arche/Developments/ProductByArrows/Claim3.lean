import Mathlib.Data.PNat.Prime
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false

namespace Arche.Developments.ProductByArrows.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.products.comparison.known-by-arrows`, stated in the
first half of the section "The same sentence in other places".

In each of the three categories there is at most one arrow from `a` to `b`, and there is one exactly
when `R a b` holds, where `R` is `∣`, `≤` or `⊆`. So "exactly one arrow" says only that there is
one, and the equations between composites hold by themselves.
-/

/-- `P` is a product of `x` and `y`, when an arrow from `a` to `b` means `R a b`: there are arrows
from `P` to `x` and to `y`, and every `S` with arrows to `x` and to `y` has an arrow to `P`. -/
def IsProduct {A : Type*} (R : A → A → Prop) (x y P : A) : Prop :=
  R P x ∧ R P y ∧ ∀ S, R S x → R S y → R S P

theorem product_iff_gcd (x y P : ℕ+) : IsProduct (· ∣ ·) x y P ↔ P = PNat.gcd x y := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact PNat.dvd_antisymm (PNat.dvd_gcd h1 h2)
      (h3 _ (PNat.gcd_dvd_left x y) (PNat.gcd_dvd_right x y))
  · rintro rfl
    exact ⟨PNat.gcd_dvd_left x y, PNat.gcd_dvd_right x y, fun S h1 h2 => PNat.dvd_gcd h1 h2⟩

theorem gcd_greatest (x y : ℕ+) : IsGreatest {d : ℕ+ | d ∣ x ∧ d ∣ y} (PNat.gcd x y) :=
  ⟨⟨PNat.gcd_dvd_left x y, PNat.gcd_dvd_right x y⟩,
    fun _ hd => PNat.le_of_dvd (PNat.dvd_gcd hd.1 hd.2)⟩

/-- The claim `m3`. -/
theorem certificate :
    -- positive whole numbers with divisibility: `P` is a product of `x` and `y` exactly when it is
    -- the greatest of the numbers that divide both
    (∀ x y P : ℕ+, IsProduct (· ∣ ·) x y P ↔ IsGreatest {d : ℕ+ | d ∣ x ∧ d ∣ y} P) ∧
    -- for 12 and 18 it is 6
    (∀ P : ℕ+, IsProduct (· ∣ ·) 12 18 P ↔ P = 6) ∧
    -- real numbers with `≤`: it is the smaller number
    (∀ x y P : ℝ, IsProduct (· ≤ ·) x y P ↔ P = min x y) ∧
    -- subsets of a set with inclusions: it is the intersection
    (∀ (M : Type*) (A B P : Set M), IsProduct (· ⊆ ·) A B P ↔ P = A ∩ B) := by
  refine ⟨fun x y P => ?_, fun P => ?_, fun x y P => ?_, fun M A B P => ?_⟩
  · rw [product_iff_gcd]
    exact ⟨fun h => h ▸ gcd_greatest x y, fun h => h.unique (gcd_greatest x y)⟩
  · rw [product_iff_gcd]
    have : PNat.gcd 12 18 = 6 := by
      apply PNat.eq
      rw [PNat.gcd_coe]
      rfl
    rw [this]
  · constructor
    · rintro ⟨h1, h2, h3⟩
      exact le_antisymm (le_min h1 h2) (h3 _ (min_le_left x y) (min_le_right x y))
    · rintro rfl
      exact ⟨min_le_left x y, min_le_right x y, fun S h1 h2 => le_min h1 h2⟩
  · constructor
    · rintro ⟨h1, h2, h3⟩
      exact Set.Subset.antisymm (Set.subset_inter h1 h2)
        (h3 _ Set.inter_subset_left Set.inter_subset_right)
    · rintro rfl
      exact ⟨Set.inter_subset_left, Set.inter_subset_right, fun S h1 h2 => Set.subset_inter h1 h2⟩

end Arche.Developments.ProductByArrows.Claim3
