import Arche.Lessons.Products.DirectProduct

namespace Arche.Lessons.Astra.ProductsDirectProduct1.Orders
open Arche.Lessons.Products.DirectProduct

variable {G H : Type*} [Group G] [Group H]

def Claim (g : G) (h : H) : Prop :=
  (IsOfFinOrder (g,h) ↔ IsOfFinOrder g ∧ IsOfFinOrder h) ∧
  orderOf (g,h) = Nat.lcm (orderOf g) (orderOf h) ∧
  ∀ {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Group (A i)] (x : ∀ i, A i),
    (IsOfFinOrder x ↔ ∀ i, IsOfFinOrder (x i)) ∧
    orderOf x = Finset.univ.lcm (fun i => orderOf (x i))

theorem kernels (g : G) (h : H) : Claim g h := by
  have pair := orderByIntersectingIntegerKernels g h
  refine ⟨?_,pair,?_⟩
  · rw [← orderOf_pos_iff, pair]
    simp only [← orderOf_pos_iff, Nat.pos_iff_ne_zero, Ne, Nat.lcm_eq_zero_iff, not_or]
  intro ι _ A _ x
  have family := finiteFamilyOrderByIntersectingKernels x
  refine ⟨?_,family⟩
  rw [← orderOf_pos_iff, family, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, ← orderOf_pos_iff, Nat.pos_iff_ne_zero]

theorem coordinates (g : G) (h : H) : Claim g h := by
  have both (k : ℕ) : (g,h)^k = 1 ↔ g^k = 1 ∧ h^k = 1 := by
    have eq := integerPowerByCoordinateInduction g h (k : ℤ)
    simp only [zpow_natCast] at eq
    rw [eq]
    exact Prod.ext_iff
  refine ⟨?_,orderByKillingBoth g h,fun x => ⟨finiteFamilyHasFiniteOrder x,
    finiteFamilyOrderByKillingEveryCoordinate x⟩⟩
  simp only [← orderOf_pos_iff]
  constructor
  · intro hp
    obtain ⟨l,r⟩ := (both _).mp (pow_orderOf_eq_one (g,h))
    exact ⟨Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one l) hp,
      Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one r) hp⟩
  · rintro ⟨hg,hh⟩
    apply Nat.pos_of_dvd_of_pos _ (Nat.mul_pos hg hh)
    apply orderOf_dvd_of_pow_eq_one
    rw [both]
    exact ⟨orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_right _ _),
      orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_left _ _)⟩

end Arche.Lessons.Astra.ProductsDirectProduct1.Orders

