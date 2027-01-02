import Arche.Lessons.CertFour.PermCycles.Regular

namespace Arche.Lessons.Astra.PermutationsCayley1.Cosets

open Arche.Lessons.CertFour.PermCycles.Regular
open Subgroup

variable {G : Type*} [Group G]

theorem same_lam (g x y : G) : (lam G g).SameCycle x y ↔
    ∃ h ∈ zpowers g, h * x = y := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨g ^ i,zpow_mem_zpowers _ _,by rw [← map_zpow,lam_apply]⟩
  · rintro ⟨h,hh,rfl⟩
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hh
    exact ⟨i,by rw [← map_zpow,lam_apply]⟩

theorem same_rho (g x y : G) : (rho G g).SameCycle x y ↔
    ∃ h ∈ zpowers g, x * h = y := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(g ^ i)⁻¹, (zpowers g).inv_mem (zpow_mem_zpowers _ _),by rw [← map_zpow,rho_apply]⟩
  · rintro ⟨h,hh,rfl⟩
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hh
    exact ⟨-i,by rw [← map_zpow,rho_apply,zpow_neg,inv_inv]⟩

theorem same_cosets (g x y : G) :
    ((lam G g).SameCycle x y ↔ ∃ h ∈ zpowers g, h * x = y) ∧
    ((rho G g).SameCycle x y ↔ ∃ h ∈ zpowers g, x * h = y) :=
  ⟨same_lam g x y,same_rho g x y⟩

variable [Finite G]

/-- Powers before the first return enumerate the two cosets without repetition. -/
theorem walks (g x : G) :
    (∃ e : Fin (orderOf g) ≃ {y : G // (lam G g).SameCycle x y},
      ∀ i, (e i).val = (lam G g ^ i.val) x) ∧
    (∃ e : Fin (orderOf g) ≃ {y : G // (rho G g).SameCycle x y},
      ∀ i, (e i).val = (rho G g ^ i.val) x) ∧
    (lam G g ^ orderOf g) x = x ∧ (rho G g ^ orderOf g) x = x := by
  let powers := finEquivZPowers (isOfFinOrder_of_finite g)
  let l : zpowers g → {y : G // (lam G g).SameCycle x y} :=
    fun h => ⟨h.val * x,(same_lam _ _ _).mpr ⟨h.val,h.property,rfl⟩⟩
  have bl : Function.Bijective l := by
    refine ⟨fun a b h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h)),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨h,hh,rfl⟩ := (same_lam g x y).mp hy
    exact ⟨⟨h,hh⟩,rfl⟩
  let r : zpowers g → {y : G // (rho G g).SameCycle x y} :=
    fun h => ⟨x * h.val⁻¹,(same_rho _ _ _).mpr ⟨_,(zpowers g).inv_mem h.property,rfl⟩⟩
  have br : Function.Bijective r := by
    refine ⟨fun a b h => Subtype.ext (inv_injective (mul_left_cancel (congrArg Subtype.val h))),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨h,hh,rfl⟩ := (same_rho g x y).mp hy
    exact ⟨⟨h⁻¹,(zpowers g).inv_mem hh⟩,Subtype.ext (congrArg (x * ·) (inv_inv h))⟩
  refine ⟨⟨powers.trans (Equiv.ofBijective l bl),fun i => ?_⟩,
    ⟨powers.trans (Equiv.ofBijective r br),fun i => ?_⟩,?_,?_⟩
  · rw [← map_pow]; rfl
  · rw [← map_pow]; rfl
  · rw [← map_pow,pow_orderOf_eq_one,map_one]; rfl
  · rw [← map_pow,pow_orderOf_eq_one,map_one]; rfl

theorem sizes (g x : G) :
    Nat.card {y : G // (lam G g).SameCycle x y} = orderOf g ∧
    Nat.card {y : G // (rho G g).SameCycle x y} = orderOf g := by
  obtain ⟨⟨l,_⟩,⟨r,_⟩,_⟩ := walks g x
  exact ⟨(Nat.card_congr l.symm).trans (Nat.card_fin _),
    (Nat.card_congr r.symm).trans (Nat.card_fin _)⟩

end Arche.Lessons.Astra.PermutationsCayley1.Cosets
