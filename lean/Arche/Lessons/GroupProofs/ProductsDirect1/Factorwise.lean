import Arche.Lessons.GroupProofs.ProductsDirect1.Shared
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false

/-!
# The automorphisms of a product that keep both factors
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect1.Factorwise

open Shared

variable {G H : Type*} [Group G] [Group H]

/-- Part 1: if `α × β` is the identity then so are `α` and `β`. -/
theorem factorwise_injective : Function.Injective (factorwise : MulAut G × MulAut H →* _) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨α, β⟩ one
  have at_pair : ∀ g h, (α g, β h) = (g, h) := fun g h => DFunLike.congr_fun one (g, h)
  exact Prod.ext (MulEquiv.ext fun g => congrArg Prod.fst (at_pair g 1))
    (MulEquiv.ext fun h => congrArg Prod.snd (at_pair 1 h))

/-- Part 2: an automorphism that maps each axis into itself is rebuilt from `α = p₁ φ ι₁` and
`β = p₂ φ ι₂`. -/
theorem assemble {φ : MulAut (G × H)}
    (h₁ : (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map φ.toMonoidHom ≤ Subgroup.prod ⊤ ⊥)
    (h₂ : (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map φ.toMonoidHom ≤ Subgroup.prod ⊥ ⊤) :
    ∃ α β, factorwise (α, β) = φ := by
  let a : G →* G := (MonoidHom.fst G H).comp (φ.toMonoidHom.comp (MonoidHom.inl G H))
  let b : H →* H := (MonoidHom.snd G H).comp (φ.toMonoidHom.comp (MonoidHom.inr G H))
  have ha : ∀ g, φ (g, 1) = (a g, 1) := fun g => Prod.ext rfl (Subgroup.mem_bot.mp
    (h₁ ⟨(g, 1), ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩, rfl⟩).2)
  have hb : ∀ h, φ (1, h) = (1, b h) := fun h => Prod.ext (Subgroup.mem_bot.mp
    (h₂ ⟨(1, h), ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩, rfl⟩).1) rfl
  have pair : ∀ g h, φ (g, h) = (a g, b h) := fun g h => by
    have split := φ.map_mul (g, 1) (1, h)
    rwa [ha, hb, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, mul_one, one_mul] at split
  have a_bij : Function.Bijective a := by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · exact congrArg Prod.fst (φ.injective ((ha x).trans (e ▸ (ha y).symm)))
    · obtain ⟨⟨x, z⟩, e⟩ := φ.surjective (y, 1)
      exact ⟨x, congrArg Prod.fst ((pair x z).symm.trans e)⟩
  have b_bij : Function.Bijective b := by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · exact congrArg Prod.snd (φ.injective ((hb x).trans (e ▸ (hb y).symm)))
    · obtain ⟨⟨z, x⟩, e⟩ := φ.surjective (1, y)
      exact ⟨x, congrArg Prod.snd ((pair z x).symm.trans e)⟩
  exact ⟨MulEquiv.ofBijective a a_bij, MulEquiv.ofBijective b b_bij,
    MulEquiv.ext fun ⟨g, h⟩ => (pair g h).symm⟩

/-- `α × β` maps each axis onto itself. -/
theorem factorwise_axes (α : MulAut G) (β : MulAut H) :
    (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map (factorwise (α, β)).toMonoidHom =
      Subgroup.prod ⊤ ⊥ ∧
    (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map (factorwise (α, β)).toMonoidHom =
      Subgroup.prod ⊥ ⊤ := by
  constructor
  · ext ⟨g, h⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨_, hy⟩, e⟩
      obtain rfl : y = 1 := hy
      exact ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr
        ((congrArg Prod.snd e).symm.trans (map_one β))⟩
    · rintro ⟨_, hh⟩
      obtain rfl : h = 1 := hh
      exact ⟨(α⁻¹ g, 1), ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩,
        Prod.ext (MulAut.apply_inv_self _ α g) (map_one β)⟩
  · ext ⟨g, h⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, _⟩, e⟩
      obtain rfl : x = 1 := hx
      exact ⟨Subgroup.mem_bot.mpr ((congrArg Prod.fst e).symm.trans (map_one α)),
        Subgroup.mem_top _⟩
    · rintro ⟨hg, _⟩
      obtain rfl : g = 1 := hg
      exact ⟨(1, β⁻¹ h), ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩,
        Prod.ext (map_one α) (MulAut.apply_inv_self _ β h)⟩

/-- The Bezout step of part 3. -/
theorem eq_one_of_two_powers {K : Type*} [Group K] {m n : ℕ} (co : m.Coprime n) {h : K}
    (hm : h ^ m = 1) (hn : h ^ n = 1) : h = 1 := by
  obtain ⟨u, v, bezout⟩ := Nat.isCoprime_iff_coprime.mpr co
  calc h = h ^ (u * (m : ℤ) + v * (n : ℤ)) := by rw [bezout, zpow_one]
    _ = (h ^ m) ^ u * (h ^ n) ^ v := by
      rw [zpow_add, mul_comm u, mul_comm v, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = 1 := by rw [hm, hn, one_zpow, one_zpow, one_mul]

/-- Part 3: for coprime orders each automorphism maps both axes into themselves. -/
theorem keeps_axes [Finite G] [Finite H] (co : (Nat.card G).Coprime (Nat.card H))
    (φ : MulAut (G × H)) :
    (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map φ.toMonoidHom ≤ Subgroup.prod ⊤ ⊥ ∧
    (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map φ.toMonoidHom ≤ Subgroup.prod ⊥ ⊤ := by
  constructor
  · rintro _ ⟨⟨g, h⟩, ⟨_, hh⟩, rfl⟩
    obtain rfl : h = 1 := hh
    have killed : φ (g, 1) ^ Nat.card G = 1 := by
      rw [← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow]
      exact map_one φ
    exact ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr
      (eq_one_of_two_powers co (congrArg Prod.snd killed) pow_card_eq_one')⟩
  · rintro _ ⟨⟨g, h⟩, ⟨hg, _⟩, rfl⟩
    obtain rfl : g = 1 := hg
    have killed : φ (1, h) ^ Nat.card H = 1 := by
      rw [← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow]
      exact map_one φ
    exact ⟨Subgroup.mem_bot.mpr
      (eq_one_of_two_powers co.symm (congrArg Prod.fst killed) pow_card_eq_one'),
      Subgroup.mem_top _⟩

/-- Certifies `grp.products.aut-of-product-factorwise.proof-restrict-and-assemble`: `α × β` is an
automorphism and `(α, β) ↦ α × β` an injective homomorphism `Aut G × Aut H → Aut (G × H)`; its
image consists of the automorphisms that map each axis into itself, and these map each axis onto
itself; for finite groups of coprime orders every automorphism does so, and the homomorphism is an
isomorphism. -/
theorem automorphisms_keeping_factors :
    ∃ F : MulAut G × MulAut H →* MulAut (G × H), (∀ α β g h, F (α, β) (g, h) = (α g, β h)) ∧
      Function.Injective F ∧
      (∀ φ : MulAut (G × H), φ ∈ F.range ↔
        (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map φ.toMonoidHom ≤ Subgroup.prod ⊤ ⊥ ∧
        (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map φ.toMonoidHom ≤ Subgroup.prod ⊥ ⊤) ∧
      (∀ φ ∈ F.range,
        (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map φ.toMonoidHom = Subgroup.prod ⊤ ⊥ ∧
        (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map φ.toMonoidHom = Subgroup.prod ⊥ ⊤) ∧
      (Finite G → Finite H → (Nat.card G).Coprime (Nat.card H) →
        (∀ φ : MulAut (G × H),
          (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map φ.toMonoidHom ≤ Subgroup.prod ⊤ ⊥ ∧
          (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map φ.toMonoidHom ≤ Subgroup.prod ⊥ ⊤) ∧
        Function.Bijective F) := by
  have image : ∀ φ : MulAut (G × H), φ ∈ (factorwise (G := G) (H := H)).range ↔
      (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map φ.toMonoidHom ≤ Subgroup.prod ⊤ ⊥ ∧
      (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map φ.toMonoidHom ≤ Subgroup.prod ⊥ ⊤ := by
    intro φ
    constructor
    · rintro ⟨⟨α, β⟩, rfl⟩
      exact ⟨(factorwise_axes α β).1.le, (factorwise_axes α β).2.le⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨α, β, e⟩ := assemble h₁ h₂
      exact ⟨(α, β), e⟩
  refine ⟨factorwise, fun _ _ _ _ => rfl, factorwise_injective, image, ?_, ?_⟩
  · rintro _ ⟨⟨α, β⟩, rfl⟩
    exact factorwise_axes α β
  · intro _ _ co
    exact ⟨keeps_axes co, factorwise_injective, fun φ => (image φ).mpr (keeps_axes co φ)⟩

end Arche.Lessons.GroupProofs.ProductsDirect1.Factorwise
