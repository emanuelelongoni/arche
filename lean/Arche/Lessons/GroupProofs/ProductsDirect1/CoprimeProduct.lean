import Arche.Lessons.GroupProofs.ProductsDirect1.Shared
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas

set_option autoImplicit false

/-!
# The product of two finite groups of coprime orders
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect1.CoprimeProduct

open Shared

variable {G H : Type*} [Group G] [Group H]

/-- An element whose order divides two coprime numbers is the identity. -/
theorem eq_one_of_coprime {a b : ℕ} (co : a.Coprime b) {h : H} (ha : h ^ a = 1) (hb : h ^ b = 1) :
    h = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes co (orderOf_dvd_of_pow_eq_one ha)
    (orderOf_dvd_of_pow_eq_one hb))

/-- Part 1: raising to the power `|G|` kills exactly the first axis. -/
theorem mem_first [Finite G] [Finite H] (co : (Nat.card G).Coprime (Nat.card H)) (x : G × H) :
    x ∈ (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)) ↔ x ^ Nat.card G = 1 := by
  obtain ⟨g, h⟩ := x
  rw [Prod.pow_mk, pow_card_eq_one', Prod.mk_eq_one, Subgroup.mem_prod, Subgroup.mem_bot]
  exact ⟨fun hx => ⟨rfl, by rw [show h = 1 from hx.2, one_pow]⟩,
    fun hx => ⟨Subgroup.mem_top _, eq_one_of_coprime co hx.2 pow_card_eq_one'⟩⟩

theorem mem_second [Finite G] [Finite H] (co : (Nat.card G).Coprime (Nat.card H)) (x : G × H) :
    x ∈ (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)) ↔ x ^ Nat.card H = 1 := by
  obtain ⟨g, h⟩ := x
  rw [Prod.pow_mk, pow_card_eq_one' (G := H), Prod.mk_eq_one, Subgroup.mem_prod, Subgroup.mem_bot]
  exact ⟨fun hx => ⟨by rw [show g = 1 from hx.1, one_pow], rfl⟩,
    fun hx => ⟨eq_one_of_coprime co.symm hx.1 pow_card_eq_one', Subgroup.mem_top _⟩⟩

/-- A subgroup defined by an equation `x ^ a = 1` is carried onto itself by each automorphism. -/
theorem map_eq_of_pow {K : Type*} [Group K] {S : Subgroup K} {a : ℕ} (hS : ∀ x, x ∈ S ↔ x ^ a = 1)
    (σ : MulAut K) : S.map σ.toMonoidHom = S := by
  have key : ∀ x, σ x ∈ S ↔ x ∈ S := fun x => by
    rw [hS, hS, ← map_pow, EmbeddingLike.map_eq_one_iff]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).mpr hx
  · intro hy
    obtain ⟨x, rfl⟩ := σ.surjective y
    exact ⟨x, (key x).mp hy, rfl⟩

/-- Part 2, the Bezout step: with a pair, a subgroup contains its two entries. -/
theorem entries_mem [Finite G] [Finite H] (co : (Nat.card G).Coprime (Nat.card H))
    {L : Subgroup (G × H)} {g : G} {h : H} (mem : (g, h) ∈ L) :
    (g, (1 : H)) ∈ L ∧ ((1 : G), h) ∈ L := by
  obtain ⟨u, v, bezout⟩ := Nat.isCoprime_iff_coprime.mpr co
  have gu : g ^ (u * (Nat.card G : ℤ)) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  have hv : h ^ (v * (Nat.card H : ℤ)) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  have gv : g ^ (v * (Nat.card H : ℤ)) = g := by
    have := zpow_add g (u * (Nat.card G : ℤ)) (v * (Nat.card H : ℤ))
    rwa [bezout, zpow_one, gu, one_mul, eq_comm] at this
  have hu : h ^ (u * (Nat.card G : ℤ)) = h := by
    have := zpow_add h (u * (Nat.card G : ℤ)) (v * (Nat.card H : ℤ))
    rwa [bezout, zpow_one, hv, mul_one, eq_comm] at this
  constructor
  · have := L.zpow_mem mem (v * (Nat.card H : ℤ))
    rwa [show (g, h) ^ (v * (Nat.card H : ℤ)) = (g ^ (v * (Nat.card H : ℤ)), h ^ (v * (Nat.card H : ℤ)))
      from rfl, gv, hv] at this
  · have := L.zpow_mem mem (u * (Nat.card G : ℤ))
    rwa [show (g, h) ^ (u * (Nat.card G : ℤ)) = (g ^ (u * (Nat.card G : ℤ)), h ^ (u * (Nat.card G : ℤ)))
      from rfl, gu, hu] at this

theorem subgroup_eq_prod [Finite G] [Finite H] (co : (Nat.card G).Coprime (Nat.card H))
    (L : Subgroup (G × H)) :
    L = (L.map (MonoidHom.fst G H)).prod (L.map (MonoidHom.snd G H)) := by
  apply le_antisymm
  · intro x hx
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  · rintro ⟨g, h⟩ ⟨⟨⟨g₀, h'⟩, hL, rfl⟩, ⟨⟨g', h₀⟩, hL', rfl⟩⟩
    have := L.mul_mem (entries_mem co hL).1 (entries_mem co hL').2
    simpa using this

theorem factors_unique {A : Subgroup G} {B : Subgroup H} {L : Subgroup (G × H)}
    (e : L = A.prod B) : A = L.map (MonoidHom.fst G H) ∧ B = L.map (MonoidHom.snd G H) := by
  subst e
  constructor
  · ext g
    exact ⟨fun hg => ⟨(g, 1), ⟨hg, B.one_mem⟩, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx.1⟩
  · ext h
    exact ⟨fun hh => ⟨(1, h), ⟨A.one_mem, hh⟩, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx.2⟩

/-- An automorphism that maps both axes onto themselves is `α × β`, with `α` and `β` its
restrictions to the axes. -/
theorem eq_factorwise {σ : MulAut (G × H)}
    (h₁ : (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map σ.toMonoidHom = Subgroup.prod ⊤ ⊥)
    (h₂ : (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map σ.toMonoidHom = Subgroup.prod ⊥ ⊤) :
    ∃ α β, factorwise (α, β) = σ := by
  have e₁ : ∀ g, ∃ g', σ (g, 1) = (g', 1) := fun g => by
    have mem : σ (g, 1) ∈ (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)) :=
      h₁ ▸ ⟨(g, 1), ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩, rfl⟩
    exact ⟨_, Prod.ext rfl (Subgroup.mem_bot.mp mem.2)⟩
  have e₂ : ∀ h, ∃ h', σ (1, h) = (1, h') := fun h => by
    have mem : σ (1, h) ∈ (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)) :=
      h₂ ▸ ⟨(1, h), ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩, rfl⟩
    exact ⟨_, Prod.ext (Subgroup.mem_bot.mp mem.1) rfl⟩
  choose a ha using e₁
  choose b hb using e₂
  let α : MulAut G := MulEquiv.ofBijective
    (MonoidHom.mk' a fun x y => by
      have m := σ.map_mul (x, 1) (y, 1)
      rw [ha, ha, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, ha] at m
      exact congrArg Prod.fst m)
    ⟨fun x y e => by
      have e : a x = a y := e
      exact congrArg Prod.fst (σ.injective ((ha x).trans (e ▸ (ha y).symm))),
     fun y => by
      have mem : ((y, 1) : G × H) ∈ (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map σ.toMonoidHom :=
        h₁.symm ▸ Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
      obtain ⟨⟨g, h⟩, ⟨_, h0⟩, e⟩ := mem
      obtain rfl : h = 1 := h0
      exact ⟨g, congrArg Prod.fst ((ha g).symm.trans e)⟩⟩
  let β : MulAut H := MulEquiv.ofBijective
    (MonoidHom.mk' b fun x y => by
      have m := σ.map_mul (1, x) (1, y)
      rw [hb, hb, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, hb] at m
      exact congrArg Prod.snd m)
    ⟨fun x y e => by
      have e : b x = b y := e
      exact congrArg Prod.snd (σ.injective ((hb x).trans (e ▸ (hb y).symm))),
     fun y => by
      have mem : ((1, y) : G × H) ∈ (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map σ.toMonoidHom :=
        h₂.symm ▸ Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩
      obtain ⟨⟨g, h⟩, ⟨g0, _⟩, e⟩ := mem
      obtain rfl : g = 1 := g0
      exact ⟨h, congrArg Prod.snd ((hb h).symm.trans e)⟩⟩
  refine ⟨α, β, MulEquiv.ext fun ⟨g, h⟩ => ?_⟩
  have split := σ.map_mul (g, 1) (1, h)
  rw [ha, hb, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, mul_one, one_mul] at split
  exact split.symm

/-- Certifies `grp.products.aut-of-coprime-product.proof-torsion-parts-are-characteristic`: for
finite groups of coprime orders, the axes `G × 1` and `1 × H` are the sets of elements killed by
`|G|` and by `|H|` and each automorphism maps them onto themselves; every subgroup is `A × B` for
exactly one `A` and one `B`, its two projections; every automorphism is `α × β`, and
`(α, β) ↦ α × β` is an isomorphism `Aut G × Aut H → Aut (G × H)`. -/
theorem coprime_product [Finite G] [Finite H] (co : (Nat.card G).Coprime (Nat.card H)) :
    ((∀ x : G × H, x ∈ (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)) ↔ x ^ Nat.card G = 1) ∧
      (∀ x : G × H, x ∈ (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)) ↔ x ^ Nat.card H = 1) ∧
      ∀ σ : MulAut (G × H),
        (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map σ.toMonoidHom = Subgroup.prod ⊤ ⊥ ∧
        (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map σ.toMonoidHom = Subgroup.prod ⊥ ⊤) ∧
    (∀ L : Subgroup (G × H),
      L = (L.map (MonoidHom.fst G H)).prod (L.map (MonoidHom.snd G H)) ∧
      ∀ (A : Subgroup G) (B : Subgroup H), L = A.prod B →
        A = L.map (MonoidHom.fst G H) ∧ B = L.map (MonoidHom.snd G H)) ∧
    (∀ σ : MulAut (G × H), ∃ (α : MulAut G) (β : MulAut H), ∀ g h, σ (g, h) = (α g, β h)) ∧
    ∃ e : MulAut G × MulAut H ≃* MulAut (G × H), ∀ α β g h, e (α, β) (g, h) = (α g, β h) := by
  have axes : ∀ σ : MulAut (G × H),
      (Subgroup.prod ⊤ ⊥ : Subgroup (G × H)).map σ.toMonoidHom = Subgroup.prod ⊤ ⊥ ∧
      (Subgroup.prod ⊥ ⊤ : Subgroup (G × H)).map σ.toMonoidHom = Subgroup.prod ⊥ ⊤ :=
    fun σ => ⟨map_eq_of_pow (mem_first co) σ, map_eq_of_pow (mem_second co) σ⟩
  refine ⟨⟨mem_first co, mem_second co, axes⟩,
    fun L => ⟨subgroup_eq_prod co L, fun _ _ => factors_unique⟩, fun σ => ?_,
    MulEquiv.ofBijective factorwise ⟨?_, fun σ => ?_⟩, fun _ _ _ _ => rfl⟩
  · obtain ⟨α, β, rfl⟩ := eq_factorwise (axes σ).1 (axes σ).2
    exact ⟨α, β, fun _ _ => rfl⟩
  · rintro ⟨α, β⟩ ⟨α', β'⟩ e
    exact Prod.ext (MulEquiv.ext fun g => congrArg Prod.fst (DFunLike.congr_fun e (g, 1)))
      (MulEquiv.ext fun h => congrArg Prod.snd (DFunLike.congr_fun e (1, h)))
  · obtain ⟨α, β, e⟩ := eq_factorwise (axes σ).1 (axes σ).2
    exact ⟨(α, β), e⟩

end Arche.Lessons.GroupProofs.ProductsDirect1.CoprimeProduct
