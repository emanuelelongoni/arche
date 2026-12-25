import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsCrt1.Units

/-- The map on units is bijective, because the reduction map `θ` is bijective, multiplicative and
sends `1` to `(1, 1)`. -/
theorem units_bijective {R S T : Type*} [CommMonoid R] [CommMonoid S] [CommMonoid T]
    (θ : R →* S × T) (bij : Function.Bijective θ) :
    Function.Bijective
      ((Units.map ((MonoidHom.fst S T).comp θ)).prod (Units.map ((MonoidHom.snd S T).comp θ))) := by
  constructor
  · intro x y hxy
    apply Units.ext
    apply bij.injective
    exact Prod.ext (congrArg (fun z => (z.1 : S)) hxy) (congrArg (fun z => (z.2 : T)) hxy)
  · rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := bij.surjective ((a : S), (b : T))
    obtain ⟨y, hy⟩ := bij.surjective (((a⁻¹ : Sˣ) : S), ((b⁻¹ : Tˣ) : T))
    have xy : x * y = 1 := by
      apply bij.injective
      rw [map_mul, map_one, hx, hy, Prod.mk_mul_mk, Units.mul_inv, Units.mul_inv]
      rfl
    refine ⟨Units.mkOfMulEqOne x y xy, Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
    · exact congrArg Prod.fst hx
    · exact congrArg Prod.snd hx

/-- Certifies `grp.products.crt-units.proof-ring-isomorphism`: for coprime positive `m` and `n`,
reduction in both coordinates is an isomorphism of unit groups; `φ` is multiplicative; and the
automorphism group of a cyclic group of order `m * n` is the product of the automorphism groups of
cyclic groups of orders `m` and `n`. -/
theorem unit_groups (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (co : m.Coprime n) :
    (∃ Φ : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ,
      ∀ (u : (ZMod (m * n))ˣ) (x : ℤ), (u : ZMod (m * n)) = x →
        ((Φ u).1 : ZMod m) = x ∧ ((Φ u).2 : ZMod n) = x) ∧
    (m * n).totient = m.totient * n.totient ∧
    ∀ (C A B : Type*) [Group C] [Group A] [Group B] [IsCyclic C] [IsCyclic A] [IsCyclic B],
      Nat.card C = m * n → Nat.card A = m → Nat.card B = n →
        Nonempty (MulAut C ≃* MulAut A × MulAut B) := by
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.mp hm⟩
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  let θ : ZMod (m * n) →* ZMod m × ZMod n := (ZMod.chineseRemainder co).toRingHom.toMonoidHom
  have hθ (x : ℤ) : θ (x : ZMod (m * n)) = ((x : ZMod m), (x : ZMod n)) := by
    change ZMod.chineseRemainder co (x : ZMod (m * n)) = _
    rw [map_intCast]; rfl
  let Φ : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    MulEquiv.ofBijective _ (units_bijective θ (ZMod.chineseRemainder co).bijective)
  refine ⟨⟨Φ, fun u x hx => ?_⟩, ?_, ?_⟩
  · have h : θ (u : ZMod (m * n)) = ((x : ZMod m), (x : ZMod n)) := by rw [hx, hθ]
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · have h := Nat.card_congr Φ.toEquiv
    rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient] at h
  · intro C A B _ _ _ _ _ _ hC hA hB
    have eC : MulAut C ≃* (ZMod (m * n))ˣ := hC ▸ IsCyclic.mulAutMulEquiv C
    have eA : MulAut A ≃* (ZMod m)ˣ := hA ▸ IsCyclic.mulAutMulEquiv A
    have eB : MulAut B ≃* (ZMod n)ˣ := hB ▸ IsCyclic.mulAutMulEquiv B
    exact ⟨(eC.trans Φ).trans (eA.prodCongr eB).symm⟩

end Arche.Lessons.GroupProofs.ProductsCrt1.Units
