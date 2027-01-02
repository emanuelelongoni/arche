import Mathlib

namespace Arche.Lessons.Astra.ClassificationWhatClassifyingMeans1.Invariants

variable {G H : Type*} [Group G] [Group H]

private theorem abelian (φ : G ≃* H) (h : ∀ x y : G, x*y = y*x) :
    ∀ x y : H, x*y = y*x := by
  intro x y
  obtain ⟨a,rfl⟩ := φ.surjective x
  obtain ⟨b,rfl⟩ := φ.surjective y
  rw [← map_mul, h, map_mul]

private theorem central (φ : G ≃* H) {z : G} (hz : z ∈ Subgroup.center G) :
    φ z ∈ Subgroup.center H := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨x,rfl⟩ := φ.surjective y
  rw [← map_mul, Subgroup.mem_center_iff.mp hz x, map_mul]

/-- Each comparison of sizes is witnessed by the restriction of the given
isomorphism or its induced map on subgroups. Mathlib records infinite order
as orderOf = 0. Positive Nat.card of a subgroup specifies its finite order. -/
theorem carryAcross (φ : G ≃* H) :
    Function.Bijective φ ∧
    ((∀ x y : G, x*y = y*x) ↔ (∀ x y : H, x*y = y*x)) ∧
    ((∀ g, orderOf (φ g) = orderOf g) ∧
      ∀ d : ℕ, ∃ e : {g : G // orderOf g = d} ≃ {h : H // orderOf h = d},
        ∀ g, (e g).val = φ g.val) ∧
    (∀ n : ℕ, 0 < n → ∃ e : {K : Subgroup G // Nat.card K = n} ≃
        {L : Subgroup H // Nat.card L = n}, ∀ K, (e K).val = K.val.map φ) ∧
    ((Subgroup.center G).map φ = Subgroup.center H ∧
      ∃ e : Subgroup.center G ≃* Subgroup.center H, ∀ z, (e z).val = φ z.val) := by
  have orders (g : G) : orderOf (φ g) = orderOf g := by
    apply orderOf_eq_orderOf_iff.mpr
    intro k
    rw [← map_pow, ← φ.map_one, φ.injective.eq_iff]
  have centers : (Subgroup.center G).map φ = Subgroup.center H := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact central φ hz
    · intro hy
      exact ⟨φ.symm y, central φ.symm hy, φ.apply_symm_apply y⟩
  refine ⟨φ.bijective, ⟨abelian φ, abelian φ.symm⟩, ⟨orders, ?_⟩, ?_, centers, ?_⟩
  · intro d
    refine ⟨Equiv.subtypeEquiv φ.toEquiv ?_, fun _ => rfl⟩
    intro g
    change orderOf g = d ↔ orderOf (φ g) = d
    rw [orders]
  · intro n _
    refine ⟨Equiv.subtypeEquiv φ.mapSubgroup.toEquiv ?_, fun _ => rfl⟩
    intro K
    change Nat.card K = n ↔ Nat.card (K.map φ.toMonoidHom) = n
    rw [Nat.card_congr (φ.subgroupMap K).toEquiv]; rfl
  · exact ⟨(φ.subgroupMap (Subgroup.center G)).trans
      (MulEquiv.subgroupCongr centers), fun _ => rfl⟩

end Arche.Lessons.Astra.ClassificationWhatClassifyingMeans1.Invariants
