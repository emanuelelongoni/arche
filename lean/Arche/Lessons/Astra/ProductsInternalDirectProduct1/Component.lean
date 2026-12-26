import Arche.Lessons.Products.InternalDirectProduct

namespace Arche.Lessons.Astra.ProductsInternalDirectProduct1.Component
open Arche.Lessons.Products.InternalDirectProduct
open scoped Pointwise

variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]
  (meet : H ⊓ K = ⊥) (full : (H : Set G) * (K : Set G) = Set.univ)

def Factors (N : Subgroup H) (M : Subgroup K) [N.Normal] [M.Normal] : Prop :=
  ∃ φ : G →* (H ⧸ N) × (K ⧸ M), Function.Surjective φ ∧
    (∀ (h : H) (k : K), φ ((h : G) * k) = (↑h, ↑k)) ∧
    ((φ.ker : Set G) = (N.map H.subtype : Set G) * (M.map K.subtype : Set G)) ∧
    φ.ker.Normal ∧
    ∃ e : G ⧸ φ.ker ≃* (H ⧸ N) × (K ⧸ M),
      ∀ (h : H) (k : K), e (↑((h : G) * k)) = (↑h, ↑k)

include meet full in
theorem factors (N : Subgroup H) (M : Subgroup K) [N.Normal] [M.Normal] :
    Factors H K N M := by
  let φ := quotientCoordinatesOfProduct H K meet full N M
  have val := quotientCoordinatesOfProductOnFactors H K meet full N M
  have onto : Function.Surjective φ := by
    rintro ⟨u,v⟩
    obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective N u
    obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective M v
    exact ⟨_, val h k⟩
  exact ⟨φ, onto, val, quotientCoordinatesOfProductKernel H K meet full N M,
    inferInstance, quotientProductByCoordinateSurjection H K meet full N M, val⟩

include meet full in
theorem componentwise (N : Subgroup H) (M : Subgroup K) [N.Normal] [M.Normal] :
    Factors H K N M ∧
    ∃ e : G ⧸ K ≃* H, ∀ (h : H) (k : K), e (↑((h : G) * k)) = h := by
  refine ⟨factors H K meet full N M, ?_⟩
  obtain ⟨φ, _, _, ker, _, e, val⟩ := factors H K meet full ⊥ ⊤
  have eq : K = φ.ker := by
    apply SetLike.coe_injective
    rw [ker]
    ext g
    constructor
    · intro hg
      exact ⟨1, ⟨1, Subgroup.one_mem _, rfl⟩, g, ⟨⟨g,hg⟩, Subgroup.mem_top _, rfl⟩, one_mul g⟩
    · rintro ⟨_, ⟨h,hh,rfl⟩, _, ⟨k,_,rfl⟩, rfl⟩
      change (h : G) * (k : G) ∈ K
      rw [Subgroup.mem_bot.mp hh, Subgroup.coe_one, one_mul]
      exact k.property
  let : Subsingleton (K ⧸ (⊤ : Subgroup K)) := QuotientGroup.subsingleton_quotient_top
  let : Unique (K ⧸ (⊤ : Subgroup K)) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  refine ⟨((QuotientGroup.quotientMulEquivOfEq eq).trans e).trans
    (MulEquiv.prodUnique.trans QuotientGroup.quotientBot), ?_⟩
  intro h k
  simp only [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk, val]
  rfl

end Arche.Lessons.Astra.ProductsInternalDirectProduct1.Component
