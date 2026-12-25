import Arche.Lessons.Products.Holomorph

/-!
The centralisers of the left and of the right translations of a group `G` in `Sym(G)`.
`holLeftTranslation G g` is `λ(g) : x ↦ g x`, `holRightTranslation G g` is `ρ(g) : x ↦ x g⁻¹`,
`holInnerPermutation G g` is `c_g : x ↦ g x g⁻¹`, and `holAffineRepresentation G` is the map
`Θ : Hol(G) → Sym(G)`, `Θ(g, a) : x ↦ g a(x)`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect1.RegularCentraliser

open Arche.Lessons.Products.Holomorph

variable (G : Type*) [Group G]

local notation "lam" => holLeftTranslation G
local notation "rho" => holRightTranslation G
local notation "L" => HolLeftTranslations G
local notation "R" => HolRightTranslations G

/-- A permutation that commutes with all `λ(g)` is `x ↦ x σ(e)`. -/
theorem centralizer_left : Subgroup.centralizer (L : Set (Equiv.Perm G)) = R := by
  ext σ
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    refine ⟨(σ 1)⁻¹, Equiv.ext fun g => ?_⟩
    have value : lam g (σ 1) = σ (lam g 1) := Equiv.congr_fun (h _ ⟨g, rfl⟩) 1
    rw [holLeftTranslationApply, holLeftTranslationApply, mul_one] at value
    rw [holRightTranslationApply, inv_inv, value]
  · rintro ⟨h, rfl⟩ _ ⟨g, rfl⟩
    exact (holLeftRightCommute G g h).eq

/-- A permutation that commutes with all `ρ(h)` is `x ↦ σ(e) x`. -/
theorem centralizer_right : Subgroup.centralizer (R : Set (Equiv.Perm G)) = L := by
  ext σ
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    refine ⟨σ 1, Equiv.ext fun g => ?_⟩
    have value : rho g⁻¹ (σ 1) = σ (rho g⁻¹ 1) := Equiv.congr_fun (h _ ⟨g⁻¹, rfl⟩) 1
    rw [holRightTranslationApply, holRightTranslationApply, inv_inv, one_mul] at value
    rw [holLeftTranslationApply, value]
  · rintro ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact (holLeftRightCommute G g h).symm.eq

/-- For central `z`, `λ(z) = ρ(z⁻¹)`. -/
theorem central_translation {z : G} (hz : z ∈ Subgroup.center G) : lam z = rho z⁻¹ := by
  ext x
  rw [holLeftTranslationApply, holRightTranslationApply, inv_inv]
  exact (Subgroup.mem_center_iff.1 hz x).symm

theorem inter_eq_left : L ⊓ R = (Subgroup.center G).map lam := by
  ext σ
  constructor
  · rintro ⟨⟨g, rfl⟩, ⟨h, e⟩⟩
    have value (x : G) : x * h⁻¹ = g * x := Equiv.congr_fun e x
    have hg : h⁻¹ = g := by simpa using value 1
    exact ⟨g, Subgroup.mem_center_iff.2 fun x => by simpa only [hg] using value x, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, ⟨z⁻¹, (central_translation G hz).symm⟩⟩

theorem inter_eq_right : L ⊓ R = (Subgroup.center G).map rho := by
  rw [inter_eq_left]
  ext σ
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z⁻¹, inv_mem hz, (central_translation G hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z⁻¹, inv_mem hz, by rw [central_translation G (inv_mem hz), inv_inv]⟩

theorem left_eq_right_iff : L = R ↔ ∀ x y : G, x * y = y * x := by
  constructor
  · intro h x y
    have hy : lam y ∈ (Subgroup.center G).map lam := by
      rw [← inter_eq_left, ← h, inf_idem]; exact ⟨y, rfl⟩
    obtain ⟨z, hz, e⟩ := hy
    rw [holLeftTranslationInjective G e] at hz
    exact Subgroup.mem_center_iff.1 hz x
  · intro h
    have top : Subgroup.center G = ⊤ :=
      eq_top_iff.2 fun y _ => Subgroup.mem_center_iff.2 fun x => h x y
    have hL := inter_eq_left G
    have hR := inter_eq_right G
    rw [top, ← MonoidHom.range_eq_map] at hL hR
    exact hL.symm.trans hR

theorem inter_eq_bot_iff : L ⊓ R = ⊥ ↔ Subgroup.center G = ⊥ := by
  rw [inter_eq_left]
  exact Subgroup.map_eq_bot_iff_of_injective _ (holLeftTranslationInjective G)

/-- `ρ(g) = Θ(g⁻¹, c_g)`. -/
theorem right_eq_theta (g : G) :
    rho g = holAffineRepresentation G ⟨g⁻¹, MulAut.conj g⟩ :=
  holRightAsLeftInner G g

theorem preimage_right : ((R).comap (holAffineRepresentation G) : Set (HolomorphGroup G)) =
    Set.range fun g : G => (⟨g⁻¹, MulAut.conj g⟩ : HolomorphGroup G) := by
  ext u
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, holAffineRepresentationInjective G ((right_eq_theta G g).symm.trans hg)⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, right_eq_theta G g⟩

/-- `u` commutes with the base exactly when `Θ(u)` commutes with `L`. -/
theorem centralizer_base :
    Subgroup.centralizer ((SemidirectProduct.inl : G →* HolomorphGroup G).range :
      Set (HolomorphGroup G)) = (R).comap (holAffineRepresentation G) := by
  have base (g : G) : holAffineRepresentation G (SemidirectProduct.inl g) = lam g := by
    ext x; rfl
  ext u
  rw [Subgroup.mem_comap, ← centralizer_left, Subgroup.mem_centralizer_iff,
    Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨g, rfl⟩
    rw [← base, ← map_mul, ← map_mul, h _ ⟨g, rfl⟩]
  · rintro h _ ⟨g, rfl⟩
    apply holAffineRepresentationInjective G
    rw [map_mul, map_mul, base, h _ ⟨g, rfl⟩]

/-- The three parts of `grp.products.centraliser-of-regular-representation`. -/
structure Statement : Prop where
  centralizer_left : Subgroup.centralizer (L : Set (Equiv.Perm G)) = R
  centralizer_right : Subgroup.centralizer (R : Set (Equiv.Perm G)) = L
  inter_eq_left : L ⊓ R = (Subgroup.center G).map lam
  inter_eq_right : L ⊓ R = (Subgroup.center G).map rho
  left_eq_right : L = R ↔ ∀ x y : G, x * y = y * x
  inter_trivial : L ⊓ R = ⊥ ↔ Subgroup.center G = ⊥
  right_as_left_inner : ∀ g, rho g = lam g⁻¹ * holInnerPermutation G g
  left_as_right_inner : ∀ g, lam g = rho g⁻¹ * holInnerPermutation G g
  inner_as_left_right : ∀ g, holInnerPermutation G g = lam g * rho g
  right_eq_theta : ∀ g, rho g = holAffineRepresentation G ⟨g⁻¹, MulAut.conj g⟩
  right_le_holomorph : R ≤ (holAffineRepresentation G).range
  preimage_right : ((R).comap (holAffineRepresentation G) : Set (HolomorphGroup G)) =
    Set.range fun g : G => (⟨g⁻¹, MulAut.conj g⟩ : HolomorphGroup G)
  centralizer_base : Subgroup.centralizer ((SemidirectProduct.inl : G →* HolomorphGroup G).range :
    Set (HolomorphGroup G)) = (R).comap (holAffineRepresentation G)

/-- Certifies
`grp.products.centraliser-of-regular-representation.proof-determined-by-image-of-identity`. -/
theorem determinedByImageOfIdentity : Statement G where
  centralizer_left := centralizer_left G
  centralizer_right := centralizer_right G
  inter_eq_left := inter_eq_left G
  inter_eq_right := inter_eq_right G
  left_eq_right := left_eq_right_iff G
  inter_trivial := inter_eq_bot_iff G
  right_as_left_inner := holRightAsLeftInner G
  left_as_right_inner := holLeftAsRightInner G
  inner_as_left_right := holInnerAsLeftRight G
  right_eq_theta := right_eq_theta G
  right_le_holomorph := by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, (right_eq_theta G g).symm⟩
  preimage_right := preimage_right G
  centralizer_base := centralizer_base G

end Arche.Lessons.GroupProofs.ProductsSemidirect1.RegularCentraliser
