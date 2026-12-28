import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.IsCommutative

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsDirect2.CentralAutomorphisms

open scoped IsMulCommutative

variable {G H : Type*} [Group G] [Group H]

/-- The map `(g, h) ↦ (g f(h), h)`, a homomorphism because the values of `f` are central. -/
def shearHom (f : H →* Subgroup.center G) : G × H →* G × H where
  toFun p := (p.1 * (f p.2 : G), p.2)
  map_one' := by simp
  map_mul' := by
    rintro ⟨g, h⟩ ⟨g', h'⟩
    have move : (f h : G) * g' = g' * (f h : G) := (Subgroup.mem_center_iff.mp (f h).2 g').symm
    refine Prod.ext ?_ rfl
    calc g * g' * ((f (h * h') : Subgroup.center G) : G)
        = g * (g' * (f h : G)) * (f h' : G) := by
          rw [map_mul, Subgroup.coe_mul]; simp only [mul_assoc]
      _ = g * (f h : G) * (g' * (f h' : G)) := by rw [← move]; simp only [mul_assoc]

theorem shearHom_mul (f f' : H →* Subgroup.center G) (p : G × H) :
    shearHom f (shearHom f' p) = shearHom (f * f') p := by
  refine Prod.ext ?_ rfl
  change p.1 * (f' p.2 : G) * (f p.2 : G) = p.1 * ((f p.2 * f' p.2 : Subgroup.center G) : G)
  rw [mul_comm (f p.2), Subgroup.coe_mul, mul_assoc]

theorem shearHom_one (p : G × H) : shearHom (1 : H →* Subgroup.center G) p = p :=
  Prod.ext (mul_one p.1) rfl

/-- `φ_f` as an automorphism, with inverse `φ` of the pointwise inverse of `f`. -/
def shear (f : H →* Subgroup.center G) : MulAut (G × H) where
  __ := shearHom f
  invFun := shearHom f⁻¹
  left_inv p := by
    change shearHom f⁻¹ (shearHom f p) = p
    rw [shearHom_mul, inv_mul_cancel, shearHom_one]
  right_inv p := by
    change shearHom f (shearHom f⁻¹ p) = p
    rw [shearHom_mul, mul_inv_cancel, shearHom_one]

/-- `f ↦ φ_f` as a homomorphism from the abelian group `Hom(H, Z(G))`, with its pointwise product,
to the automorphism group. -/
def shearMap : (H →* Subgroup.center G) →* MulAut (G × H) where
  toFun := shear
  map_one' := MulEquiv.ext shearHom_one
  map_mul' f f' := MulEquiv.ext fun p => (shearHom_mul f f' p).symm

/-- `grp.products.central-automorphisms-of-product.proof-check-directly`: the theorem on central
automorphisms, all parts. -/
theorem central_automorphisms :
    -- the formula for `φ_f`; `shearMap f` is an automorphism by its type
    (∀ (f : H →* Subgroup.center G) (g : G) (h : H), shearMap f (g, h) = (g * (f h : G), h)) ∧
    -- `Hom(H, Z(G))` has the pointwise product, which is commutative
    (∀ (f f' : H →* Subgroup.center G) (h : H), (f * f') h = f h * f' h) ∧
    (∀ f f' : H →* Subgroup.center G, f * f' = f' * f) ∧
    -- `f ↦ φ_f` is a homomorphism by its type, and injective
    Function.Injective (shearMap (G := G) (H := H)) ∧
    -- the behaviour on the two factors
    (∀ (f : H →* Subgroup.center G) (g : G), shearMap f (g, 1) = (g, 1)) ∧
    (∀ f : H →* Subgroup.center G,
      shearMap f '' {p | p.1 = 1} = Set.range fun h : H => ((f h : G), h)) ∧
    -- `φ_f` is of the form `α × β` only when `f` is trivial
    (∀ (f : H →* Subgroup.center G) (α : MulAut G) (β : MulAut H),
      (∀ g h, shearMap f (g, h) = (α g, β h)) → f = 1) ∧
    -- the same with the factors exchanged
    (∀ k : G →* Subgroup.center H, ∃ ψ : MulAut (G × H), ∀ g h, ψ (g, h) = (g, (k g : H) * h)) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, mul_comm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro f hf
    ext h
    have key : shearMap f ((1 : G), h) = (1, h) := by rw [hf]; rfl
    have entry : (1 : G) * (f h : G) = 1 := congrArg Prod.fst key
    simpa using entry
  · intro f g
    refine Prod.ext ?_ rfl
    change g * ((f 1 : Subgroup.center G) : G) = g
    rw [map_one, Subgroup.coe_one, mul_one]
  · intro f
    ext p
    constructor
    · rintro ⟨⟨g, h⟩, rfl, rfl⟩
      exact ⟨h, Prod.ext (one_mul _).symm rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨(1, h), rfl, Prod.ext (one_mul _) rfl⟩
  · intro f α β hf
    ext h
    -- `α × β` keeps `1 × H`, so the graph of `f` lies in `1 × H`
    have key : (1 : G) * (f h : G) = α 1 := congrArg Prod.fst (hf 1 h)
    simpa using key
  · intro k
    refine ⟨(MulEquiv.prodComm.trans (shear k)).trans MulEquiv.prodComm, fun g h => ?_⟩
    refine Prod.ext rfl ?_
    exact Subgroup.mem_center_iff.mp (k g).2 h

end Arche.Lessons.GroupProofs.ProductsDirect2.CentralAutomorphisms
