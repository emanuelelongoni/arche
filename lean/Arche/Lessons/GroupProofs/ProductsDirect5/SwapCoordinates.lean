import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.MinimalAxioms

set_option autoImplicit false

/-!
# The direct product is commutative and associative up to isomorphism, by explicit maps
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect5.SwapCoordinates

/-- The product `G × H × K` of three factors, as a set of triples and not of nested pairs. -/
@[ext] structure Triple (G H K : Type*) where
  /-- the first entry -/
  one : G
  /-- the second entry -/
  two : H
  /-- the third entry -/
  three : K

variable {G H K : Type*} [Group G] [Group H] [Group K]

instance : Mul (Triple G H K) := ⟨fun x y => ⟨x.one * y.one, x.two * y.two, x.three * y.three⟩⟩
instance : One (Triple G H K) := ⟨⟨1, 1, 1⟩⟩
instance : Inv (Triple G H K) := ⟨fun x => ⟨x.one⁻¹, x.two⁻¹, x.three⁻¹⟩⟩

theorem triple_mul (g g' : G) (h h' : H) (k k' : K) :
    (⟨g, h, k⟩ * ⟨g', h', k'⟩ : Triple G H K) = ⟨g * g', h * h', k * k'⟩ := rfl

/-- Triples are multiplied entry by entry. -/
instance : Group (Triple G H K) := Group.ofLeftAxioms
  (fun _ _ _ => Triple.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _))
  (fun _ => Triple.ext (one_mul _) (one_mul _) (one_mul _))
  (fun _ => Triple.ext (inv_mul_cancel _) (inv_mul_cancel _) (inv_mul_cancel _))

/-- Part 1: the swap. -/
def swap : G × H ≃* H × G where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Part 2: moving the brackets. -/
def assoc : (G × H) × K ≃* G × (H × K) where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun p := ((p.1, p.2.1), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Part 2: dropping the brackets. -/
def flatten : (G × H) × K ≃* Triple G H K where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun t := ((t.one, t.two), t.three)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Part 3: a factor with one element. -/
def withTrivial (E : Type*) [Group E] [Subsingleton E] : G ≃* G × E where
  toFun g := (g, 1)
  invFun p := p.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_mul' _ _ := Prod.ext rfl (one_mul 1).symm

/-- Part 4: isomorphic factors. -/
def relabel {G₀ H₀ : Type*} [Group G₀] [Group H₀] (left : G ≃* G₀) (right : H ≃* H₀) :
    G × H ≃* G₀ × H₀ where
  toFun p := (left p.1, right p.2)
  invFun p := (left.symm p.1, right.symm p.2)
  left_inv _ := Prod.ext (left.symm_apply_apply _) (right.symm_apply_apply _)
  right_inv _ := Prod.ext (left.apply_symm_apply _) (right.apply_symm_apply _)
  map_mul' _ _ := Prod.ext (map_mul left _ _) (map_mul right _ _)

/-- Certifies `grp.products.product-commutative-associative.proof-swap-coordinates`: the maps of
parts 1 to 4 are isomorphisms; and for `G = H` the swap moves every pair with two different entries,
so it is not the identity when `G` has more than one element. -/
theorem commutative_associative :
    (∃ σ : G × H ≃* H × G, ∀ g h, σ (g, h) = (h, g)) ∧
    ((∃ τ : (G × H) × K ≃* G × (H × K), ∀ g h k, τ ((g, h), k) = (g, (h, k))) ∧
      ∃ τ : (G × H) × K ≃* Triple G H K, ∀ g h k, τ ((g, h), k) = ⟨g, h, k⟩) ∧
    (∀ (E : Type*) [Group E], (∀ x : E, x = 1) → ∃ e : G ≃* G × E, ∀ g, e g = (g, 1)) ∧
    (∀ {G₀ H₀ : Type*} [Group G₀] [Group H₀] (left : G ≃* G₀) (right : H ≃* H₀),
      ∃ e : G × H ≃* G₀ × H₀, ∀ g h, e (g, h) = (left g, right h)) ∧
    (∀ σ : G × G ≃* G × G, (∀ g h, σ (g, h) = (h, g)) →
      (∀ g h, g ≠ h → σ (g, h) ≠ (g, h)) ∧ ((∃ x y : G, x ≠ y) → σ ≠ MulEquiv.refl _)) := by
  refine ⟨⟨swap, fun _ _ => rfl⟩, ⟨⟨assoc, fun _ _ _ => rfl⟩, ⟨flatten, fun _ _ _ => rfl⟩⟩,
    fun E _ single => ?_, fun left right => ⟨relabel left right, fun _ _ => rfl⟩, fun σ hσ => ?_⟩
  · have : Subsingleton E := ⟨fun x y => (single x).trans (single y).symm⟩
    exact ⟨withTrivial E, fun _ => rfl⟩
  · have moves : ∀ g h, g ≠ h → σ (g, h) ≠ (g, h) := fun g h ne same =>
      ne (congrArg Prod.fst ((hσ g h).symm.trans same)).symm
    refine ⟨moves, ?_⟩
    rintro ⟨x, y, ne⟩ rfl
    exact moves x y ne rfl

end Arche.Lessons.GroupProofs.ProductsDirect5.SwapCoordinates
