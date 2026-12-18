import Mathlib.Algebra.Group.Subgroup.Lattice

set_option autoImplicit false

namespace Arche.Lessons.Cosets.ProductFibreInverse

variable {G : Type*} [Group G]

/-- `grp.cosets.product-fibre-inverse`. The pairs in H × K whose product is hk. -/
def Fibre (H K : Subgroup G) (h : H) (k : K) : Type _ :=
  {p : H × K // (p.1 : G) * p.2 = h * k}

variable {H K : Subgroup G}

/-- Step forward of `grp.cosets.product-fibre-inverse.proof-both-compositions`:
x ↦ (hx, x⁻¹k) lands in the fibre. -/
def forward (h : H) (k : K) (x : ↥(H ⊓ K)) : Fibre H K h k :=
  ⟨(⟨(h : G) * x, H.mul_mem h.property x.property.1⟩,
    ⟨(x : G)⁻¹ * k, K.mul_mem (K.inv_mem x.property.2) k.property⟩), by
    change (h : G) * x * ((x : G)⁻¹ * k) = h * k
    rw [mul_assoc, mul_inv_cancel_left]⟩

/-- Step overlap: h'k' = hk gives h⁻¹h' = kk'⁻¹. -/
theorem overlap (h : H) (k : K) (p : Fibre H K h k) :
    (h : G)⁻¹ * p.val.1 = k * (p.val.2 : G)⁻¹ := by
  have onLeft : (h : G)⁻¹ * p.val.1 * p.val.2 = k := by
    rw [mul_assoc, p.property, inv_mul_cancel_left]
  exact eq_mul_inv_of_mul_eq onLeft

/-- Step backward: (h', k') ↦ h⁻¹h' lands in H ∩ K. -/
def backward (h : H) (k : K) (p : Fibre H K h k) : ↥(H ⊓ K) :=
  ⟨(h : G)⁻¹ * p.val.1,
    H.mul_mem (H.inv_mem h.property) p.val.1.property,
    (overlap h k p).symm ▸ K.mul_mem k.property (K.inv_mem p.val.2.property)⟩

/-- Step intersection-identity: h⁻¹(hx) = x. -/
theorem backward_forward (h : H) (k : K) (x : ↥(H ⊓ K)) :
    backward h k (forward h k x) = x := by
  apply Subtype.ext
  change (h : G)⁻¹ * ((h : G) * x) = x
  rw [inv_mul_cancel_left]

/-- Step fibre-identity: h(h⁻¹h') = h' and (h⁻¹h')⁻¹k = k'. -/
theorem forward_backward (h : H) (k : K) (p : Fibre H K h k) :
    forward h k (backward h k p) = p := by
  have first : (h : G) * ((h : G)⁻¹ * p.val.1) = p.val.1 := by
    rw [mul_inv_cancel_left]
  have second : ((h : G)⁻¹ * p.val.1)⁻¹ * k = (p.val.2 : G) := by
    calc
      ((h : G)⁻¹ * p.val.1)⁻¹ * k = (k * (p.val.2 : G)⁻¹)⁻¹ * k := by rw [overlap]
      _ = (p.val.2 : G) * (k : G)⁻¹ * k := by rw [mul_inv_rev, inv_inv]
      _ = p.val.2 := by rw [mul_assoc, inv_mul_cancel, mul_one]
  exact Subtype.ext (Prod.ext (Subtype.ext first) (Subtype.ext second))

/-- The parametrisation of the fibre with its named inverse. -/
def fibreEquiv (h : H) (k : K) : ↥(H ⊓ K) ≃ Fibre H K h k where
  toFun := forward h k
  invFun := backward h k
  left_inv := backward_forward h k
  right_inv := forward_backward h k

/-- `grp.cosets.product-fibre-inverse`, proved by
`grp.cosets.product-fibre-inverse.proof-both-compositions`. The formulas for both maps and both
composition identities, for arbitrary subgroups of an arbitrary group. -/
theorem fibre_inverse (H K : Subgroup G) (h : H) (k : K) :
    (∀ x : ↥(H ⊓ K), ((fibreEquiv h k x).val.1 : G) = h * x ∧
      ((fibreEquiv h k x).val.2 : G) = (x : G)⁻¹ * k) ∧
    (∀ p : Fibre H K h k, ((fibreEquiv h k).symm p : G) = (h : G)⁻¹ * p.val.1) ∧
    (∀ x : ↥(H ⊓ K), (fibreEquiv h k).symm (fibreEquiv h k x) = x) ∧
    (∀ p : Fibre H K h k, fibreEquiv h k ((fibreEquiv h k).symm p) = p) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, backward_forward h k, forward_backward h k⟩

end Arche.Lessons.Cosets.ProductFibreInverse
