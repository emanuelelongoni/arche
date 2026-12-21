import Mathlib

namespace Arche.Lessons.Actions.GraphStabiliser
variable {G : Type*} [Group G] (H K : Subgroup G)

@[instance_reducible] def twoSided : MulAction (H × K) G where
  smul p x := p.1.val * x * p.2.val⁻¹
  one_smul x := by change (1 : G) * x * 1⁻¹ = x; simp
  mul_smul p q x := by
    change (p.1.val * q.1.val) * x * (p.2.val * q.2.val)⁻¹ =
      p.1.val * (q.1.val * x * q.2.val⁻¹) * p.2.val⁻¹
    group

def fixed (g : G) : Subgroup (H × K) :=
  letI := twoSided H K
  MulAction.stabilizer (H × K) g

def overlap (g : G) : Subgroup G :=
  H ⊓ K.comap (MulAut.conj g).symm.toMonoidHom

-- grp.actions.two-sided-stabiliser.proof-solve-the-fixing-equation
theorem graph (g : G) (p : H × K) :
    p ∈ fixed H K g ↔ p.1.val ∈ overlap H K g ∧ g⁻¹ * p.1.val * g = p.2.val := by
  change p.1.val * g * p.2.val⁻¹ = g ↔
    (p.1.val ∈ H ∧ g⁻¹ * p.1.val * g ∈ K) ∧ _
  constructor
  · intro he
    have eq : g⁻¹ * p.1.val * g = p.2.val := by
      calc
        _ = g⁻¹ * (p.1.val * g * p.2.val⁻¹) * p.2.val := by group
        _ = _ := by rw [he]; group
    exact ⟨⟨p.1.property, eq.symm ▸ p.2.property⟩, eq⟩
  · rintro ⟨_, eq⟩
    rw [← eq]
    group

def project (g : G) : fixed H K g ≃* overlap H K g where
  toFun p := ⟨p.val.1.val, ((graph H K g p.val).mp p.property).1⟩
  invFun x :=
    let p : H × K := (⟨x.val, x.property.1⟩, ⟨g⁻¹ * x.val * g, x.property.2⟩)
    ⟨p, (graph H K g p).mpr ⟨x.property, rfl⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext ((graph H K g p.val).mp p.property).2))
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem graphMultiplication (g : G) (x y : overlap H K g) :
    (project H K g).symm (x * y) = (project H K g).symm x * (project H K g).symm y := by
  apply Subtype.ext
  refine Prod.ext rfl (Subtype.ext ?_)
  change g⁻¹ * (x.val * y.val) * g = (g⁻¹ * x.val * g) * (g⁻¹ * y.val * g)
  group

end Arche.Lessons.Actions.GraphStabiliser
