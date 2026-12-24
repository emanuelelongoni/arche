import Mathlib

namespace Arche.Lessons.Cosets.OverlapConjugacy

variable {G : Type*} [Group G] (H K : Subgroup G)

-- Work inside H, so that conjugacy and the index refer to the correct group.
def overlap (g : G) : Subgroup H :=
  K.comap ((MulAut.conj g).symm.toMonoidHom.comp H.subtype)

theorem conjugate (g : G) (a : H) (b : K) :
    overlap H K (a.val * g * b.val) = (overlap H K g).map (MulAut.conj a).toMonoidHom := by
  ext x
  rw [Subgroup.mem_map_equiv]
  change (a.val * g * b.val)⁻¹ * x.val * (a.val * g * b.val) ∈ K ↔
    g⁻¹ * (a.val⁻¹ * x.val * a.val) * g ∈ K
  have hb : ∀ z : G, b.val⁻¹ * z * b.val ∈ K ↔ z ∈ K := by
    intro z
    constructor
    · intro he
      simpa [mul_assoc] using K.mul_mem b.property (K.mul_mem he (K.inv_mem b.property))
    · exact fun hz => K.mul_mem (K.mul_mem (K.inv_mem b.property) hz) b.property
  rw [← hb (g⁻¹ * _ * g)]
  group

private def sendCosets {L M : Subgroup H} (f : H ≃* H) (hf : L.map f.toMonoidHom = M) :
    H ⧸ L ≃ H ⧸ M where
  toFun := Quotient.map' f (by
    intro x y he
    apply QuotientGroup.leftRel_apply.mpr
    rw [← hf]
    exact ⟨_, QuotientGroup.leftRel_apply.mp he, by simp⟩)
  invFun := Quotient.map' f.symm (by
    intro x y he
    have mem := QuotientGroup.leftRel_apply.mp he
    rw [← hf, Subgroup.mem_map_equiv] at mem
    exact QuotientGroup.leftRel_apply.mpr (by simpa using mem))
  left_inv c := Quotient.inductionOn' c fun x => by
    change QuotientGroup.mk (f.symm (f x)) = QuotientGroup.mk x
    rw [f.symm_apply_apply]
  right_inv c := Quotient.inductionOn' c fun x => by
    change QuotientGroup.mk (f (f.symm x)) = QuotientGroup.mk x
    rw [f.apply_symm_apply]

theorem invariants (g : G) (a : H) (b : K) :
    Cardinal.mk (overlap H K (a.val * g * b.val)) = Cardinal.mk (overlap H K g) ∧
    Cardinal.mk (H ⧸ overlap H K (a.val * g * b.val)) = Cardinal.mk (H ⧸ overlap H K g) := by
  rw [conjugate]
  exact ⟨Cardinal.mk_congr (MulEquiv.subgroupMap (MulAut.conj a) (overlap H K g)).symm.toEquiv,
    Cardinal.mk_congr (sendCosets H (MulAut.conj a) rfl).symm⟩

end Arche.Lessons.Cosets.OverlapConjugacy
