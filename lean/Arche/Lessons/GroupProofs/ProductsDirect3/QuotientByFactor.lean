import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

set_option autoImplicit false

/-!
# The quotient by a direct factor, and the normal subgroups of a factor
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect3.QuotientByFactor

variable {G : Type*} [Group G]

/-- `G` is the internal direct product of `H` and `K`: both are normal, every element is a product
`h k`, and they meet only in the identity. -/
structure IsInternalProduct (H K : Subgroup G) : Prop where
  left_normal : H.Normal
  right_normal : K.Normal
  product : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g
  meet : H ⊓ K = ⊥

variable {H K : Subgroup G}

theorem IsInternalProduct.commute (D : IsInternalProduct H K) {h k : G} (hh : h ∈ H)
    (hk : k ∈ K) : h * k = k * h :=
  Subgroup.commute_of_normal_of_disjoint H K D.left_normal D.right_normal
    (disjoint_iff.2 D.meet) h k hh hk

theorem IsInternalProduct.symm (D : IsInternalProduct H K) : IsInternalProduct K H where
  left_normal := D.right_normal
  right_normal := D.left_normal
  product g := by
    obtain ⟨h, hh, k, hk, e⟩ := D.product g
    exact ⟨k, hk, h, hh, by rw [← D.commute hh hk, e]⟩
  meet := by rw [inf_comm, D.meet]

/-- The multiplication map `μ : H × K → G` as an isomorphism. -/
noncomputable def mulIso (D : IsInternalProduct H K) : H × K ≃* G :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun p : H × K => (p.1 : G) * p.2) fun p q => by
      change (p.1 : G) * q.1 * (p.2 * q.2) = p.1 * p.2 * (q.1 * q.2)
      rw [mul_assoc, ← mul_assoc (q.1 : G), D.commute q.1.2 p.2.2]
      simp only [mul_assoc])
    ⟨(injective_iff_map_eq_one _).2 fun p e => by
      have e' : (p.1 : G) * p.2 = 1 := e
      have h1 : (p.1 : G) = (p.2 : G)⁻¹ := eq_inv_of_mul_eq_one_left e'
      have hp : (p.1 : G) = 1 := by
        have : (p.1 : G) ∈ H ⊓ K := ⟨p.1.2, h1 ▸ K.inv_mem p.2.2⟩
        rwa [D.meet, Subgroup.mem_bot] at this
      rw [hp, one_mul] at e'
      exact Prod.ext (Subtype.ext hp) (Subtype.ext e'),
    fun g => by
      obtain ⟨h, hh, k, hk, e⟩ := D.product g
      exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), e⟩⟩

/-- `π_K` is `μ⁻¹` followed by the second coordinate. -/
noncomputable def proj (D : IsInternalProduct H K) : G →* K :=
  (MonoidHom.snd H K).comp (mulIso D).symm.toMonoidHom

theorem proj_mul (D : IsInternalProduct H K) (h : H) (k : K) : proj D (h * k) = k :=
  congrArg Prod.snd ((mulIso D).symm_apply_apply (h, k))

theorem proj_surjective (D : IsInternalProduct H K) : Function.Surjective (proj D) := fun k =>
  ⟨(1 : H) * k, proj_mul D 1 k⟩

theorem proj_ker (D : IsInternalProduct H K) : (proj D).ker = H := by
  ext g
  obtain ⟨h, hh, k, hk, rfl⟩ := D.product g
  rw [MonoidHom.mem_ker, proj_mul D ⟨h, hh⟩ ⟨k, hk⟩]
  constructor
  · intro e
    rw [show k = 1 from congrArg Subtype.val e, mul_one]
    exact hh
  · intro hg
    have : k ∈ H ⊓ K := ⟨(H.mul_mem_cancel_left hh).1 hg, hk⟩
    rw [D.meet, Subgroup.mem_bot] at this
    exact Subtype.ext this

/-- Conjugating by `h k` moves an element of `H` only by `h`. -/
theorem normal_of_factor (D : IsInternalProduct H K) {N : Subgroup G} (le : N ≤ H)
    (normal : (N.subgroupOf H).Normal) : N.Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := D.product g
  have fixed : k * n * k⁻¹ = n := by rw [← D.commute (le hn) hk, mul_inv_cancel_right]
  have move : h * k * n * (h * k)⁻¹ = h * n * h⁻¹ := by
    calc h * k * n * (h * k)⁻¹ = h * (k * n * k⁻¹) * h⁻¹ := by group
      _ = h * n * h⁻¹ := by rw [fixed]
  rw [move]
  exact normal.conj_mem ⟨n, le hn⟩ hn ⟨h, hh⟩

/-- Certifies `grp.products.direct-factor-quotient.proof-projection-kernel`: the map `h k ↦ k` is a
surjective homomorphism `G → K` with kernel `H` and induces `G ⧸ H ≃* K`; the same with the factors
exchanged; and a normal subgroup of a factor is normal in `G`. -/
theorem quotient_by_factor (D : IsInternalProduct H K) :
    (∃ π : G →* K, (∀ (h : H) (k : K), π (h * k) = k) ∧ Function.Surjective π ∧ π.ker = H ∧
      ∃ _ : H.Normal, ∃ e : G ⧸ H ≃* K, ∀ g : G, e g = π g) ∧
    (∃ π : G →* H, (∀ (h : H) (k : K), π (h * k) = h) ∧ Function.Surjective π ∧ π.ker = K ∧
      ∃ _ : K.Normal, ∃ e : G ⧸ K ≃* H, ∀ g : G, e g = π g) ∧
    (∀ N ≤ H, (N.subgroupOf H).Normal → N.Normal) ∧
    (∀ N ≤ K, (N.subgroupOf K).Normal → N.Normal) := by
  have quotient {A B : Subgroup G} (E : IsInternalProduct A B) :
      ∃ _ : A.Normal, ∃ e : G ⧸ A ≃* B, ∀ g : G, e g = proj E g := by
    let := E.left_normal
    exact ⟨E.left_normal, (QuotientGroup.quotientMulEquivOfEq (proj_ker E).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (proj E) (proj_surjective E)), fun _ => rfl⟩
  refine ⟨⟨proj D, proj_mul D, proj_surjective D, proj_ker D, quotient D⟩,
    ⟨proj D.symm, fun h k => ?_, proj_surjective D.symm, proj_ker D.symm, quotient D.symm⟩,
    fun N le n => normal_of_factor D le n, fun N le n => normal_of_factor D.symm le n⟩
  rw [D.commute h.2 k.2]
  exact proj_mul D.symm k h

end Arche.Lessons.GroupProofs.ProductsDirect3.QuotientByFactor
