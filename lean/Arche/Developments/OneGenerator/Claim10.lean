import Arche.Lessons.First.W6Modules.Numbers
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim10

/-!
Certificate for the claim `m10` of `dev.mod.first.cyclic.one-element`, stated in the section
"When is the quotient a ring?". `Module K M` is the type of all structures of a vector space over the
field `K` on the abelian group `M`.
-/

open Arche.Lessons.First.W6Modules

/-- The claim `m10`. -/
theorem certificate :
    -- for a left ideal `I`, the coset of `rs` depends only on the cosets of `r` and `s` exactly when
    -- `as` lies in `I` for all `a` in `I` and `s` in `R`
    (∀ (R : Type*) [Ring R] (I : Submodule R R),
      (∀ r r' s s' : R, (Submodule.Quotient.mk r : R ⧸ I) = Submodule.Quotient.mk r' →
        (Submodule.Quotient.mk s : R ⧸ I) = Submodule.Quotient.mk s' →
        (Submodule.Quotient.mk (r * s) : R ⧸ I) = Submodule.Quotient.mk (r' * s')) ↔
      ∀ a ∈ I, ∀ s : R, a * s ∈ I) ∧
    -- for a prime number `p` the ring `ℤ/p` is a field, and an abelian group killed by `p` is a vector
    -- space over it in exactly one way
    (∀ p : ℕ, p.Prime → IsField (ZMod p)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M], (∀ a : M, p • a = 0) →
      ∃ m : Module (ZMod p) M, ∀ m' : Module (ZMod p) M, m' = m) ∧
    -- and `p` kills `M/pM` for every abelian group `M`, where `pM` is the set of all `pa`
    (∀ (p : ℕ), p.Prime → ∀ (M : Type*) [AddCommGroup M],
      (∀ b : M, b ∈ (nsmulAddMonoidHom (α := M) p).range ↔ ∃ a : M, p • a = b) ∧
      ∀ a : M ⧸ (nsmulAddMonoidHom (α := M) p).range, p • a = 0) ∧
    -- and `ℚ/pℚ` has only the element `0`
    ∀ (p : ℕ), p.Prime → ∀ a : ℚ ⧸ (nsmulAddMonoidHom (α := ℚ) p).range, a = 0 := by
  refine ⟨fun R _ I => ⟨fun h a ha s => ?_, fun h r r' s s' hr hs => ?_⟩, fun p hp => ?_,
    fun p _ M _ h => ?_, fun p _ M _ => ⟨fun b => Iff.rfl, fun a => ?_⟩,
    fun p hp a => ?_⟩
  · have := h a 0 s s (by rwa [Submodule.Quotient.eq, sub_zero]) rfl
    rwa [zero_mul, Submodule.Quotient.eq, sub_zero] at this
  · rw [Submodule.Quotient.eq] at hr hs ⊢
    have e : r * s - r' * s' = (r - r') * s + r' * (s - s') := by noncomm_ring
    rw [e]
    exact I.add_mem (h _ hr s) (I.smul_mem r' hs)
  · have := Fact.mk hp
    exact Field.toIsField (ZMod p)
  · exact ⟨Numbers.residueModule fun a => by rw [natCast_zsmul, h],
      fun m' => Numbers.zmod_unique m' _⟩
  · obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [← QuotientAddGroup.mk_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨b, rfl⟩
  · -- every fraction `b` is `p` times `b/p`
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective a
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨b / p, ?_⟩
    change p • (b / p) = b
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hp0]

end Arche.Developments.OneGenerator.Claim10
