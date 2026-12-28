import Mathlib.NumberTheory.Wilson

set_option autoImplicit false

namespace Arche.Developments.MoreThanTwo.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.cancel.square-roots.more-than-two`, stated in the
problem "A product of all hours".
-/

/-- The claim `m6`, with the form that the problem gives to its first part: `p` divides
`1 · 2 ⋯ (p - 1) + 1`. -/
theorem certificate :
    (∀ p : ℕ, [Fact p.Prime] → ∏ x ∈ Finset.univ.erase (0 : ZMod p), x = -1) ∧
    (∀ p : ℕ, p.Prime → p ∣ (p - 1).factorial + 1) ∧
    ∏ u : (ZMod 8)ˣ, u = 1 := by
  refine ⟨fun p _ => ?_, fun p hp => ?_, by decide⟩
  · have h := congrArg Units.val (FiniteField.prod_univ_units_id_eq_neg_one (K := ZMod p))
    rw [Units.coe_prod, Units.val_neg, Units.val_one] at h
    rw [← h]
    symm
    refine Finset.prod_bij (fun u _ => (u : ZMod p)) (fun u _ => by simp)
      (fun u _ v _ huv => Units.ext huv) (fun x hx => ?_) (fun _ _ => rfl)
    exact ⟨Units.mk0 x (Finset.ne_of_mem_erase hx), Finset.mem_univ _, rfl⟩
  · have : Fact p.Prime := ⟨hp⟩
    rw [← CharP.cast_eq_zero_iff (ZMod p) p]
    push_cast
    rw [ZMod.wilsons_lemma, neg_add_cancel]

end Arche.Developments.MoreThanTwo.Claim6
