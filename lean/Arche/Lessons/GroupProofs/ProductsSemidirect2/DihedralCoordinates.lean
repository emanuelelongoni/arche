import Arche.Lessons.GroupProofs.ProductsSemidirect2.Polygon
import Arche.Lessons.GroupProofs.ProductsSemidirect2.Shared

/-!
`D_n ≅ C_n ⋊₋₁ C_2` by a map out of the external product. Here `D n` is the group of the symmetries
of the regular `n`-gon in the plane, `v x` is the vertex with label `x : ℤ/n`, and `P n` is
`C_n ⋊₋₁ C_2`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect2.DihedralCoordinates

open Arche.Lessons.Products.DihedralRecognition Multiplicative Shared
  ProductsSemidirect2.Polygon

variable {n : ℕ} [NeZero n]

/-- The homomorphism `θ(i, j) = r ^ i s ^ j`. -/
noncomputable def theta (hn : 3 ≤ n) : P n →* D n :=
  pairHom n r s (relations hn).1 (relations hn).2.1 (relations hn).2.2

theorem theta_apply (hn : 3 ≤ n) (i : ZMod n) (j : ZMod 2) :
    theta hn ⟨ofAdd i, ofAdd j⟩ = r ^ i.val * s ^ j.val := by
  rw [theta, pairHom_apply, powers_val, reflection_val]

/-- `r ^ i s ^ j` sends the label `0` to `i`. -/
theorem word_v_zero (i j : ℕ) : ((r : D n) ^ i * s ^ j).1 (v (0 : ZMod n)) = v (i : ZMod n) := by
  have fix : ((s : D n) ^ j).1 (v (0 : ZMod n)) = v (0 : ZMod n) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ']
      change (s : D n).1 (((s : D n) ^ j).1 (v (0 : ZMod n))) = _
      rw [ih, s_v, neg_zero]
  change ((r : D n) ^ i).1 (((s : D n) ^ j).1 (v (0 : ZMod n))) = _
  rw [fix, pow_v, zero_add]

/-- The kernel is trivial, by looking at the label `0`. -/
theorem theta_injective (hn : 3 ≤ n) : Function.Injective (theta hn) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  refine eq_bot_iff.2 fun u hu => ?_
  obtain ⟨i, j⟩ := u
  have e : (r : D n) ^ i.toAdd.val * s ^ j.toAdd.val = 1 := (theta_apply hn i.toAdd j.toAdd).symm.trans hu
  have at0 : v ((i.toAdd.val : ℕ) : ZMod n) = v (0 : ZMod n) := by rw [← word_v_zero _ j.toAdd.val, e]; rfl
  have i0 : i.toAdd = 0 := by rw [← ZMod.natCast_zmod_val i.toAdd]; exact v_injective at0
  rw [i0, ZMod.val_zero, pow_zero, one_mul] at e
  rcases bits j with rfl | rfl
  · exact Subgroup.mem_bot.2 (SemidirectProduct.ext (toAdd.injective i0) rfl)
  · exact (s_ne_one hn (by rwa [toAdd_ofAdd, show (1 : ZMod 2).val = 1 by decide, pow_one] at e)).elim

/-- Both groups have `2n` elements. -/
theorem theta_bijective (hn : 3 ≤ n) : Function.Bijective (theta hn) := by
  have : Finite (D n) := Nat.finite_of_card_ne_zero (by rw [card_D hn]; omega)
  exact (Nat.bijective_iff_injective_and_card _).2
    ⟨theta_injective hn, by rw [card_P, card_D hn]⟩

noncomputable def thetaEquiv (hn : 3 ≤ n) : P n ≃* D n := MulEquiv.ofBijective _ (theta_bijective hn)

/-- Certifies
`grp.products.dihedral-as-semidirect.proof-map-out-of-the-external-product`, which proves
`grp.products.finite-dihedral-semidirect-coordinates`. -/
theorem mapOutOfTheExternalProduct (hn : 3 ≤ n) :
    -- `r` and `s` on the labels of the vertices; a symmetry is determined by its action on them
    (∀ x : ZMod n, (r : D n).1 (v x) = v (x + 1)) ∧ (∀ x : ZMod n, (s : D n).1 (v x) = v (-x)) ∧
    (∀ g h : D n, (∀ x : ZMod n, g.1 (v x) = h.1 (v x)) → g = h) ∧
    -- the isomorphism `(i, j) ↦ r ^ i s ^ j`
    (∃ θ : P n ≃* D n, ∀ (i : ZMod n) (j : ZMod 2),
      θ ⟨ofAdd i, ofAdd j⟩ = r ^ i.val * s ^ j.val) ∧
    -- the rotations are normal of index two, and `⟨s⟩` is a complement
    (Subgroup.zpowers (r : D n)).Normal ∧ (Subgroup.zpowers (r : D n)).index = 2 ∧
    (Subgroup.zpowers (r : D n)).IsComplement' (Subgroup.zpowers s) ∧
    -- the multiplication in the coordinates `(i, j)`
    (∀ (i k : ZMod n) (j l : ZMod 2), (⟨ofAdd i, ofAdd j⟩ : P n) * ⟨ofAdd k, ofAdd l⟩ =
      ⟨ofAdd (i + (-1) ^ j.val * k), ofAdd (j + l)⟩) := by
  have t := transport (thetaEquiv hn)
  have hl : ((thetaEquiv hn).toMonoidHom.comp SemidirectProduct.inl).range = Subgroup.zpowers r :=
    pairHom_inl _ _ _ _ (relations hn).2.2
  have hr : ((thetaEquiv hn).toMonoidHom.comp SemidirectProduct.inr).range = Subgroup.zpowers s :=
    pairHom_inr _ _ _ _ (relations hn).2.2
  have card_s : Nat.card (Subgroup.zpowers (s : D n)) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by rw [pow_two]; exact (relations hn).2.1) (s_ne_one hn)
  rw [hl, hr] at t
  exact ⟨r_v, s_v, fun _ _ => ext_v hn, ⟨thetaEquiv hn, theta_apply hn⟩, t.1,
    t.2.symm.index_eq_card.trans card_s, t.2, P_mul⟩

end Arche.Lessons.GroupProofs.ProductsSemidirect2.DihedralCoordinates
