import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace Arche.Developments.WhatIsReached.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.spaces.span.what-is-reached`: how many ways there are to
write a vector of `U + W` as `u + w`. The sum `U + W` is `U ⊔ W` in Mathlib. A line through 0 is a
subspace of dimension 1.
-/

/-- The ways to write `v` as `u + w` with `u` in `U` and `w` in `W`. -/
def Ways {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V) (v : V) :
    Type _ :=
  {p : U × W // (p.1 : V) + p.2 = v}

/-- Moving `d` across: from one way `(u, w)`, every `d` in both subspaces makes the way
`(u + d, w - d)`, and each way comes from exactly one `d`. -/
def waysEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {U W : Submodule K V} {v : V}
    (p : Ways U W v) : (U ⊓ W : Submodule K V) ≃ Ways U W v where
  toFun d := ⟨(⟨p.1.1 + d, add_mem p.1.1.2 d.2.1⟩, ⟨p.1.2 - d, sub_mem p.1.2.2 d.2.2⟩), by
    have := p.2
    simpa [add_add_sub_cancel] using this⟩
  invFun q := ⟨q.1.1 - p.1.1, sub_mem q.1.1.2 p.1.1.2, by
    have h : (q.1.1 : V) - p.1.1 = p.1.2 - q.1.2 := by
      rw [sub_eq_sub_iff_add_eq_add, q.2, add_comm, p.2]
    rw [h]
    exact sub_mem p.1.2.2 q.1.2.2⟩
  left_inv d := by
    ext
    simp
  right_inv q := by
    have h : (p.1.1 : V) + p.1.2 = q.1.1 + q.1.2 := p.2.trans q.2.symm
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · simp
    · change (p.1.2 : V) - (q.1.1 - p.1.1) = q.1.2
      rw [sub_sub_eq_add_sub, add_comm, h, add_sub_cancel_left]

/-- Two different lines through 0 in the plane `K ^ 2` meet only in 0 and span the plane. -/
theorem isCompl_of_lines {K : Type*} [Field K] {U W : Submodule K (Fin 2 → K)}
    (hU : Module.finrank K U = 1) (hW : Module.finrank K W = 1) (h : U ≠ W) : IsCompl U W := by
  have hinf : U ⊓ W = ⊥ := by
    by_contra hne
    have hpos : 0 < Module.finrank K (U ⊓ W : Submodule K (Fin 2 → K)) :=
      Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.1 h0)
    have h1 : U ⊓ W = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have h2 : U ⊓ W = W := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
    exact h (h1.symm.trans h2)
  have hsup : U ⊔ W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hs := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hinf, finrank_bot, hU, hW] at hs
    rw [Module.finrank_fin_fun]
    omega
  exact ⟨disjoint_iff.2 hinf, codisjoint_iff.2 hsup⟩

/-- The claim `m4`. -/
theorem certificate :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V),
      -- two ways to write the same vector differ by a vector that lies in both subspaces
      (∀ u ∈ U, ∀ u' ∈ U, ∀ w ∈ W, ∀ w' ∈ W, u + w = u' + w' →
        u - u' = w' - w ∧ u - u' ∈ U ∧ u - u' ∈ W) ∧
      -- a vector in both can be moved across, and the parts stay in their subspaces
      (∀ u ∈ U, ∀ w ∈ W, ∀ d ∈ U ⊓ W, u + w = (u + d) + (w - d) ∧ u + d ∈ U ∧ w - d ∈ W) ∧
      -- for each vector of `U + W`, and each way `p` to write it, moving across is a one-to-one
      -- correspondence between the vectors in both subspaces and all the ways
      (∀ v ∈ U ⊔ W, Nonempty (Ways U W v) ∧ ∀ p : Ways U W v,
        ∃ f : (U ⊓ W : Submodule K V) ≃ Ways U W v,
          ∀ d, ((f d).1.1 : V) = p.1.1 + d ∧ ((f d).1.2 : V) = p.1.2 - d)) ∧
    -- two different lines through 0 in the plane are complements of each other
    (∀ (K : Type*) [Field K] (U W : Submodule K (Fin 2 → K)),
      Module.finrank K U = 1 → Module.finrank K W = 1 → U ≠ W → IsCompl U W) := by
  refine ⟨fun K V _ _ _ U W => ⟨?_, ?_, ?_⟩, fun K _ U W hU hW h => isCompl_of_lines hU hW h⟩
  · intro u hu u' hu' w hw w' hw' h
    have e : u - u' = w' - w := by
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    exact ⟨e, sub_mem hu hu', e ▸ sub_mem hw' hw⟩
  · intro u hu w hw d hd
    exact ⟨(add_add_sub_cancel u w d).symm, add_mem hu hd.1, sub_mem hw hd.2⟩
  · intro v hv
    obtain ⟨u, hu, w, hw, h⟩ := Submodule.mem_sup.1 hv
    exact ⟨⟨⟨(⟨u, hu⟩, ⟨w, hw⟩), h⟩⟩, fun p => ⟨waysEquiv p, fun d => ⟨rfl, rfl⟩⟩⟩

end Arche.Developments.WhatIsReached.Claim4
