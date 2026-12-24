import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Shared

open Pointwise

/-!
Lemmas for the certificates of `dev.grp.cosets.product-formula.ambiguity`. Two ways of writing one
element as `hgk` differ by an `x` in `H ∩ gKg⁻¹` that is passed from one factor to the other, past
`g`. So each element of `HgK` is written in as many ways as `H ∩ gKg⁻¹` has elements, and the pairs
`(h, k)` are counted by sorting them by their product. For `g = e` this is the count for `HK`.
-/

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- `x` lies in `gKg⁻¹` exactly when `g⁻¹xg` lies in `K`. -/
theorem mem_conj (K : Subgroup G) (g x : G) :
    x ∈ MulAut.conj g • K ↔ g⁻¹ * x * g ∈ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    exact e.symm ▸ hy
  · intro hx
    exact ⟨g⁻¹ * x * g, hx, show g * (g⁻¹ * x * g) * g⁻¹ = x by group⟩

/-- For `g = e` the conjugate `gKg⁻¹` is `K`. -/
theorem meet_one (H K : Subgroup G) : H ⊓ MulAut.conj (1 : G) • K = H ⊓ K := by
  ext x
  rw [Subgroup.mem_inf, mem_conj, inv_one, one_mul, mul_one, Subgroup.mem_inf]

/-- Sort the letters: `hgk = h'gk'` exactly when the second way comes from the first by passing an
`x` in `H ∩ gKg⁻¹` across, past `g`. -/
theorem same_product_iff {g h h' k k' : G} (hh : h ∈ H) (hh' : h' ∈ H) (hk : k ∈ K)
    (hk' : k' ∈ K) : h * g * k = h' * g * k' ↔
      ∃ x ∈ H ⊓ MulAut.conj g • K, h' = h * x ∧ k' = g⁻¹ * x⁻¹ * g * k := by
  constructor
  · intro e
    -- the letters of `H` on the left, those of `K` on the right, carried past `g`
    have sorted : h⁻¹ * h' = g * (k * k'⁻¹) * g⁻¹ := by
      calc h⁻¹ * h' = h⁻¹ * (h' * g * k') * k'⁻¹ * g⁻¹ := by group
        _ = h⁻¹ * (h * g * k) * k'⁻¹ * g⁻¹ := by rw [e]
        _ = g * (k * k'⁻¹) * g⁻¹ := by group
    refine ⟨h⁻¹ * h', ⟨H.mul_mem (H.inv_mem hh) hh', ?_⟩, by group, ?_⟩
    · rw [sorted]
      exact ⟨k * k'⁻¹, K.mul_mem hk (K.inv_mem hk'), rfl⟩
    · rw [sorted]
      group
  · rintro ⟨x, -, rfl, rfl⟩
    group

/-- The ways of writing `y` as `hgk` with `h` in `H` and `k` in `K`. -/
abbrev Ways (H K : Subgroup G) (g y : G) : Type _ :=
  {p : H × K // (p.1 : G) * g * (p.2 : G) = y}

/-- Choose one way `(h, k)` of writing `y`. Then `x ↦ (hx, g⁻¹x⁻¹gk)` matches the elements of
`H ∩ gKg⁻¹` with the ways of writing `y`. -/
theorem ways_equiv {g y : G} (hy : ∃ h ∈ H, ∃ k ∈ K, y = h * g * k) :
    Nonempty (Ways H K g y ≃ ↥(H ⊓ MulAut.conj g • K)) := by
  obtain ⟨h, hh, k, hk, rfl⟩ := hy
  let f (x : ↥(H ⊓ MulAut.conj g • K)) : Ways H K g (h * g * k) :=
    ⟨(⟨h * x, H.mul_mem hh x.2.1⟩, ⟨g⁻¹ * (x : G)⁻¹ * g * k,
      K.mul_mem ((mem_conj K g _).1 (Subgroup.inv_mem _ x.2.2)) hk⟩),
      show h * x * g * (g⁻¹ * (x : G)⁻¹ * g * k) = h * g * k by group⟩
  refine ⟨(Equiv.ofBijective f ⟨fun x x' e => ?_, ?_⟩).symm⟩
  · -- different `x` give different `hx`
    have e : h * (x : G) = h * x' := congrArg (fun w => ((w.1.1 : H) : G)) e
    exact Subtype.ext (mul_left_cancel e)
  · rintro ⟨⟨⟨h', hh'⟩, ⟨k', hk'⟩⟩, e⟩
    obtain ⟨x, hx, rfl, rfl⟩ := (same_product_iff hh hh' hk hk').1 (Eq.symm e)
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The count: sort the `|H| |K|` pairs by their product. Each element of `HgK` receives
`|H ∩ gKg⁻¹|` of them. -/
theorem card_mul (H K : Subgroup G) (g : G) :
    Nat.card {y : G | ∃ h ∈ H, ∃ k ∈ K, y = h * g * k} * Nat.card ↥(H ⊓ MulAut.conj g • K) =
      Nat.card H * Nat.card K := by
  let D := {y : G | ∃ h ∈ H, ∃ k ∈ K, y = h * g * k}
  let f (p : H × K) : D := ⟨p.1 * g * p.2, p.1, p.1.2, p.2, p.2.2, rfl⟩
  have fibre (y : D) : Nonempty ({p : H × K // f p = y} ≃ ↥(H ⊓ MulAut.conj g • K)) := by
    obtain ⟨e⟩ := ways_equiv y.2
    exact ⟨(Equiv.subtypeEquivRight fun p => Subtype.ext_iff).trans e⟩
  have pairs : (H × K) ≃ D × ↥(H ⊓ MulAut.conj g • K) :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun y => (fibre y).some).trans (Equiv.sigmaEquivProd _ _))
  rw [← Nat.card_prod, ← Nat.card_prod]
  exact (Nat.card_congr pairs).symm

/-- The rule that `(h, k)` sends `g` to `hgk⁻¹` is an action of `H × K` on `G`: the inverse puts the
letters of `K` back in order. -/
abbrev twoSided (H K : Subgroup G) : MulAction (H × K) G where
  smul p g := p.1 * g * (p.2 : G)⁻¹
  one_smul g := show ((1 : H) : G) * g * ((1 : K) : G)⁻¹ = g by simp
  mul_smul p q g :=
    show ((p.1 * q.1 : H) : G) * g * ((p.2 * q.2 : K) : G)⁻¹ =
        p.1 * (q.1 * g * (q.2 : G)⁻¹) * (p.2 : G)⁻¹ by
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      group

end Arche.Developments.ProductFormulaAmbiguity.Shared
