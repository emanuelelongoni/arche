import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim11

/-!
Certificate for the claim `m11` of `dev.mod.first.cyclic.one-element`, stated in the problem
"The fractions, twice".
-/

/-- Finitely many fractions have a common denominator `q ≥ 1`, and all that they generate over `ℤ` are
integer multiples of `1/q`. -/
theorem common (S : Finset ℚ) : ∃ q : ℕ, 1 ≤ q ∧
    ∀ x ∈ Submodule.span ℤ (S : Set ℚ), ∃ k : ℤ, x = k / q := by
  have hq : (∏ x ∈ S, x.den) ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => x.den_nz
  have hq' : ((∏ x ∈ S, x.den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hq
  refine ⟨∏ x ∈ S, x.den, Nat.one_le_iff_ne_zero.2 hq, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Rat.den hx
    refine ⟨x.num * c, (eq_div_iff hq').2 ?_⟩
    have h := Rat.mul_den_eq_num x
    rw [hc]; push_cast
    rw [← mul_assoc, h]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, rfl⟩ := hy
    exact ⟨k + l, by push_cast; ring⟩
  | smul r x _ hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨r * k, by rw [zsmul_eq_mul]; push_cast; ring⟩

/-- The claim `m11`. -/
theorem certificate :
    -- no finite set of fractions generates `ℚ` over `ℤ`
    (∀ S : Finset ℚ, Submodule.span ℤ (S : Set ℚ) ≠ ⊤) ∧
    -- every finite set of fractions generates a cyclic `ℤ`-module
    (∀ S : Finset ℚ, ∃ x : ℚ, Submodule.span ℤ (S : Set ℚ) = Submodule.span ℤ {x}) ∧
    -- so every finitely generated `ℤ`-submodule of `ℚ` is cyclic
    (∀ N : Submodule ℤ ℚ, N.FG → ∃ x : ℚ, ∀ y, y ∈ N ↔ ∃ k : ℤ, y = k • x) ∧
    -- over the ring `ℚ` the element `1` generates everything
    ∀ x : ℚ, ∃ r : ℚ, x = r • (1 : ℚ) := by
  have cyc : ∀ S : Finset ℚ, ∃ x : ℚ, Submodule.span ℤ (S : Set ℚ) = Submodule.span ℤ {x} := by
    intro S
    obtain ⟨q, hq, h⟩ := common S
    -- the linear map `k ↦ k/q` from `ℤ`, and the ideal of all `k` that it sends into the submodule
    let f : ℤ →ₗ[ℤ] ℚ := LinearMap.toSpanSingleton ℤ ℚ (1 / q)
    have hf : ∀ k : ℤ, f k = k / q := fun k => by
      change k • (1 / q : ℚ) = _
      rw [zsmul_eq_mul]; ring
    obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal
      ((Submodule.span ℤ (S : Set ℚ)).comap f)).principal
    refine ⟨f n, ?_⟩
    have hr : Submodule.span ℤ (S : Set ℚ) ≤ LinearMap.range f := fun x hx => by
      obtain ⟨k, rfl⟩ := h x hx
      exact ⟨k, hf k⟩
    rw [← Submodule.map_comap_eq_of_le hr, hn, Submodule.map_span, Set.image_singleton]
  refine ⟨fun S hS => ?_, cyc, fun N ⟨S, hS⟩ => ?_, fun x => ⟨x, by simp⟩⟩
  · obtain ⟨q, hq, h⟩ := common S
    obtain ⟨k, hk⟩ := h (1 / (2 * q)) (hS ▸ Submodule.mem_top)
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    field_simp at hk
    have : (1 : ℤ) = 2 * k := by exact_mod_cast hk
    omega
  · obtain ⟨x, hx⟩ := cyc S
    refine ⟨x, fun y => ?_⟩
    rw [← hS, hx, Submodule.mem_span_singleton]
    exact exists_congr fun k => eq_comm

end Arche.Developments.OneGenerator.Claim11
