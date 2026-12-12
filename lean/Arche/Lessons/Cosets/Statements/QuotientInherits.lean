import Mathlib

namespace Arche.Lessons.Cosets.Statements.QuotientInherits

open Subgroup

variable {G : Type*} [Group G]

private theorem quotientCommutativeIffCommuteModulo (N : Subgroup G) [N.Normal] :
    (∀ x y : G ⧸ N, x * y = y * x) ↔ ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N := by
  have rep (a b : G) : (a : G ⧸ N) * (b : G ⧸ N) = (b : G ⧸ N) * (a : G ⧸ N) ↔
      a⁻¹ * b⁻¹ * a * b ∈ N := by
    change ((a * b : G) : G ⧸ N) = (b * a : G) ↔ _
    rw [eq_comm, _root_.QuotientGroup.eq]
    simp only [mul_inv_rev, mul_assoc]
  constructor
  · intro h a b
    simpa only [inv_inv] using (rep a⁻¹ b⁻¹).mp (h _ _)
  · intro h x y
    obtain ⟨a, rfl⟩ := _root_.QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := _root_.QuotientGroup.mk'_surjective N y
    exact (rep a b).mpr (by simpa only [inv_inv] using h a⁻¹ b⁻¹)

/-- Source: grp.cosets.quotient-inherits. -/
theorem quotientInherits (N : Subgroup G) [N.Normal] :
    let q := QuotientGroup.mk' N
    (∀ S : Set G, closure S = ⊤ → closure (q '' S) = ⊤) ∧
    (∀ g : G, zpowers g = ⊤ → zpowers (q g) = ⊤) ∧
    (∀ (k : ℕ) (s : Fin k → G), closure (Set.range s) = ⊤ →
      ∃ T : Finset (G ⧸ N), T.card ≤ k ∧ closure (T : Set (G ⧸ N)) = ⊤) ∧
    (Group.FG G → Group.FG (G ⧸ N)) ∧
    ((∀ x y : G ⧸ N, x * y = y * x) ↔ ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ N) ∧
    ((∀ x y : G, x * y = y * x) → ∀ x y : G ⧸ N, x * y = y * x) ∧
    (∀ g : G, IsOfFinOrder g → IsOfFinOrder (q g) ∧ orderOf (q g) ∣ orderOf g) ∧
    ((∀ g : G, IsOfFinOrder g) → ∀ a : G ⧸ N, IsOfFinOrder a) ∧
    (∀ m : ℕ, (∀ g : G, g ^ m = 1) → ∀ a : G ⧸ N, a ^ m = 1) ∧
    (Finite G → Finite (G ⧸ N) ∧ Nat.card (G ⧸ N) ∣ Nat.card G) := by
  classical
  intro q
  have generators (S : Set G) (h : closure S = ⊤) : closure (q '' S) = ⊤ := by
    rw [← MonoidHom.map_closure, h, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)
  have orders (g : G) (h : IsOfFinOrder g) : IsOfFinOrder (q g) ∧ orderOf (q g) ∣ orderOf g :=
    ⟨orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos (orderOf_map_dvd q g) (orderOf_pos_iff.mpr h)),
      orderOf_map_dvd q g⟩
  refine ⟨generators, ?_, ?_, ?_, quotientCommutativeIffCommuteModulo N, ?_, orders, ?_, ?_, ?_⟩
  · intro g gen
    rw [zpowers_eq_closure] at gen ⊢
    simpa only [Set.image_singleton] using generators {g} gen
  · intro k s gen
    refine ⟨Finset.univ.image (q ∘ s), Finset.card_image_le.trans (by simp), ?_⟩
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp] using generators _ gen
  · intro h
    obtain ⟨S, hgen, hS⟩ := Group.fg_iff.mp h
    exact Group.fg_iff.mpr ⟨_, generators S hgen, hS.image _⟩
  · intro h
    apply (quotientCommutativeIffCommuteModulo N).mpr
    intro a b
    rw [h a b, mul_inv_cancel_right, mul_inv_cancel]
    exact N.one_mem
  · intro periodic a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N a
    exact (orders g (periodic g)).1
  · intro m power a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N a
    rw [← map_pow, power, map_one]
  · intro finite
    let := finite
    exact ⟨inferInstance, N.index_dvd_card⟩

end Arche.Lessons.Cosets.Statements.QuotientInherits
