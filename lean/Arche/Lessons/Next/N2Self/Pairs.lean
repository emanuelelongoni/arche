import Arche.Lessons.Next.N2Self.AllAlike

/-!
# When even pairs are alike

Certificate for `x.grp.self.pairs.solution`.  The linear map that carries one independent family to
another is `AllAlike.carry`, and `AllAlike.elementary` makes an elementary abelian group `C_p^n`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Self.Pairs

/-- The property of the problem. -/
def PairsAlike (G : Type*) [Group G] : Prop :=
  ∀ x y x' y' : G, x ≠ 1 → y ≠ 1 → x' ≠ 1 → y' ≠ 1 → x ≠ y → x' ≠ y' →
    ∃ α : MulAut G, α x = x' ∧ α y = y'

variable {G : Type*} [Group G]

/-- Step 1: if `x ≠ x⁻¹`, there is no element beside `e`, `x` and `x⁻¹`. -/
theorem three (h : PairsAlike G) {x : G} (hx : x ≠ x⁻¹) (y : G) :
    y = 1 ∨ y = x ∨ y = x⁻¹ := by
  by_contra! hy
  have x1 : x ≠ 1 := by
    rintro rfl
    exact hx inv_one.symm
  obtain ⟨α, h1, h2⟩ := h x x⁻¹ x y x1 (inv_ne_one.mpr x1) x1 hy.1 hx (Ne.symm hy.2.1)
  exact hy.2.2 (by rw [← h2, map_inv, h1])

/-- Step 1, the end: then `G` has order `3`. -/
theorem order_three (h : PairsAlike G) {x : G} (hx : x ≠ x⁻¹) : Nat.card G = 3 := by
  classical
  have x1 : x ≠ 1 := by
    rintro rfl
    exact hx inv_one.symm
  have all : (Set.univ : Set G) = (({1, x, x⁻¹} : Finset G) : Set G) := by
    ext y
    simpa using three h hx y
  rw [← Set.ncard_univ, all, Set.ncard_coe_finset,
    Finset.card_eq_three.mpr ⟨1, x, x⁻¹, x1.symm, (inv_ne_one.mpr x1).symm, hx, rfl⟩]

/-- Step 2: if `x = x⁻¹` for all `x`, the group is abelian. -/
theorem abelian (h : ∀ x : G, x = x⁻¹) (x y : G) : x * y = y * x := by
  calc x * y = (x * y)⁻¹ := h _
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [← h x, ← h y]

/-- Step 3 for `C_3`: the only pairs are `(x, x⁻¹)` and `(x⁻¹, x)`, and inversion exchanges
them. -/
theorem in_three (e : G ≃* Multiplicative (ZMod 3)) : PairsAlike G := by
  have table : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b → b = -a := by decide
  have two : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a = b ∨ a = -b := by decide
  have ne : ∀ {g : G}, g ≠ 1 → (e g).toAdd ≠ 0 := fun hg h0 =>
    hg (e.map_eq_one_iff.mp (Multiplicative.toAdd.injective h0))
  have back : ∀ {g k : G}, (e g).toAdd = -(e k).toAdd → g = k⁻¹ := fun {g k} h =>
    e.injective ((Multiplicative.toAdd.injective h).trans (map_inv e k).symm)
  have pair : ∀ {g k : G}, g ≠ 1 → k ≠ 1 → g ≠ k → k = g⁻¹ := fun hg hk hgk =>
    back (table _ _ (ne hg) (ne hk) fun h =>
      hgk (e.injective (Multiplicative.toAdd.injective h)))
  have comm : ∀ a b : G, a * b = b * a := fun a b =>
    e.injective (by rw [map_mul, map_mul, mul_comm])
  intro x y x' y' hx hy hx' hy' hxy hxy'
  rw [pair hx hy hxy, pair hx' hy' hxy']
  rcases two _ _ (ne hx') (ne hx) with h | h
  · have : x' = x := e.injective (Multiplicative.toAdd.injective h)
    exact ⟨1, by simp [this], by simp [this]⟩
  · rw [back h]
    let : CommGroup G := { ‹Group G› with mul_comm := comm }
    exact ⟨MulEquiv.inv G, rfl, rfl⟩

/-- Over the field with two elements the only multiples of `x` are `0` and `x`. So two different
vectors other than `0` are linearly independent. -/
theorem independent {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {x y : V} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x ≠ y) : LinearIndependent (ZMod 2) ![x, y] := by
  have scalars : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [LinearIndependent.pair_iff' hx]
  intro a h
  rcases scalars a with rfl | rfl
  · exact hy (by rw [← h, zero_smul])
  · exact hxy (by rw [← h, one_smul])

/-- Step 3 for `C_2^n`. -/
theorem in_two {n : ℕ} (e : G ≃* Multiplicative (Fin n → ZMod 2)) : PairsAlike G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ne : ∀ {g : G}, g ≠ 1 → (e g).toAdd ≠ 0 := fun hg h0 =>
    hg (e.map_eq_one_iff.mp (Multiplicative.toAdd.injective h0))
  have ne' : ∀ {g k : G}, g ≠ k → (e g).toAdd ≠ (e k).toAdd := fun h h0 =>
    h (e.injective (Multiplicative.toAdd.injective h0))
  intro x y x' y' hx hy hx' hy' hxy hxy'
  obtain ⟨l, hl⟩ := AllAlike.carry (independent (ne hx) (ne hy) (ne' hxy))
    (independent (ne hx') (ne hy') (ne' hxy'))
  refine ⟨(e.trans (AddEquiv.toMultiplicative l.toAddEquiv)).trans e.symm, ?_, ?_⟩
  · exact e.symm_apply_eq.mpr (Multiplicative.toAdd.injective (hl 0))
  · exact e.symm_apply_eq.mpr (Multiplicative.toAdd.injective (hl 1))

/-- **`x.grp.self.pairs.solution`.** The finite groups with the property are exactly the groups
`C_2^n` with `n ≥ 0`, and `C_3`. -/
theorem solution (G : Type*) [Group G] [Finite G] :
    (∀ x y x' y' : G, x ≠ 1 → y ≠ 1 → x' ≠ 1 → y' ≠ 1 → x ≠ y → x' ≠ y' →
      ∃ α : MulAut G, α x = x' ∧ α y = y') ↔
    ((∃ n : ℕ, Nonempty (G ≃* Multiplicative (Fin n → ZMod 2))) ∨
      Nonempty (G ≃* Multiplicative (ZMod 3))) := by
  constructor
  · intro h
    by_cases hx : ∃ x : G, x ≠ x⁻¹
    · obtain ⟨x, hx⟩ := hx
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact Or.inr ⟨mulEquivOfPrimeCardEq (p := 3) (order_three h hx) (by simp)⟩
    · push Not at hx
      exact Or.inl (AllAlike.elementary Nat.prime_two (abelian hx) fun x => by
        rw [pow_two]
        nth_rewrite 2 [hx x]
        exact mul_inv_cancel x)
  · rintro (⟨n, ⟨e⟩⟩ | h)
    · exact in_two e
    · exact h.elim in_three

end Arche.Lessons.Next.N2Self.Pairs
