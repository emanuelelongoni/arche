import Arche.Lessons.Next.N3Finite.LongestSequence

/-! Auxiliary lemmas for the concrete rules: polynomials of degree 4 and 5 over the field with two
elements, and the order of the class of `X`. -/

namespace Arche.Lessons.Next.N3Finite.SharedE

open Polynomial LongestSequence

/-- The only polynomial of degree `2` over the field with two elements without a root. -/
theorem quadratic {g : (ZMod 2)[X]} (hg : g.Monic) (hd : g.natDegree = 2)
    (h0 : g.eval 0 ≠ 0) (h1 : g.eval 1 ≠ 0) : g = X ^ 2 + X + 1 := by
  have e := hg.as_sum
  rw [hd, Finset.sum_range_succ, Finset.sum_range_one] at e
  have key : ∀ b c : ZMod 2, b ≠ 0 → 1 + (b + c) ≠ 0 → b = 1 ∧ c = 1 := by decide
  have h0' : g.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  have h1' : 1 + (g.coeff 0 + g.coeff 1) ≠ 0 := by
    intro h
    apply h1
    rw [e]
    simpa using h
  obtain ⟨a, b⟩ := key _ _ h0' h1'
  rw [a, b] at e
  rw [e]
  simp only [map_one, pow_zero, pow_one, one_mul]
  ring

/-- Degree 4 or 5, no root, and no factor `X² + X + 1`: then irreducible. -/
theorem irreducible_of {p : (ZMod 2)[X]} (hp : p.Monic) (hd : p.natDegree = 4 ∨ p.natDegree = 5)
    (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) (h : ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ p) :
    Irreducible p := by
  have noroot : ∀ x : ZMod 2, p.eval x ≠ 0 := by
    intro x
    have : x = 0 ∨ x = 1 := by revert x; decide
    rcases this with rfl | rfl <;> assumption
  rw [hp.irreducible_iff_natDegree']
  refine ⟨fun e => by simp [e] at hd, fun f g _ hg e hm => ?_⟩
  have hroot : ∀ x : ZMod 2, g.eval x ≠ 0 := by
    intro x hx
    apply noroot x
    rw [← e, eval_mul, hx, mul_zero]
  rw [Finset.mem_Ioc] at hm
  have hdeg : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases hdeg with hdeg | hdeg
  · have e1 := hg.as_sum
    rw [hdeg, Finset.sum_range_one] at e1
    apply hroot (-g.coeff 0)
    conv_lhs => rw [e1]
    simp [CharTwo.add_self_eq_zero]
  · apply h
    rw [← quadratic hg hdeg (hroot 0) (hroot 1), ← e]
    exact dvd_mul_left _ _

/-- `X² + X + 1` does not divide a nonzero polynomial of degree at most one. -/
theorem not_dvd {r : (ZMod 2)[X]} (hr : r ≠ 0) (hd : r.natDegree ≤ 1) :
    ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ r := by
  intro h
  have := natDegree_le_of_dvd h hr
  have h2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  omega

section Root

variable {F : Type*} [Field F] {n : ℕ} {c : Fin n → F}

/-- The powers `1, a, …, a ^ (n-1)` are linearly independent: a nonzero polynomial of degree less
than `n` does not vanish at `a`. -/
theorem mk_ne_zero {g : F[X]} (hg : g ≠ 0) (hd : g.natDegree < n) :
    AdjoinRoot.mk (rulePoly c) g ≠ 0 :=
  AdjoinRoot.mk_ne_zero_of_natDegree_lt (rulePoly_monic c) hg (by rwa [rulePoly_natDegree])

/-- `a ^ m ≠ 1` for `1 ≤ m < n`. -/
theorem root_pow_ne_one {m : ℕ} (hm : 1 ≤ m) (h : m < n) :
    AdjoinRoot.root (rulePoly c) ^ m ≠ 1 := by
  intro e
  refine mk_ne_zero (c := c) (g := X ^ m - 1) (monic_X_pow_sub_one (R := F) (by omega)).ne_zero ?_ ?_
  · rwa [← C_1, natDegree_X_pow_sub_C]
  · rw [map_sub, map_pow, AdjoinRoot.mk_X, e, map_one, sub_self]

/-- The order of the class of `X` divides the number of nonzero elements. -/
theorem order_dvd [Finite F] [NeZero n] [Fact (Irreducible (rulePoly c))] (hc : c 0 ≠ 0) :
    orderOf (AdjoinRoot.root (rulePoly c)) ∣ Nat.card F ^ n - 1 := by
  rw [← card_adjoin c, ← Nat.card_units,
    ← Units.val_mk0 (root_ne_zero hc), orderOf_units]
  exact orderOf_dvd_natCard _

/-- A rule of this kind has a sequence that is not zero everywhere. -/
theorem exists_nonzero [NeZero n] (c : Fin n → F) : ∃ u, Follows c u ∧ ∃ k, u k ≠ 0 := by
  refine ⟨_, follows_linear c ((powers c).coord 0), 0, ?_⟩
  have : AdjoinRoot.root (rulePoly c) ^ 0 = powers c 0 := by rw [powers_apply]; rfl
  simp only [this, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero

end Root

end Arche.Lessons.Next.N3Finite.SharedE
