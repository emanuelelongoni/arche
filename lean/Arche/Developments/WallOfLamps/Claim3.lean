import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WallOfLamps.Claim3

/-!
Certificate for the claim `m3` of `dev.grp.order.complete-lattice.wall-of-lamps`, stated in the
passage "It is not always so easy". `IsLUB S u` says that `u` is the supremum of `S`, an upper bound
that lies below all upper bounds, and `IsGLB S u` that `u` is the infimum.
-/

/-- The rational numbers `q` with `0 ≤ q ≤ 1`, in their usual order. -/
abbrev Fractions : Type := Set.Icc (0 : ℚ) 1

/-- There is no rational number with the square `1/2`. -/
theorem sq_ne_half (q : ℚ) : q ^ 2 ≠ 1 / 2 := by
  intro h
  have h2 : IsSquare (2 : ℚ) := ⟨2 * q, by linarith [h, sq q]⟩
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff] at h2
  exact Nat.prime_two.prime.not_isSquare h2

/-- The number `(2q + 1)/(2q + 2)` lies on the same side of the gap as `q`, and nearer to it. -/
theorem step {q : ℚ} (h0 : 0 ≤ q) :
    0 ≤ (2 * q + 1) / (2 * q + 2) ∧ (2 * q + 1) / (2 * q + 2) ≤ 1 ∧
    (q ^ 2 < 1 / 2 → q < (2 * q + 1) / (2 * q + 2) ∧ ((2 * q + 1) / (2 * q + 2)) ^ 2 < 1 / 2) ∧
    (1 / 2 < q ^ 2 → (2 * q + 1) / (2 * q + 2) < q ∧
      1 / 2 < ((2 * q + 1) / (2 * q + 2)) ^ 2) := by
  have hp : 0 < 2 * q + 2 := by linarith
  refine ⟨by positivity, (div_le_one hp).2 (by linarith), fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith
  · rw [div_pow, lt_div_iff₀ (by positivity)]; nlinarith

/-- The set of the `q` with `q² < 1/2` has no supremum among the fractions between `0` and `1`. -/
theorem no_sup : ¬ ∃ u : Fractions, IsLUB {q : Fractions | (q : ℚ) ^ 2 < 1 / 2} u := by
  rintro ⟨⟨u, h0, h1⟩, hu, hl⟩
  obtain ⟨p0, p1, below, above⟩ := step h0
  rcases lt_trichotomy (u ^ 2) (1 / 2) with h | h | h
  · -- a number below the gap is not an upper bound
    have h2 : (⟨_, p0, p1⟩ : Fractions) ≤ ⟨u, h0, h1⟩ := hu (below h).2
    exact absurd (Subtype.coe_le_coe.2 h2) (not_le.2 (below h).1)
  · exact sq_ne_half u h
  · -- an upper bound above the gap can be improved
    have h2 : (⟨u, h0, h1⟩ : Fractions) ≤ ⟨_, p0, p1⟩ := by
      refine hl ?_
      rintro ⟨q, q0, q1⟩ hq
      have hq' : q ^ 2 < 1 / 2 := hq
      exact Subtype.coe_le_coe.1 (abs_le_of_sq_le_sq' (hq'.trans (above h).2).le p0).2
    exact absurd (Subtype.coe_le_coe.2 h2) (not_le.2 (above h).1)

section Finite
variable {P : Type*} [PartialOrder P]

/-- With pairs one reaches every nonempty finite set, step by step. -/
theorem finite_sup (h : ∀ x y : P, ∃ u, IsLUB {x, y} u) {S : Set P} (hf : S.Finite)
    (hn : S.Nonempty) : ∃ u, IsLUB S u := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact absurd hn Set.not_nonempty_empty
  | @insert a s _ _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, by simp⟩
    obtain ⟨u, hu⟩ := ih hs
    obtain ⟨v, hv⟩ := h a u
    refine ⟨v, ?_, fun w hw => hv.2 ?_⟩
    · rintro x (rfl | hx)
      · exact hv.1 (by simp)
      · exact (hu.1 hx).trans (hv.1 (by simp))
    · rintro x (rfl | rfl)
      · exact hw (by simp)
      · exact hu.2 fun y hy => hw (Set.mem_insert_of_mem _ hy)

end Finite

/-- In a nonempty finite ordered set with infima and suprema of pairs every subset has a supremum. The
empty set is served by the least element, the infimum of all elements. -/
theorem every_sup {P : Type*} [PartialOrder P] [Finite P] [Nonempty P]
    (h : ∀ x y : P, ∃ u, IsLUB {x, y} u) (k : ∀ x y : P, ∃ u, IsGLB {x, y} u) (S : Set P) :
    ∃ u, IsLUB S u := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · obtain ⟨b, hb⟩ := finite_sup (P := Pᵒᵈ) k (Set.toFinite Set.univ) Set.univ_nonempty
    exact ⟨b, fun _ hx => absurd hx (Set.notMem_empty _), fun w _ => hb.1 (Set.mem_univ w)⟩
  · exact finite_sup h (Set.toFinite S) hS

/-- The claim `m3`. -/
theorem certificate :
    -- among the rational numbers `q` with `0 ≤ q ≤ 1` the set of those with `q² < 1/2` has no
    -- supremum
    (¬ ∃ u : Fractions, IsLUB {q : Fractions | (q : ℚ) ^ 2 < 1 / 2} u) ∧
    -- any two of these numbers have a supremum and an infimum, the larger and the smaller one
    (∀ x y : Fractions, IsLUB {x, y} (max x y) ∧ IsGLB {x, y} (min x y)) ∧
    -- `0` and `1` are the least and the greatest one
    (∃ a b : Fractions, (a : ℚ) = 0 ∧ (b : ℚ) = 1 ∧ ∀ x : Fractions, a ≤ x ∧ x ≤ b) ∧
    -- a nonempty finite ordered set in which any two elements have a supremum and an infimum has a
    -- supremum and an infimum for every subset
    ∀ (P : Type*) [PartialOrder P] [Finite P] [Nonempty P],
      (∀ x y : P, (∃ u, IsLUB {x, y} u) ∧ ∃ u, IsGLB {x, y} u) →
      ∀ S : Set P, (∃ u, IsLUB S u) ∧ ∃ u, IsGLB S u := by
  refine ⟨no_sup, fun x y => ⟨isLUB_pair, isGLB_pair⟩,
    ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, rfl, rfl, fun x => ⟨x.2.1, x.2.2⟩⟩, ?_⟩
  intro P _ _ _ h S
  exact ⟨every_sup (fun x y => (h x y).1) (fun x y => (h x y).2) S,
    every_sup (P := Pᵒᵈ) (fun x y => (h x y).2) (fun x y => (h x y).1) S⟩

end Arche.Developments.WallOfLamps.Claim3
