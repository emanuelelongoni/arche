import Mathlib

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaWithoutFiniteness.Check05

/-!
Certificate for the check `dev.grp.cosets.product-formula.without-finiteness.check-05`.

In `ℤ` take `H = 6ℤ` and `K = 10ℤ` (as `AddSubgroup ℤ`). The coset `x + 10ℤ` meets the coset
`1 + 6ℤ` exactly when `b - 1 ∈ 6ℤ + 10ℤ = 2ℤ`, that is, when the residue `b` is odd. Five of the
ten cosets of `K` do. The certificate states this three ways: as a count of residues satisfying
the pair of congruences, as a count of cosets in the quotient `ℤ ⧸ K` (together with
`[ℤ : K] = 10`), and as the link between the two together with the criterion `b - 1 ∈ 2ℤ`.
Everything is by the instance `H = 6ℤ`, `K = 10ℤ`; no general statement is claimed.
-/

/-- The congruences `x ≡ 1 (mod 6)`, `x ≡ b (mod 10)` have a common solution iff `b` is odd. -/
theorem congruence_iff_odd (b : ℤ) :
    (∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ b [ZMOD 10]) ↔ b % 2 = 1 := by
  constructor
  · rintro ⟨x, h1, h2⟩
    unfold Int.ModEq at h1 h2
    omega
  · intro hb
    refine ⟨6 * b - 5, ?_, ?_⟩
    · unfold Int.ModEq; omega
    · unfold Int.ModEq; omega

open scoped Classical in
/-- Counting residues `b` in `0, …, 9` for which the congruences are solvable. -/
theorem count_residues :
    ((Finset.range 10).filter
      (fun b : ℕ => ∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ (b : ℤ) [ZMOD 10])).card = 5 := by
  have h : (Finset.range 10).filter
      (fun b : ℕ => ∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ (b : ℤ) [ZMOD 10]) =
      (Finset.range 10).filter (fun b : ℕ => (b : ℤ) % 2 = 1) := by
    apply Finset.filter_congr
    intro b _
    exact congruence_iff_odd (b : ℤ)
  rw [h]
  decide

/-- The link between the coset form and the congruence form, and the criterion `b - 1 ∈ 2ℤ`. -/
theorem link (b : ℤ) :
    ((∃ x : ℤ, x - 1 ∈ AddSubgroup.zmultiples (6 : ℤ) ∧ x - b ∈ AddSubgroup.zmultiples (10 : ℤ)) ↔
      (∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ b [ZMOD 10])) ∧
    ((∃ x : ℤ, x - 1 ∈ AddSubgroup.zmultiples (6 : ℤ) ∧ x - b ∈ AddSubgroup.zmultiples (10 : ℤ)) ↔
      b - 1 ∈ AddSubgroup.zmultiples (2 : ℤ)) ∧
    ((∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ b [ZMOD 10]) ↔ b - 1 ∈ AddSubgroup.zmultiples (2 : ℤ)) := by
  have hA : (∃ x : ℤ, x - 1 ∈ AddSubgroup.zmultiples (6 : ℤ) ∧
      x - b ∈ AddSubgroup.zmultiples (10 : ℤ)) ↔
      (∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ b [ZMOD 10]) := by
    constructor
    · rintro ⟨x, h1, h2⟩
      rw [Int.mem_zmultiples_iff] at h1 h2
      refine ⟨x, ?_, ?_⟩
      · rw [Int.modEq_iff_dvd]; omega
      · rw [Int.modEq_iff_dvd]; omega
    · rintro ⟨x, h1, h2⟩
      rw [Int.modEq_iff_dvd] at h1 h2
      refine ⟨x, ?_, ?_⟩
      · rw [Int.mem_zmultiples_iff]; omega
      · rw [Int.mem_zmultiples_iff]; omega
  have hB : (∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ b [ZMOD 10]) ↔
      b - 1 ∈ AddSubgroup.zmultiples (2 : ℤ) := by
    rw [congruence_iff_odd, Int.mem_zmultiples_iff]
    omega
  exact ⟨hA, hA.trans hB, hB⟩

/-- `ℤ ⧸ 10ℤ` is `ZMod 10`, compatibly with the reduction map. -/
noncomputable def e : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ) ≃ ZMod 10 :=
  (Int.quotientZMultiplesNatEquivZMod 10).toEquiv

theorem e_mk (x : ℤ) :
    e (x : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ)) = (x : ZMod 10) := by
  simp only [e, Int.quotientZMultiplesNatEquivZMod]
  rfl

/-- The reductions mod `10` of the elements of `1 + 6ℤ` are exactly the odd residues. -/
theorem meets_iff (z : ZMod 10) :
    (∃ x : ℤ, x - 1 ∈ AddSubgroup.zmultiples (6 : ℤ) ∧ (x : ZMod 10) = z) ↔
      z ∈ ({1, 3, 5, 7, 9} : Finset (ZMod 10)) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Int.mem_zmultiples_iff] at hx
    obtain ⟨k, hk⟩ := hx
    have : x = 1 + 6 * k := by omega
    subst this
    push_cast
    generalize (k : ZMod 10) = w
    revert w
    decide
  · intro hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [Int.mem_zmultiples_iff]; omega, by decide⟩
    · exact ⟨13, by rw [Int.mem_zmultiples_iff]; omega, by decide⟩
    · exact ⟨25, by rw [Int.mem_zmultiples_iff]; omega, by decide⟩
    · exact ⟨7, by rw [Int.mem_zmultiples_iff]; omega, by decide⟩
    · exact ⟨19, by rw [Int.mem_zmultiples_iff]; omega, by decide⟩

/-- Five cosets of `10ℤ` meet the coset `1 + 6ℤ`, and `[ℤ : 10ℤ] = 10`. -/
theorem count_cosets :
    Nat.card {q : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ) //
      ∃ x : ℤ, x - 1 ∈ AddSubgroup.zmultiples (6 : ℤ) ∧
        (x : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ)) = q} = 5 ∧
    (AddSubgroup.zmultiples (10 : ℤ)).index = 10 := by
  refine ⟨?_, by simp⟩
  have h1 : {q : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ) //
      ∃ x : ℤ, x - 1 ∈ AddSubgroup.zmultiples (6 : ℤ) ∧
        (x : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ)) = q} ≃
      {z : ZMod 10 // z ∈ ({1, 3, 5, 7, 9} : Finset (ZMod 10))} := by
    refine (Equiv.subtypeEquiv e (fun q => ?_)).trans
      (Equiv.subtypeEquivRight (fun z => meets_iff z))
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (e_mk x).symm⟩
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, e.injective ?_⟩
      rw [e_mk, h]
  rw [Nat.card_congr h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

open scoped Classical in
/-- All three forms for `H = 6ℤ`, `K = 10ℤ`. -/
theorem certificate :
    (((Finset.range 10).filter
        (fun b : ℕ => ∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ (b : ℤ) [ZMOD 10])).card = 5 ∧
      ∀ b : ℤ, (∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ b [ZMOD 10]) ↔ b % 2 = 1) ∧
    (Nat.card {q : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ) //
        ∃ x : ℤ, x - 1 ∈ AddSubgroup.zmultiples (6 : ℤ) ∧
          (x : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ)) = q} = 5 ∧
      (AddSubgroup.zmultiples (10 : ℤ)).index = 10) ∧
    (∀ b : ℤ,
      ((∃ x : ℤ, x - 1 ∈ AddSubgroup.zmultiples (6 : ℤ) ∧
          x - b ∈ AddSubgroup.zmultiples (10 : ℤ)) ↔
        (∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ b [ZMOD 10])) ∧
      ((∃ x : ℤ, x - 1 ∈ AddSubgroup.zmultiples (6 : ℤ) ∧
          x - b ∈ AddSubgroup.zmultiples (10 : ℤ)) ↔
        b - 1 ∈ AddSubgroup.zmultiples (2 : ℤ)) ∧
      ((∃ x : ℤ, x ≡ 1 [ZMOD 6] ∧ x ≡ b [ZMOD 10]) ↔
        b - 1 ∈ AddSubgroup.zmultiples (2 : ℤ))) :=
  ⟨⟨count_residues, congruence_iff_odd⟩, count_cosets, link⟩

end Arche.Developments.ProductFormulaWithoutFiniteness.Check05
