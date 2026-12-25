import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.List.TFAE
import Mathlib.Tactic

/-!
# Distinct powers, division in a semigroup, and groups of exponent two

Certificates for the proofs of three statements of the foundations cluster: the list of the distinct
powers of an element, the characterisation of groups as the non-empty semigroups with division (two
proofs), and the commutativity of a group in which every square is the identity (two proofs).
-/

namespace Arche.Lessons.GroupProofs.Foundations.PowersDivisionSquares

section Powers

variable {G : Type*} [Group G]

/-- The equivalence `(∗)` of the prose: compare two powers by multiplying by an inverse power. -/
theorem zpow_eq_iff_sub (g : G) (i j : ℤ) : g ^ i = g ^ j ↔ g ^ (i - j) = 1 := by
  constructor
  · intro h
    have h' := congrArg (· * g ^ (-j)) h
    simpa only [← zpow_add, add_neg_cancel, zpow_zero, ← sub_eq_add_neg] using h'
  · intro h
    have h' := congrArg (· * g ^ j) h
    simpa only [← zpow_add, sub_add_cancel, one_mul] using h'

/-- `grp.foundations.distinct-powers.proof-reduce-to-one-power`.
An equality of two powers becomes one power equal to the identity, and the divisibility criterion for
the order decides it; the list `e, g, ..., g ^ (n - 1)` and the count are read off from that. -/
theorem distinct_powers (g : G) :
    (∀ n : ℕ, 0 < n → orderOf g = n →
      (∀ i j : ℤ, g ^ i = g ^ j ↔ (n : ℤ) ∣ i - j) ∧
      Function.Injective (fun k : Fin n => g ^ (k : ℕ)) ∧
      (∀ k : ℤ, g ^ k = g ^ (k % (n : ℤ))) ∧
      (Set.range fun k : ℤ => g ^ k) = Set.range fun k : Fin n => g ^ (k : ℕ)) ∧
    (orderOf g = 0 → Function.Injective fun k : ℤ => g ^ k) ∧
    Nat.card (Set.range fun k : ℤ => g ^ k) = orderOf g ∧
    (orderOf g = 0 → (Set.range fun k : ℤ => g ^ k).Infinite) ∧
    ((Subgroup.zpowers g : Set G) = Set.range fun k : ℤ => g ^ k) ∧
    Nat.card (Subgroup.zpowers g) = orderOf g := by
  have star (i j : ℤ) : g ^ i = g ^ j ↔ (orderOf g : ℤ) ∣ i - j :=
    (zpow_eq_iff_sub g i j).trans orderOf_dvd_iff_zpow_eq_one.symm
  have part1 : ∀ n : ℕ, 0 < n → orderOf g = n →
      (∀ i j : ℤ, g ^ i = g ^ j ↔ (n : ℤ) ∣ i - j) ∧
      Function.Injective (fun k : Fin n => g ^ (k : ℕ)) ∧
      (∀ k : ℤ, g ^ k = g ^ (k % (n : ℤ))) ∧
      (Set.range fun k : ℤ => g ^ k) = Set.range fun k : Fin n => g ^ (k : ℕ) := by
    intro n hn hg
    rw [hg] at star
    have rem (k : ℤ) : g ^ k = g ^ (k % (n : ℤ)) :=
      (star _ _).mpr (Int.dvd_self_sub_emod)
    refine ⟨star, ?_, rem, ?_⟩
    · intro a b h
      have h' : g ^ ((a : ℕ) : ℤ) = g ^ ((b : ℕ) : ℤ) := by simpa only [zpow_natCast] using h
      have zero := Int.eq_zero_of_abs_lt_dvd ((star _ _).mp h')
        (by rw [abs_lt]; constructor <;> omega)
      exact Fin.ext (by omega)
    · ext x
      constructor
      · rintro ⟨k, rfl⟩
        have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by omega)
        have h1 : k % (n : ℤ) < n := Int.emod_lt_of_pos _ (by omega)
        refine ⟨⟨(k % (n : ℤ)).toNat, by omega⟩, ?_⟩
        change g ^ (k % (n : ℤ)).toNat = g ^ k
        rw [rem k, ← zpow_natCast, Int.toNat_of_nonneg h0]
      · rintro ⟨k, rfl⟩
        exact ⟨(k : ℕ), zpow_natCast g k⟩
  have part2 : orderOf g = 0 → Function.Injective fun k : ℤ => g ^ k := by
    intro h i j hij
    have := (star i j).mp hij
    rw [h, Nat.cast_zero, zero_dvd_iff] at this
    omega
  have inf : orderOf g = 0 → (Set.range fun k : ℤ => g ^ k).Infinite :=
    fun h => Set.infinite_range_of_injective (part2 h)
  have number : Nat.card (Set.range fun k : ℤ => g ^ k) = orderOf g := by
    rcases Nat.eq_zero_or_pos (orderOf g) with h | h
    · rw [h]
      have := (inf h).to_subtype
      exact Nat.card_eq_zero_of_infinite
    · obtain ⟨-, inj, -, same⟩ := part1 _ h rfl
      rw [same, Nat.card_range_of_injective inj, Nat.card_fin]
  have carrier : (Subgroup.zpowers g : Set G) = Set.range fun k : ℤ => g ^ k := rfl
  exact ⟨part1, part2, number, inf, carrier, number⟩

end Powers

section Division

/-- A semigroup is a group: it has a two-sided identity, and every element has a two-sided inverse. -/
def IsGroupLaw (S : Type*) [Semigroup S] : Prop :=
  ∃ e : S, (∀ a, e * a = a ∧ a * e = a) ∧ ∀ a, ∃ b, a * b = e ∧ b * a = e

/-- The statement of `grp.foundations.division-characterisation`. -/
def DivisionCharacterisation (S : Type*) [Semigroup S] : Prop :=
  List.TFAE [
    IsGroupLaw S,
    ∀ a : S, {x | ∃ s, a * s = x} = Set.univ ∧ {x | ∃ s, s * a = x} = Set.univ,
    ∀ a b : S, (∃ x, a * x = b) ∧ ∃ y, y * a = b]

variable {S : Type*} [Semigroup S]

/-- Statements 2 and 3 say the same thing, by the meaning of `aS` and `Sa`. -/
theorem translates_iff_solvable :
    (∀ a : S, {x | ∃ s, a * s = x} = Set.univ ∧ {x | ∃ s, s * a = x} = Set.univ) ↔
      ∀ a b : S, (∃ x, a * x = b) ∧ ∃ y, y * a = b := by
  simp only [Set.eq_univ_iff_forall, Set.mem_ofPred_eq, forall_and]

/-- In a group `a⁻¹ b` and `b a⁻¹` solve the two equations. -/
theorem solvable_of_group (h : IsGroupLaw S) (a b : S) : (∃ x, a * x = b) ∧ ∃ y, y * a = b := by
  obtain ⟨e, he, inv⟩ := h
  obtain ⟨c, hac, hca⟩ := inv a
  exact ⟨⟨c * b, by rw [← mul_assoc, hac, (he b).1]⟩, ⟨b * c, by rw [mul_assoc, hca, (he b).2]⟩⟩

/-- The theorem on one-sided axioms, cited by Proof A: a left identity and left inverses suffice. -/
theorem group_of_left_axioms (e : S) (he : ∀ a, e * a = a) (inv : ∀ a, ∃ b, b * a = e) :
    IsGroupLaw S := by
  have both (a b : S) (hb : b * a = e) : a * b = e := by
    obtain ⟨c, hc⟩ := inv b
    calc
      a * b = (c * b) * (a * b) := by rw [hc, he]
      _ = c * ((b * a) * b) := by simp only [mul_assoc]
      _ = e := by rw [hb, he, hc]
  refine ⟨e, fun a => ⟨he a, ?_⟩, fun a => ?_⟩
  · obtain ⟨b, hb⟩ := inv a
    rw [← hb, ← mul_assoc, both a b hb, he]
  · obtain ⟨b, hb⟩ := inv a
    exact ⟨b, both a b hb, hb⟩

/-- `grp.foundations.division-characterisation.proof-reduce-to-one-sided-axioms`.
A solution of `y a = a` for one element `a` is a left identity for every element, and solutions of
`y b = e` are left inverses; the theorem on one-sided axioms finishes. -/
theorem division_by_one_sided_axioms [Nonempty S] : DivisionCharacterisation S := by
  unfold DivisionCharacterisation
  tfae_have 2 ↔ 3 := translates_iff_solvable
  tfae_have 1 → 3 := solvable_of_group
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨a⟩ := ‹Nonempty S›
    obtain ⟨e, he⟩ := (h a a).2
    have left (b : S) : e * b = b := by
      obtain ⟨x, hx⟩ := (h a b).1
      calc
        e * b = (e * a) * x := by rw [← hx, mul_assoc]
        _ = b := by rw [he, hx]
    exact group_of_left_axioms e left fun b => (h b e).2
  tfae_finish

/-- `grp.foundations.division-characterisation.proof-build-an-identity-then-inverses`.
A left identity and a right identity are built separately, they agree, and the solutions of `b x = e`
and `y b = e` agree too. -/
theorem division_by_two_identities [Nonempty S] : DivisionCharacterisation S := by
  unfold DivisionCharacterisation
  tfae_have 2 ↔ 3 := translates_iff_solvable
  tfae_have 1 → 3 := solvable_of_group
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨a⟩ := ‹Nonempty S›
    obtain ⟨e, hea⟩ := (h a a).2
    have left (b : S) : e * b = b := by
      obtain ⟨x, rfl⟩ := (h a b).1
      rw [← mul_assoc, hea]
    obtain ⟨f, haf⟩ := (h a a).1
    have right (b : S) : b * f = b := by
      obtain ⟨y, rfl⟩ := (h a b).2
      rw [mul_assoc, haf]
    have agree : e = f := (right e).symm.trans (left f)
    have right' (b : S) : b * e = b := by rw [agree, right]
    refine ⟨e, fun b => ⟨left b, right' b⟩, fun b => ?_⟩
    obtain ⟨x, hx⟩ := (h b e).1
    obtain ⟨y, hy⟩ := (h b e).2
    have hyx : y = x := by
      calc
        y = y * e := (right' y).symm
        _ = y * (b * x) := by rw [hx]
        _ = (y * b) * x := (mul_assoc ..).symm
        _ = e * x := by rw [hy]
        _ = x := left x
    exact ⟨x, hx, hyx ▸ hy⟩
  tfae_finish

end Division

section Squares

/-- The statement of `grp.foundations.exponent-two-abelian`, with the two forms of its hypothesis. -/
def ExponentTwoAbelian (G : Type*) [Group G] : Prop :=
  ((∀ x : G, x ^ 2 = 1) ↔ ∀ x : G, x ≠ 1 → orderOf x = 2) ∧
    ((∀ x : G, x ^ 2 = 1) → ∀ a b : G, a * b = b * a)

variable {G : Type*} [Group G]

/-- The two forms of the hypothesis agree. -/
theorem squares_iff_orders : (∀ x : G, x ^ 2 = 1) ↔ ∀ x : G, x ≠ 1 → orderOf x = 2 := by
  constructor
  · intro h x hx
    exact orderOf_eq_prime (h x) hx
  · intro h x
    by_cases hx : x = 1
    · rw [hx, one_pow]
    · rw [← h x hx, pow_orderOf_eq_one]

/-- The square law, cited by Proof A: cancel `a` on the left and `b` on the right. -/
theorem commute_of_square_law {a b : G} (h : (a * b) ^ 2 = a ^ 2 * b ^ 2) : a * b = b * a := by
  have h1 : a * ((b * a) * b) = a * ((a * b) * b) := by
    simpa only [pow_two, mul_assoc] using h
  exact (mul_right_cancel (mul_left_cancel h1)).symm

/-- `grp.foundations.exponent-two-abelian.proof-expand-the-square`.
All of `(ab)²`, `a²`, `b²` are the identity, so the square law applies to the pair. -/
theorem exponent_two_by_square_law : ExponentTwoAbelian G := by
  refine ⟨squares_iff_orders, fun h a b => commute_of_square_law ?_⟩
  rw [h (a * b), h a, h b, one_mul]

/-- `grp.foundations.exponent-two-abelian.proof-inversion-is-the-identity-map`.
Every element is its own inverse, and inversion reverses a product. -/
theorem exponent_two_by_inversion : ExponentTwoAbelian G := by
  refine ⟨squares_iff_orders, fun h a b => ?_⟩
  have own (x : G) : x = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_two, h x])
  calc
    a * b = (a * b)⁻¹ := own (a * b)
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [← own b, ← own a]

end Squares

end Arche.Lessons.GroupProofs.Foundations.PowersDivisionSquares
