import Arche.Lessons.First.W2Sequences.Splice
import Arche.Lessons.First.W2Sequences.Sections

/-! Two examples with the clock of twelve hours: a sequence with four terms, cut in two, and the
question whether `ℤ/12` and `ℤ/8` come apart into smaller clocks. -/

namespace Arche.Lessons.First.W2Sequences.Clocks

open Function Ends Short

/-! ## One sequence with four terms, cut in two -/

/-- The image of multiplication by `8` on `ℤ/12`. -/
def Z : Submodule ℤ (ZMod 12) := LinearMap.range (mul 12 8)

theorem Z_eq : (Z : Set (ZMod 12)) = {0, 4, 8} := range_eq_of _ _ (by decide)

/-- `Z` is the kernel of the last map. -/
theorem Z_eq_ker : Z = LinearMap.ker rem4 := exact_eight.2.2.1

/-- Multiplication by `8`, with values in `Z`. -/
def onto : ZMod 12 →ₗ[ℤ] Z := (mul 12 8).rangeRestrict

theorem onto_coe (x : ZMod 12) : (onto x : ZMod 12) = 8 * x := rfl

/-- The first short sequence: `0 → ℤ/4 → ℤ/12 → Z → 0`. -/
theorem first : ShortExact three onto :=
  ⟨exact_eight.1, exact_eight.2.1.trans (LinearMap.ker_rangeRestrict _).symm,
    (exact_right _).mpr (LinearMap.surjective_rangeRestrict _)⟩

/-- The second short sequence: `0 → Z → ℤ/12 → ℤ/4 → 0`. -/
theorem second : ShortExact Z.subtype rem4 :=
  ⟨(exact_left _).mpr Subtype.val_injective, (Submodule.range_subtype _).trans Z_eq_ker,
    exact_eight.2.2.2⟩

theorem card_Z : Nat.card Z = 3 := by
  have h : (Z : Set (ZMod 12)) = (({0, 4, 8} : Finset (ZMod 12)) : Set (ZMod 12)) := by
    rw [Z_eq]; simp
  change Nat.card (Z : Set (ZMod 12)) = 3
  rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- Three numbers go to each remainder modulo `4`. -/
theorem fibre (r : ZMod 4) : Set.ncard {x : ZMod 12 | rem4 x = r} = 3 := by
  have h : {x : ZMod 12 | rem4 x = r} = ((Finset.univ.filter fun x => rem4 x = r :
      Finset (ZMod 12)) : Set (ZMod 12)) := by ext; simp
  rw [h, Set.ncard_coe_finset]
  clear h
  revert r; decide

/-- Certifies `mod.sequences.eg-cut`. The sizes `12 = 4 · 3` and `12 = 3 · 4` are read off from the
two short sequences, and the size of `Z` cancels. -/
theorem eg_cut :
    -- The sequence
    (three 1 = 3 ∧ (∀ x, mul 12 8 x = 8 * x) ∧ (∀ b : ℕ, rem4 (b : ZMod 12) = (b : ZMod 4)) ∧
      ExactAt (fromZero ℤ (ZMod 4)) three ∧ ExactAt three (mul 12 8) ∧
      ExactAt (mul 12 8) rem4 ∧ ExactAt rem4 (toZero ℤ (ZMod 4))) ∧
    -- The cut
    ((Z : Set (ZMod 12)) = {0, 4, 8} ∧ Z = LinearMap.range (mul 12 8) ∧ Z = LinearMap.ker rem4 ∧
      (∀ x, (onto x : ZMod 12) = 8 * x) ∧ ShortExact three onto ∧ ShortExact Z.subtype rem4 ∧
      Z.subtype ∘ₗ onto = mul 12 8 ∧
      {x | (onto x : ZMod 12) = 0} = {0, 3, 6, 9} ∧ {x | (onto x : ZMod 12) = 8} = {1, 4, 7, 10} ∧
      {x | (onto x : ZMod 12) = 4} = {2, 5, 8, 11} ∧
      ∀ r, Set.ncard {x : ZMod 12 | rem4 x = r} = 3) ∧
    -- The sizes
    (Nat.card Z = 3 ∧ Nat.card (ZMod 12) = Nat.card (ZMod 4) * Nat.card Z ∧
      Nat.card (ZMod 12) = Nat.card Z * Nat.card (ZMod 4) ∧ 12 = 4 * 3 ∧ 12 = 3 * 4 ∧
      Nat.card (ZMod 4) * Nat.card (ZMod 12) = Nat.card (ZMod 12) * Nat.card (ZMod 4) ∧
      4 * 12 = 12 * 4) := by
  have c1 := ((counting _ _ first).1 inferInstance).2.2
  have c2 := ((counting _ _ second).1 inferInstance).2.2
  refine ⟨⟨by decide, fun _ => rfl,
    fun b => map_natCast (ZMod.castHom (by norm_num : 4 ∣ 12) (ZMod 4)) b,
     exact_eight⟩,
    ⟨Z_eq, rfl, Z_eq_ker, onto_coe, first, second, rfl, ?_, ?_, ?_, fibre⟩,
    card_Z, c1, c2, rfl, rfl, ?_, rfl⟩
  · ext x; change (8 : ZMod 12) * x = 0 ↔ _; revert x; decide
  · ext x; change (8 : ZMod 12) * x = 8 ↔ _; revert x; decide
  · ext x; change (8 : ZMod 12) * x = 4 ↔ _; revert x; decide
  · -- the second factor is `|Z| · 4`, the first factor on the right is `4 · |Z|`
    calc Nat.card (ZMod 4) * Nat.card (ZMod 12)
        = Nat.card (ZMod 4) * (Nat.card Z * Nat.card (ZMod 4)) := by rw [← c2]
      _ = (Nat.card (ZMod 4) * Nat.card Z) * Nat.card (ZMod 4) := (Nat.mul_assoc _ _ _).symm
      _ = Nat.card (ZMod 12) * Nat.card (ZMod 4) := by rw [← c1]

/-! ## Twelve hours come apart and eight do not -/

open Sections (IsSection fb gb sb gb_coe sb_coe sb_section all_exact)

/-- The subgroup `{0, 3, 6, 9}` is the kernel of the remainder modulo `3`. -/
theorem ker_gb : (LinearMap.ker gb : Set (ZMod 12)) = {0, 3, 6, 9} := ker_eq_of _ _ (by decide)

/-- Each hour is a sum of one number from `{0, 3, 6, 9}` and one from `{0, 4, 8}` in exactly one
way: the first is `f(a)`, the second is `s(c)`. -/
theorem two_parts (x : ZMod 12) : ∃! p : ZMod 12 × ZMod 12,
    p.1 ∈ ({0, 3, 6, 9} : Set (ZMod 12)) ∧ p.2 ∈ ({0, 4, 8} : Set (ZMod 12)) ∧ p.1 + p.2 = x := by
  have hf : (LinearMap.range fb : Set (ZMod 12)) = {0, 3, 6, 9} := range_eq_of _ _ (by decide)
  have hs : (LinearMap.range sb : Set (ZMod 12)) = {0, 4, 8} := range_eq_of _ _ (by decide)
  obtain ⟨p, hp, uniq⟩ := Sections.complement all_exact.2.1.1 all_exact.2.1.2.1 sb_section x
  refine ⟨(fb p.1, sb p.2), ⟨hf ▸ ⟨p.1, rfl⟩, hs ▸ ⟨p.2, rfl⟩, hp⟩, ?_⟩
  rintro ⟨y, z⟩ ⟨hy, hz, e⟩
  rw [← hf] at hy
  rw [← hs] at hz
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨c, rfl⟩ := hz
  rw [← uniq (a, c) e]

/-- The remainder modulo `2` on `ℤ/8`. -/
def r2 : ZMod 8 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- The remainder modulo `4` on `ℤ/8`. -/
def r4 : ZMod 8 →ₗ[ℤ] ZMod 4 :=
  (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4)).toAddMonoidHom.toIntLinearMap

/-- `2b = 0` in `ℤ/8` only for `b = 0` and `b = 4`. -/
theorem double_zero : ∀ b : ZMod 8, 2 * b = 0 ↔ b = 0 ∨ b = 4 := by decide

/-- A section would send `1` to an odd number `b` with `2b = 0`; there is none. -/
theorem no_section : ¬ ∃ s, IsSection r2 s := by
  rintro ⟨s, hs⟩
  have odd : r2 (s 1) = 1 := LinearMap.congr_fun hs 1
  have twice : 2 * s 1 = 0 := by
    have h : (2 : ℤ) • s 1 = 0 := by
      rw [← map_smul, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, map_zero]
    rwa [zsmul_eq_mul] at h
  rcases (double_zero _).mp twice with h | h <;> rw [h] at odd <;> exact absurd odd (by decide)

/-- For `ab = 8` and `a, b > 1` each element of `ℤ/a ⊕ ℤ/b` is killed by `4`. -/
theorem four_kills {a b : ℕ} (h : a * b = 8) (ha : 1 < a) (hb : 1 < b) (x : ZMod a × ZMod b) :
    4 • x = 0 := by
  have h4 : a ≤ 4 := by nlinarith
  interval_cases a
  · obtain rfl : b = 4 := by omega
    revert x; decide
  · omega
  · obtain rfl : b = 2 := by omega
    revert x; decide

/-- A linear map from `ℤ/8` to a group killed by `4` has at most four values. -/
theorem four_values {A : Type*} [AddCommGroup A] (h : ∀ x : A, 4 • x = 0) (φ : ZMod 8 →+ A) :
    (Set.range φ).ncard ≤ 4 := by
  classical
  have sub : Set.range φ ⊆ ((({0, 1, 2, 3} : Finset (ZMod 8)).image φ : Finset A) : Set A) := by
    rintro _ ⟨x, rfl⟩
    have key : ∀ x : ZMod 8, ∃ y ∈ ({0, 1, 2, 3} : Finset (ZMod 8)), ∃ z, x = y + 4 • z := by
      decide
    obtain ⟨y, hy, z, rfl⟩ := key x
    rw [map_add, map_nsmul, h, add_zero]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)
  refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by decide)

/-- Certifies `mod.sequences.eg-clocks`. `gb` is the remainder modulo `3` on `ℤ/12`, and `sb` is
`c ↦ 4c`. -/
theorem eg_clocks :
    -- Twelve: the quotient and the section
    ((LinearMap.ker gb : Set (ZMod 12)) = {0, 3, 6, 9} ∧
      (∀ b : ℤ, gb (b : ZMod 12) = (b : ZMod 3)) ∧
      (∃ e : (ZMod 12 ⧸ LinearMap.ker gb) ≃ₗ[ℤ] ZMod 3, ∀ x, e (Submodule.Quotient.mk x) = gb x) ∧
      gb 4 = 1 ∧ (3 * 4 : ZMod 12) = 0 ∧
      (∀ c : ℤ, sb (c : ZMod 3) = ((4 * c : ℤ) : ZMod 12)) ∧ IsSection gb sb ∧
      sb 0 = 0 ∧ sb 1 = 4 ∧ sb 2 = 8) ∧
    -- the sums
    ((∀ x : ZMod 12, ∃! p : ZMod 12 × ZMod 12, p.1 ∈ ({0, 3, 6, 9} : Set (ZMod 12)) ∧
        p.2 ∈ ({0, 4, 8} : Set (ZMod 12)) ∧ p.1 + p.2 = x) ∧
      (11 : ZMod 12) = 3 + 8 ∧ (7 : ZMod 12) = 3 + 4) ∧
    -- the two remainders
    (Injective (fun x : ZMod 12 => (rem4 x, gb x)) ∧
      (∀ x ∈ ({0, 4, 8} : Set (ZMod 12)), rem4 x = 0) ∧
      ∀ x ∈ ({0, 3, 6, 9} : Set (ZMod 12)), gb x = 0) ∧
    -- Eight: no section
    ((LinearMap.ker r2 : Set (ZMod 8)) = {0, 2, 4, 6} ∧
      (∃ e : (ZMod 8 ⧸ LinearMap.ker r2) ≃ₗ[ℤ] ZMod 2, ∀ x, e (Submodule.Quotient.mk x) = r2 x) ∧
      (∀ b : ZMod 8, 2 * b = 0 ↔ b = 0 ∨ b = 4) ∧ r2 0 = 0 ∧ r2 4 = 0 ∧
      ¬ ∃ s, IsSection r2 s) ∧
    -- the remainders modulo `4` and `2`
    ((∀ x, r2 x = rem2 (r4 x)) ∧ (Set.range fun x : ZMod 8 => (r4 x, r2 x)).ncard = 4) ∧
    -- no pair of smaller clocks does better
    ((∀ a b : ℕ, a * b = 8 → 1 < a → 1 < b →
        (∀ x : ZMod a × ZMod b, addOrderOf x ∣ 4) ∧
        (∀ φ : ZMod 8 →+ ZMod a × ZMod b, (Set.range φ).ncard ≤ 4) ∧
        IsEmpty (ZMod 8 ≃+ ZMod a × ZMod b)) ∧
      addOrderOf (1 : ZMod 8) = 8) := by
  have o8 : addOrderOf (1 : ZMod 8) = 8 := ZMod.addOrderOf_one 8
  refine ⟨⟨ker_gb, gb_coe, ⟨gb.quotKerEquivOfSurjective all_exact.2.1.2.2, fun _ => rfl⟩,
      by decide, by decide, sb_coe, sb_section, by decide, by decide, by decide⟩,
    ⟨two_parts, by decide, by decide⟩, ⟨?_, ?_, ?_⟩,
    ⟨ker_eq_of _ _ (by decide),
      ⟨r2.quotKerEquivOfSurjective (by unfold Surjective; decide), fun _ => rfl⟩,
      double_zero, by decide, by decide, no_section⟩,
    ⟨by decide, ?_⟩, fun a b h ha hb => ⟨fun x => ?_, ?_, ⟨fun e => ?_⟩⟩, o8⟩
  · -- a difference in both kernels is `0`
    have key : ∀ d : ZMod 12, rem4 d = 0 → gb d = 0 → d = 0 := by decide
    intro x y e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact sub_eq_zero.mp (key _ (by rw [map_sub, e1, sub_self]) (by rw [map_sub, e2, sub_self]))
  · intro x hx
    exact LinearMap.mem_ker.mp (Z_eq_ker ▸ (Z_eq ▸ hx : x ∈ (Z : Set (ZMod 12))))
  · intro x hx
    exact LinearMap.mem_ker.mp (ker_gb ▸ hx : x ∈ (LinearMap.ker gb : Set (ZMod 12)))
  · have h : (Set.range fun x : ZMod 8 => (r4 x, r2 x)) =
        ((Finset.univ.image fun x : ZMod 8 => (r4 x, r2 x) : Finset (ZMod 4 × ZMod 2)) :
          Set (ZMod 4 × ZMod 2)) := by simp
    rw [h, Set.ncard_coe_finset]
    decide
  · exact addOrderOf_dvd_of_nsmul_eq_zero (four_kills h ha hb x)
  · exact four_values (four_kills h ha hb)
  · have h1 := addOrderOf_dvd_of_nsmul_eq_zero (four_kills h ha hb (e 1))
    rw [AddEquiv.addOrderOf_eq, o8] at h1
    exact absurd h1 (by decide)

end Arche.Lessons.First.W2Sequences.Clocks
