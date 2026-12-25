import Arche.Developments.TwiceOnFourHours.Claim4

set_option autoImplicit false

namespace Arche.Drills.Items.TwiceOnFourHours

/-!
Certificates for the drills of `library/drills/dev.mod.sequences.ends.twice-on-four-hours.yaml`.

The clock with `n` hours is `ZMod n`. `ExactAt f g` says that what arrives under `f` is exactly what `g`
sends to `0`, and `ShortExact f g` says this at the three places of `0 → A → B → C → 0`. `mul n a` is
multiplication by `a` on `ℤ/n`.
-/

open Function Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.Short
open Arche.Developments.TwiceOnFourHours.Claim4 (mapsEquiv)

/-! ### Arrives and dies -/

/-- Drill `dev.mod.sequences.ends.twice-on-four-hours/count-both`. On the clock with `18` hours: `9` hours
arrive under `4`, `9` die under `9`, `3` arrive and `6` die under `6`. The rest is the explanation: which
hours these are, and which multiples of `9` and `6` are multiples of `18`. -/
theorem count_both :
    ({y : ZMod 18 | ∃ x, 4 * x = y}.ncard = 9 ∧ {x : ZMod 18 | 9 * x = 0}.ncard = 9 ∧
      {y : ZMod 18 | ∃ x, 6 * x = y}.ncard = 3 ∧ {x : ZMod 18 | 6 * x = 0}.ncard = 6) ∧
    {y : ZMod 18 | ∃ x, 4 * x = y} = {0, 2, 4, 6, 8, 10, 12, 14, 16} ∧
    {y : ZMod 18 | ∃ x, 6 * x = y} = {0, 6, 12} ∧
    (∀ x : ℕ, 18 ∣ 9 * x ↔ Even x) ∧ (∀ x : ℕ, 18 ∣ 6 * x ↔ 3 ∣ x) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun x => ?_, fun x => by omega⟩
  · rw [Set.ncard_eq_toFinset_card']; decide
  · rw [Set.ncard_eq_toFinset_card']; decide
  · rw [Set.ncard_eq_toFinset_card']; decide
  · rw [Set.ncard_eq_toFinset_card']; decide
  · ext y; revert y; decide
  · ext y; revert y; decide
  · rw [even_iff_two_dvd]; omega

/-- On `ℤ/n` multiplication by `b` sends exactly those hours to `0` that are values of multiplication
by `a`. -/
def KillsExactly (n a b : ℕ) : Prop := ∀ y : ZMod n, (b : ZMod n) * y = 0 ↔ ∃ x : ZMod n, (a : ZMod n) * x = y

/-- Drill `dev.mod.sequences.ends.twice-on-four-hours/which-pairs-are-exact`. Options 0, 2 and 3 have the
property, options 1 and 4 do not. In option 1 the hour `2` arrives and does not die. In option 4 it dies
and does not arrive. The last parts are the sets of hours that the explanation names. -/
theorem which_pairs_are_exact :
    (KillsExactly 9 3 3 ∧ ¬ KillsExactly 12 2 3 ∧ KillsExactly 10 2 5 ∧ KillsExactly 10 4 5 ∧
      ¬ KillsExactly 12 6 6) ∧
    (((∃ x : ZMod 12, 2 * x = 2) ∧ (3 * 2 : ZMod 12) = 6 ∧ (6 : ZMod 12) ≠ 0) ∧
      (6 * 2 : ZMod 12) = 0 ∧ ¬ ∃ x : ZMod 12, 6 * x = 2) ∧
    (∀ y : ZMod 9, (∃ x, 3 * x = y) ↔ y = 0 ∨ y = 3 ∨ y = 6) ∧
    (∀ y : ZMod 10, ((∃ x, 2 * x = y) ↔ Even y.val) ∧ ((∃ x, 4 * x = y) ↔ Even y.val) ∧
      (5 * y = 0 ↔ Even y.val)) ∧
    (∀ y : ZMod 12, ((∃ x, 6 * x = y) ↔ y = 0 ∨ y = 6) ∧ (6 * y = 0 ↔ Even y.val)) := by
  unfold KillsExactly
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide⟩

/-! ### Zeros at the ends -/

/-- Drill `dev.mod.sequences.ends.twice-on-four-hours/what-the-zeros-say`, for left modules over any ring.
Options 0, 1, 4 and 5 are always true. Options 2 and 3 are false for
`0 → ℤ → ℤ → ℤ/2 → 0`, where `f` doubles and `g` takes the remainder modulo `2`. -/
theorem what_the_zeros_say :
    (∀ (R A B C : Type*) [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C), ShortExact f g →
      Injective f ∧ (∀ a, g (f a) = 0) ∧ ((∀ c : C, c = 0) → Bijective f) ∧
        ((∀ a : A, a = 0) → Bijective g) ∧ Surjective g) ∧
    ((∀ a, times 2 a = 2 * a) ∧ (∀ a : ℤ, residue 2 a = (a : ZMod 2)) ∧
      ShortExact (times 2) (residue 2) ∧ ¬ Injective (residue 2) ∧ ¬ Surjective (times 2)) := by
  refine ⟨?_, fun a => by simp [times], fun a => by simp [residue], exact_times 2 (by norm_num),
    fun h => ?_, fun h => ?_⟩
  · intro R A B C _ _ _ _ _ _ _ f g h
    have inj := (exact_left f).1 h.1
    have sur := (exact_right g).1 h.2.2
    refine ⟨inj, fun a => (h.2.1.mem_iff _).2 ⟨a, rfl⟩, fun hC => ⟨inj, fun b => ?_⟩,
      fun hA => ⟨?_, sur⟩, sur⟩
    · exact (h.2.1.mem_iff b).1 (hC _)
    · rw [injective_iff_map_eq_zero]
      intro b hb
      obtain ⟨a, rfl⟩ := (h.2.1.mem_iff b).1 hb
      rw [hA a, map_zero]
  · exact absurd (@h 2 0 (by simp [residue]; decide)) (by norm_num)
  · obtain ⟨a, ha⟩ := h 1
    have : 2 * a = 1 := by simpa [times] using ha
    omega

/-- Drill `dev.mod.sequences.ends.twice-on-four-hours/kernel-and-cokernel`. The kernel of `x ↦ 8x` on
`ℤ/20` has `4` elements, namely `0, 5, 10, 15`. There is exactly one additive map from `ℤ/4` to `ℤ/6` that
sends `1` to `3`. It sends `a` to `3a`, its kernel `{0, 2}` has `2` elements, its values are `0` and `3`,
and its cokernel has `3` elements. -/
theorem kernel_and_cokernel :
    (Nat.card (mul 20 8).toAddMonoidHom.ker = 4 ∧
      (∀ x : ZMod 20, mul 20 8 x = 0 ↔ x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 15) ∧
      ∀ x : ℕ, 20 ∣ 8 * x ↔ 5 ∣ x) ∧
    (∃! φ : ZMod 4 →+ ZMod 6, φ 1 = 3) ∧
    ∀ φ : ZMod 4 →+ ZMod 6, φ 1 = 3 →
      Nat.card φ.ker = 2 ∧ Nat.card (ZMod 6 ⧸ φ.range) = 3 ∧
      (∀ a : ℕ, φ (a : ZMod 4) = ((3 * a : ℕ) : ZMod 6)) ∧
      (∀ a, φ a = 0 ↔ a = 0 ∨ a = 2) ∧ (∀ b, (∃ a, φ a = b) ↔ b = 0 ∨ b = 3) := by
  have k8 : ∀ x : ZMod 20, mul 20 8 x = 0 ↔ x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 15 := by decide
  refine ⟨⟨?_, k8, fun x => by omega⟩, ?_, fun φ hφ => ?_⟩
  · have e : ((mul 20 8).toAddMonoidHom.ker : Set (ZMod 20)) =
        (({0, 5, 10, 15} : Finset (ZMod 20)) : Set (ZMod 20)) := by
      ext x; simpa using k8 x
    change Nat.card ((mul 20 8).toAddMonoidHom.ker : Set (ZMod 20)) = 4
    rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
  · refine ⟨(mapsEquiv 4 (ZMod 6)).symm ⟨3, by decide⟩, ?_, fun ψ hψ => ?_⟩
    · exact congrArg Subtype.val ((mapsEquiv 4 (ZMod 6)).apply_symm_apply ⟨3, by decide⟩)
    · rw [Equiv.eq_symm_apply]; exact Subtype.ext hψ
  · have val : ∀ a : ℕ, φ (a : ZMod 4) = ((3 * a : ℕ) : ZMod 6) := fun a => by
      rw [← nsmul_one, map_nsmul, hφ, nsmul_eq_mul]; push_cast; ring
    have v' : ∀ a : ZMod 4, φ a = ((3 * a.val : ℕ) : ZMod 6) := fun a => by
      rw [← val, ZMod.natCast_zmod_val]
    have hk : ∀ a, φ a = 0 ↔ a = 0 ∨ a = 2 := by simp only [v']; decide
    have hr : ∀ b, (∃ a, φ a = b) ↔ b = 0 ∨ b = 3 := by simp only [v']; decide
    have cr : Nat.card φ.range = 2 := by
      have e : (φ.range : Set (ZMod 6)) = (({0, 3} : Finset (ZMod 6)) : Set (ZMod 6)) := by
        ext b; simpa using hr b
      change Nat.card (φ.range : Set (ZMod 6)) = 2
      rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    refine ⟨?_, ?_, val, hk, hr⟩
    · have e : (φ.ker : Set (ZMod 4)) = (({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)) := by
        ext a; simpa using hk a
      change Nat.card (φ.ker : Set (ZMod 4)) = 2
      rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    · have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
      rw [cr, Nat.card_zmod] at this
      omega

/-! ### Whole maps -/

/-- Drill `dev.mod.sequences.ends.twice-on-four-hours/maps-between-clocks`. There are `2`, `4` and `1` maps
that respect addition. In general such a map from `ℤ/n` to a commutative group `M` is known from its value
`m` at `1`, and `m` can be any element with `nm = 0`. The last line lists these elements. -/
theorem maps_between_clocks :
    (Nat.card (ZMod 4 →+ ZMod 6) = 2 ∧ Nat.card (ZMod 4 →+ ZMod 8) = 4 ∧
      Nat.card (ZMod 5 →+ ZMod 7) = 1) ∧
    (∀ (n : ℕ) (M : Type*) [AddCommGroup M],
      ∃ e : (ZMod n →+ M) ≃ {m : M // n • m = 0}, ∀ φ, (e φ : M) = φ 1) ∧
    ((∀ m : ZMod 6, 4 • m = 0 ↔ m = 0 ∨ m = 3) ∧
      (∀ m : ZMod 8, 4 • m = 0 ↔ m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6) ∧
      ∀ m : ZMod 7, 5 • m = 0 ↔ m = 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun n M _ => ⟨mapsEquiv n M, fun _ => rfl⟩, by decide, by decide, by decide⟩ <;>
    rw [Nat.card_congr (mapsEquiv _ _), Nat.card_eq_fintype_card] <;> decide

/-- Drill `dev.mod.sequences.ends.twice-on-four-hours/without-injectivity`. The answer is no: for the
remainder `f : ℤ → ℤ/2` and the identity `h` of `ℤ/2` every value of `h` is a value of `f`, but there is
no `k`, since every linear map from `ℤ/2` to `ℤ` is `0`. If `f` is injective, there is a `k`, for all
modules over any ring. -/
theorem without_injectivity :
    ((∀ a : ℤ, residue 2 a = (a : ZMod 2)) ∧
      (∀ m : ZMod 2, ∃ a : ℤ, residue 2 a = LinearMap.id (R := ℤ) m) ∧
      (¬ ∃ k : ZMod 2 →ₗ[ℤ] ℤ, ∀ m, residue 2 (k m) = LinearMap.id (R := ℤ) m) ∧
      ∀ k : ZMod 2 →ₗ[ℤ] ℤ, (∀ m, 2 * k m = k (2 * m) ∧ 2 * m = 0) ∧ k = 0) ∧
    ∀ (R A B M : Type*) [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup M] [Module R M] (f : A →ₗ[R] B) (h : M →ₗ[R] B), (∀ m, ∃ a, f a = h m) →
      Injective f → ∃ k : M →ₗ[R] A, ∀ m, f (k m) = h m := by
  have two : ∀ m : ZMod 2, 2 * m = 0 := by decide
  have dbl : ∀ (k : ZMod 2 →ₗ[ℤ] ℤ) m, 2 * k m = k (2 * m) := fun k m => by
    rw [two_mul, two_mul, map_add]
  have zero : ∀ k : ZMod 2 →ₗ[ℤ] ℤ, k = 0 := fun k => LinearMap.ext fun m => by
    have := dbl k m
    rw [two, map_zero] at this
    simpa using this
  refine ⟨⟨fun a => by simp [residue], fun m => ?_, ?_, fun k => ⟨fun m => ⟨dbl k m, two m⟩, zero k⟩⟩, ?_⟩
  · obtain ⟨a, rfl⟩ := ZMod.intCast_surjective m
    exact ⟨a, by simp [residue]⟩
  · rintro ⟨k, hk⟩
    have := hk 1
    rw [zero k, LinearMap.zero_apply, map_zero] at this
    exact absurd this (by decide)
  · intro R A B M _ _ _ _ _ _ _ f h hv inj
    choose k hk using hv
    exact ⟨{ toFun := k
             map_add' := fun m m' => inj (by rw [map_add, hk, hk, hk, map_add])
             map_smul' := fun r m => inj (by rw [RingHom.id_apply, map_smul, hk, hk, map_smul]) }, hk⟩

end Arche.Drills.Items.TwiceOnFourHours
