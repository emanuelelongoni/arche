import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Claim4

open Pointwise

/-!
Certificate for the claim `m4` of `dev.grp.cosets.product-formula.ambiguity`, stated in the section
"What the set looks like".

`multiples n` is the subgroup `nℤ` of the integers, as a set, and `a +ᵥ multiples n` is its coset
`a + nℤ`. As in the reading, the cosets of `15ℤ` in `3ℤ` are counted by means of the cosets of `30ℤ`
in `6ℤ`: the rule `h + 30ℤ ↦ h + 15ℤ` is a bijection between them.
-/

/-- The subgroup `nℤ` of `ℤ`, as a set. -/
abbrev multiples (n : ℤ) : Set ℤ := (AddSubgroup.zmultiples n : AddSubgroup ℤ)

theorem mem_multiples (n a : ℤ) : a ∈ multiples n ↔ n ∣ a := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [mul_comm]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [mul_comm]⟩

theorem mem_coset (n a x : ℤ) : x ∈ a +ᵥ multiples n ↔ n ∣ x - a := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_multiples, vadd_eq_add, neg_add_eq_sub]

theorem coset_eq_iff (n a b : ℤ) : a +ᵥ multiples n = b +ᵥ multiples n ↔ n ∣ a - b := by
  constructor
  · intro e
    rw [← mem_coset, ← e, mem_coset, sub_self]
    exact dvd_zero n
  · intro d
    ext x
    rw [mem_coset, mem_coset, ← sub_add_sub_cancel x a b]
    exact (dvd_add_left d).symm

/-- The cosets `a + nℤ` with `a` in `mℤ`. -/
def cosetsIn (n m : ℤ) : Set (Set ℤ) := (fun a => a +ᵥ multiples n) '' multiples m

/-- If `m` divides `n`, the cosets of `nℤ` with union `mℤ` are the cosets `a + nℤ` with `a` in
`mℤ`, and no other family of cosets has this union. -/
theorem union_iff {n m : ℤ} (d : m ∣ n) (𝒟 : Set (Set ℤ))
    (h𝒟 : ∀ C ∈ 𝒟, ∃ a : ℤ, C = a +ᵥ multiples n) :
    ⋃₀ 𝒟 = multiples m ↔ 𝒟 = cosetsIn n m := by
  have self (a : ℤ) : a ∈ a +ᵥ multiples n := (mem_coset n a a).2 (by simp)
  constructor
  · intro u
    ext C
    constructor
    · intro hC
      obtain ⟨a, rfl⟩ := h𝒟 C hC
      exact ⟨a, u ▸ ⟨_, hC, self a⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rw [← u] at ha
      obtain ⟨C, hC, haC⟩ := ha
      obtain ⟨b, rfl⟩ := h𝒟 C hC
      have e : a +ᵥ multiples n = b +ᵥ multiples n :=
        (coset_eq_iff n a b).2 ((mem_coset n b a).1 haC)
      show a +ᵥ multiples n ∈ 𝒟
      rwa [e]
  · rintro rfl
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
      rw [mem_multiples] at ha ⊢
      have := dvd_add (d.trans ((mem_coset n a x).1 hx)) ha
      rwa [sub_add_cancel] at this
    · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, self x⟩

/-- `6ℤ` is made of five cosets of `30ℤ`: those of `0, 6, 12, 18, 24`. -/
theorem five_below : (cosetsIn 30 6).ncard = 5 := by
  have e : cosetsIn 30 6 = (fun i : ℤ => (6 * i) +ᵥ multiples 30) '' Set.Ico 0 5 := by
    ext C
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_multiples] at ha
      refine ⟨a / 6 % 5, ⟨by omega, by omega⟩, (coset_eq_iff _ _ _).2 (by omega)⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨6 * i, (mem_multiples _ _).2 (Dvd.intro i rfl), rfl⟩
  rw [e, Set.InjOn.ncard_image]
  · rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    rfl
  · intro i hi j hj h
    have := (coset_eq_iff _ _ _).1 h
    have := hi.1; have := hi.2; have := hj.1; have := hj.2
    omega

/-- `h + 30ℤ ↦ h + 15ℤ` is a bijection from the cosets of `30ℤ` in `6ℤ` to the cosets of `15ℤ` in
`3ℤ`. The image of a coset `C` is `C + 15ℤ`. -/
theorem below_to_above :
    Set.BijOn (fun C => C + multiples 15) (cosetsIn 30 6) (cosetsIn 15 3) := by
  have rule (h : ℤ) : (h +ᵥ multiples 30) + multiples 15 = h +ᵥ multiples 15 := by
    ext x
    rw [mem_coset]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [mem_coset] at hy
      rw [mem_multiples] at hz
      show 15 ∣ y + z - h
      omega
    · intro d
      exact ⟨h, (mem_coset _ _ _).2 (by simp), x - h, (mem_multiples _ _).2 d,
        add_sub_cancel h x⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    rw [mem_multiples] at hh
    exact ⟨h, (mem_multiples _ _).2 (by omega), (rule h).symm⟩
  · rintro _ ⟨h, hh, rfl⟩ _ ⟨h', hh', rfl⟩ e
    -- the difference `h - h'` lies in `15ℤ`, and in `6ℤ` in any case
    have e : h +ᵥ multiples 15 = h' +ᵥ multiples 15 := by rw [← rule, ← rule]; exact e
    rw [coset_eq_iff] at e
    rw [mem_multiples] at hh hh'
    exact (coset_eq_iff _ _ _).2 (by omega)
  · rintro _ ⟨a, ha, rfl⟩
    rw [mem_multiples] at ha
    -- `6 · 3 - 15 = 3`, so `6a` and `a` differ by a multiple of `15`
    refine ⟨(6 * a) +ᵥ multiples 30, ⟨6 * a, (mem_multiples _ _).2 (Dvd.intro a rfl), rfl⟩, ?_⟩
    exact (rule _).trans ((coset_eq_iff _ _ _).2 (by omega))

theorem five_above : (cosetsIn 15 3).ncard = 5 := by
  rw [← below_to_above.image_eq, below_to_above.injOn.ncard_image, five_below]

theorem infinite_multiples {n : ℤ} (hn : n ≠ 0) : (multiples n).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => n * k)
    (fun _ _ e => mul_left_cancel₀ hn e) fun k => (mem_multiples _ _).2 (Dvd.intro k rfl)

theorem exactly {n m : ℤ} (d : m ∣ n) (five : (cosetsIn n m).ncard = 5) :
    ∃ 𝒞 : Set (Set ℤ), 𝒞.ncard = 5 ∧ (∀ C ∈ 𝒞, ∃ a : ℤ, C = a +ᵥ multiples n) ∧
      ⋃₀ 𝒞 = multiples m ∧
      ∀ 𝒟 : Set (Set ℤ), (∀ C ∈ 𝒟, ∃ a : ℤ, C = a +ᵥ multiples n) →
        ⋃₀ 𝒟 = multiples m → 𝒟 = 𝒞 := by
  have cosets : ∀ C ∈ cosetsIn n m, ∃ a : ℤ, C = a +ᵥ multiples n := by
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  exact ⟨cosetsIn n m, five, cosets, (union_iff d _ cosets).2 rfl,
    fun 𝒟 h𝒟 => (union_iff d 𝒟 h𝒟).1⟩

/-- The claim `m4`. That `mℤ` is the union of exactly five cosets of `nℤ` is said so: some set of
five cosets has the union `mℤ`, and it is the only set of cosets with this union. -/
theorem certificate :
    multiples 6 + multiples 15 = multiples 3 ∧
    multiples 6 ∩ multiples 15 = multiples 30 ∧
    ((multiples 6).Infinite ∧ (multiples 15).Infinite ∧ (multiples 3).Infinite ∧
      (multiples 30).Infinite) ∧
    (∃ 𝒞 : Set (Set ℤ), 𝒞.ncard = 5 ∧ (∀ C ∈ 𝒞, ∃ a : ℤ, C = a +ᵥ multiples 15) ∧
      ⋃₀ 𝒞 = multiples 3 ∧
      ∀ 𝒟 : Set (Set ℤ), (∀ C ∈ 𝒟, ∃ a : ℤ, C = a +ᵥ multiples 15) →
        ⋃₀ 𝒟 = multiples 3 → 𝒟 = 𝒞) ∧
    (∃ 𝒞 : Set (Set ℤ), 𝒞.ncard = 5 ∧ (∀ C ∈ 𝒞, ∃ a : ℤ, C = a +ᵥ multiples 30) ∧
      ⋃₀ 𝒞 = multiples 6 ∧
      ∀ 𝒟 : Set (Set ℤ), (∀ C ∈ 𝒟, ∃ a : ℤ, C = a +ᵥ multiples 30) →
        ⋃₀ 𝒟 = multiples 6 → 𝒟 = 𝒞) := by
  refine ⟨?_, ?_, ⟨infinite_multiples (by decide), infinite_multiples (by decide),
    infinite_multiples (by decide), infinite_multiples (by decide)⟩,
    exactly (by decide) five_above, exactly (by decide) five_below⟩
  · ext x
    rw [mem_multiples]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [mem_multiples] at ha hb
      show 3 ∣ a + b
      omega
    · intro d
      -- `x = 6x - 5x`
      exact ⟨6 * x, (mem_multiples _ _).2 (by omega), -5 * x, (mem_multiples _ _).2 (by omega),
        show 6 * x + -5 * x = x by omega⟩
  · ext x
    rw [Set.mem_inter_iff, mem_multiples, mem_multiples, mem_multiples]
    omega

end Arche.Developments.ProductFormulaAmbiguity.Claim4
