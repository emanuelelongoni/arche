import Arche.Developments.LagrangeEqualCosets.Shared
import Mathlib.GroupTheory.Index

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Claim7

open Shared

/-!
Certificate for the claim `m7` of `dev.grp.cosets.lagrange.equal-cosets`, stated at the end of
the section "When the group is infinite" and in the section "Problems".

The bijections are `k ↦ nk` from `ℤ` to `nℤ`. The indices are found by counting: every integer lies in
the coset of exactly one of the remainders `0, 1` (or `0, 1, 2`). The right coset `Ha` is the image
of `H` under `h ↦ ha`.
-/

/-- For `n ≠ 0` the rule `k ↦ nk` is a bijection from `ℤ` to `nℤ`. -/
theorem copy {n : ℤ} (hn : n ≠ 0) : Nonempty (ℤ ≃ AddSubgroup.zmultiples n) := by
  refine ⟨Equiv.ofBijective (fun k => ⟨n * k, (mem_multiples n _).2 (Dvd.intro k rfl)⟩) ⟨?_, ?_⟩⟩
  · intro k l e
    exact mul_left_cancel₀ hn (congrArg Subtype.val e)
  · rintro ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := (mem_multiples n x).1 hx
    exact ⟨k, rfl⟩

/-- If every integer differs by a multiple of `n` from exactly one of `0, …, m - 1`, the index of
`nℤ` is `m`. -/
theorem index_eq {n : ℤ} {m : ℕ} (inj : ∀ i j : Fin m, n ∣ -(i : ℤ) + j → i = j)
    (surj : ∀ x : ℤ, ∃ i : Fin m, n ∣ -(i : ℤ) + x) : (AddSubgroup.zmultiples n).index = m := by
  let f (i : Fin m) : ℤ ⧸ AddSubgroup.zmultiples n := ((i : ℤ) : ℤ ⧸ AddSubgroup.zmultiples n)
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact inj i j ((mem_multiples n _).1 (QuotientAddGroup.eq.1 e))
    · intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨i, hi⟩ := surj x
      exact ⟨i, QuotientAddGroup.eq.2 ((mem_multiples n _).2 hi)⟩
  rw [AddSubgroup.index, ← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

/-- The claim `m7`. -/
theorem certificate :
    Nonempty (AddSubgroup.zmultiples (2 : ℤ) ≃ AddSubgroup.zmultiples (3 : ℤ)) ∧
    Nonempty (ℤ ≃ AddSubgroup.zmultiples (2 : ℤ)) ∧
    (AddSubgroup.zmultiples (2 : ℤ)).index = 2 ∧
    (AddSubgroup.zmultiples (3 : ℤ)).index = 3 ∧
    -- the criterion for right cosets `Ha`, `Hb`
    ∀ (G : Type*) [Group G] (H : Subgroup G) (a b : G),
      ((fun h => h * a) '' (H : Set G) = (fun h => h * b) '' (H : Set G) ↔ a * b⁻¹ ∈ H) := by
  obtain ⟨two⟩ := copy (n := 2) (by decide)
  obtain ⟨three⟩ := copy (n := 3) (by decide)
  refine ⟨⟨two.symm.trans three⟩, ⟨two⟩, ?_, ?_, fun G _ H a b => ⟨fun e => ?_, fun hab => ?_⟩⟩
  · refine index_eq (fun i j d => Fin.ext (by omega)) fun x => ⟨⟨(x % 2).toNat, by omega⟩, ?_⟩
    show 2 ∣ -(((x % 2).toNat : ℕ) : ℤ) + x
    omega
  · refine index_eq (fun i j d => Fin.ext (by omega)) fun x => ⟨⟨(x % 3).toNat, by omega⟩, ?_⟩
    show 3 ∣ -(((x % 3).toNat : ℕ) : ℤ) + x
    omega
  · -- `a` lies in `Ha = Hb`, so `a = hb`
    obtain ⟨h, hh, hb⟩ : a ∈ (fun h => h * b) '' (H : Set G) := e ▸ ⟨1, H.one_mem, one_mul a⟩
    have hb : h * b = a := hb
    rwa [← hb, mul_inv_cancel_right]
  · ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h * (a * b⁻¹), H.mul_mem hh hab, show h * (a * b⁻¹) * b = h * a by
        rw [mul_assoc, inv_mul_cancel_right]⟩
    · rintro ⟨h, hh, rfl⟩
      refine ⟨h * (a * b⁻¹)⁻¹, H.mul_mem hh (H.inv_mem hab), ?_⟩
      show h * (a * b⁻¹)⁻¹ * a = h * b
      rw [mul_inv_rev, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

end Arche.Developments.LagrangeEqualCosets.Claim7
