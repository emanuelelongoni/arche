import Mathlib

set_option autoImplicit false

open Pointwise MulOpposite

namespace Arche.Drills.Items.Coset

/-!
Certificates for the first four drills of `library/drills/grp.cosets.coset.yaml`.

The left coset `aH` is `a • (H : Set G)`, in additive writing `a +ᵥ (H : Set G)`, the right coset `Ha`
is `op a • (H : Set G)`, and `gHg⁻¹` is the image of `H` under `x ↦ gxg⁻¹`.
-/

/-- `a + nℤ` as a set of integers. -/
abbrev res (n a : ℤ) : Set ℤ := a +ᵥ (AddSubgroup.zmultiples n : Set ℤ)

theorem mem_res (n a x : ℤ) : x ∈ res n a ↔ n ∣ x - a := by
  rw [res, mem_leftAddCoset_iff, SetLike.mem_coe, Int.mem_zmultiples_iff, neg_add_eq_sub]

theorem res_iff (n a b : ℤ) : res n a = res n b ↔ n ∣ b - a := by
  rw [res, res, leftAddCoset_eq_iff, Int.mem_zmultiples_iff, neg_add_eq_sub]

/-- Drill `grp.cosets.coset/coset-in-the-integers`. Of the six options `13`, `-2` and `-7` are in
`3 + 5ℤ`, and `5`, `-3` and `0` are not. A number is in it exactly when its difference from `3` is a
multiple of `5`; the differences are the ones in the explanation. -/
theorem coset_in_the_integers :
    (∀ x : ℤ, x ∈ res 5 3 ↔ (5 : ℤ) ∣ x - 3) ∧
    ((13 : ℤ) ∈ res 5 3 ∧ (5 : ℤ) ∉ res 5 3 ∧ (-2 : ℤ) ∈ res 5 3 ∧ (-3 : ℤ) ∉ res 5 3 ∧
      (-7 : ℤ) ∈ res 5 3 ∧ (0 : ℤ) ∉ res 5 3) ∧
    ((13 : ℤ) = 3 + 10 ∧ (-2 : ℤ) = 3 - 5 ∧ (-7 : ℤ) = 3 - 10) ∧
    ((5 : ℤ) - 3 = 2 ∧ (-3 : ℤ) - 3 = -6 ∧ (0 : ℤ) - 3 = -3) := by
  refine ⟨fun x => mem_res 5 3 x, ?_, by decide, by decide⟩
  simp only [mem_res]; decide

/-- Drill `grp.cosets.coset/which-holds-e`. In every group, if `g ∉ H` then `e` is not in `gH` and not
in `Hg`, and it is in `gHg⁻¹`. The set `gHg⁻¹` is a subgroup for every `g`, and it is not `gH` when
`g ∉ H`. If `gh = e` or `hg = e` with `h ∈ H`, then `g = h⁻¹`, which is in `H`. -/
theorem which_holds_e (G : Type*) [Group G] (H : Subgroup G) (g : G) :
    (g ∉ H → (1 : G) ∉ g • (H : Set G) ∧ (1 : G) ∉ op g • (H : Set G) ∧
      (1 : G) ∈ (fun x => g * x * g⁻¹) '' (H : Set G) ∧
      g • (H : Set G) ≠ (fun x => g * x * g⁻¹) '' (H : Set G)) ∧
    g * 1 * g⁻¹ = 1 ∧
    (∃ M : Subgroup G, (M : Set G) = (fun x => g * x * g⁻¹) '' (H : Set G)) ∧
    (∀ h ∈ H, g * h = 1 ∨ h * g = 1 → g = h⁻¹ ∧ g ∈ H) := by
  have hc : (1 : G) ∈ (fun x => g * x * g⁻¹) '' (H : Set G) := ⟨1, H.one_mem, by simp⟩
  have hl : g ∉ H → (1 : G) ∉ g • (H : Set G) := fun hg h => by
    rw [mem_leftCoset_iff] at h; exact hg (by simpa using h)
  refine ⟨fun hg => ⟨hl hg, fun h => ?_, hc, fun e => hl hg (e ▸ hc)⟩, by simp,
    ⟨H.map (MulAut.conj g).toMonoidHom, ?_⟩, fun h hh e => ?_⟩
  · rw [mem_rightCoset_iff] at h; exact hg (by simpa using h)
  · ext x; simp
  · have : g = h⁻¹ := e.elim eq_inv_of_mul_eq_one_left eq_inv_of_mul_eq_one_right
    exact ⟨this, this ▸ H.inv_mem hh⟩

/-- Drill `grp.cosets.coset/two-subgroups`. In every group, two left cosets of `H` that are both
subgroups are equal. A subgroup contains `e`, and a left coset contains `e` only if it is `H`. -/
theorem two_subgroups (G : Type*) [Group G] (H : Subgroup G) :
    (¬ ∃ a b : G, a • (H : Set G) ≠ b • (H : Set G) ∧
      (∃ M : Subgroup G, (M : Set G) = a • (H : Set G)) ∧
      ∃ N : Subgroup G, (N : Set G) = b • (H : Set G)) ∧
    (∀ M : Subgroup G, (1 : G) ∈ (M : Set G)) ∧
    (∀ a : G, (1 : G) ∈ a • (H : Set G) ↔ a • (H : Set G) = H) := by
  have key : ∀ a : G, (1 : G) ∈ a • (H : Set G) ↔ a • (H : Set G) = H := by
    intro a
    refine ⟨fun h => ?_, fun h => by rw [h]; exact H.one_mem⟩
    rw [mem_leftCoset_iff] at h
    have := (leftCoset_eq_iff H (x := a) (y := 1)).2 h
    rwa [one_smul] at this
  refine ⟨?_, fun M => M.one_mem, key⟩
  rintro ⟨a, b, hab, ⟨M, hM⟩, N, hN⟩
  exact hab (((key a).1 (hM ▸ M.one_mem)).trans ((key b).1 (hN ▸ N.one_mem)).symm)

/-- Drill `grp.cosets.coset/count-in-the-integers`. `7ℤ` has 7 different cosets, and `3 + 7ℤ` has 10
members from 1 to 70, namely `3, 10, …, 66`. Moving `7ℤ` by `7` gives `7ℤ` again, and moving it by a
number from 1 to 6 does not; every coset is `r + 7ℤ` for exactly one `r` from 0 to 6. -/
theorem count_in_the_integers :
    (Set.range (res 7)).ncard = 7 ∧
    {x : ℤ | 1 ≤ x ∧ x ≤ 70 ∧ x ∈ res 7 3}.ncard = 10 ∧
    (res 7 7 = (AddSubgroup.zmultiples (7 : ℤ) : Set ℤ) ∧
      ∀ r : ℤ, 0 < r → r < 7 → res 7 r ≠ (AddSubgroup.zmultiples (7 : ℤ) : Set ℤ)) ∧
    (∀ a : ℤ, ∃! r : ℤ, (0 ≤ r ∧ r ≤ 6) ∧ res 7 a = res 7 r) ∧
    {x : ℤ | 1 ≤ x ∧ x ≤ 70 ∧ x ∈ res 7 3} = {3, 10, 17, 24, 31, 38, 45, 52, 59, 66} := by
  have h0 : (AddSubgroup.zmultiples (7 : ℤ) : Set ℤ) = res 7 0 := (zero_vadd _ _).symm
  have hs : {x : ℤ | 1 ≤ x ∧ x ≤ 70 ∧ x ∈ res 7 3} = {3, 10, 17, 24, 31, 38, 45, 52, 59, 66} := by
    ext x
    simp only [mem_res, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hr : Set.range (res 7) = res 7 '' ((Finset.Icc 0 6 : Finset ℤ) : Set ℤ) := by
    ext C
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a % 7, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, by rw [res_iff]; omega⟩
    · rintro ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  refine ⟨?_, ?_, ?_, fun a => ⟨a % 7, ⟨by omega, by rw [res_iff]; omega⟩, ?_⟩, hs⟩
  · rw [hr, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    · decide
    · intro a ha b hb e
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      rw [res_iff] at e; omega
  · rw [hs]
    have : ({3, 10, 17, 24, 31, 38, 45, 52, 59, 66} : Set ℤ) =
        (({3, 10, 17, 24, 31, 38, 45, 52, 59, 66} : Finset ℤ) : Set ℤ) := by simp
    rw [this, Set.ncard_coe_finset]; decide
  · rw [h0]
    refine ⟨by rw [res_iff]; decide, fun r h1 h2 => ?_⟩
    rw [Ne, res_iff]; omega
  · rintro r ⟨hr, e⟩
    rw [res_iff] at e; omega

end Arche.Drills.Items.Coset
