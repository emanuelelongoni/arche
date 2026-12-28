import Arche.Lessons.GroupProofs.FreeWords1.AxisConjugacy
import Arche.Lessons.GroupProofs.FreeCentralisers1.Shared
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Commuting elements of a free group are powers of one element: the proof by the common axis. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeCentralisers1.CommutingByAxis

open FreeGroup FreeWords1.Shared FreeWords1.PeelConjugator FreeWords1.Axis FreeWords1.AxisConjugacy
  Shared

variable {X : Type*}

section

variable [DecidableEq X]

/-- What commutes with `c` carries the axis of `c` onto itself. -/
theorem mem_of_fix {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c)
    {v : FreeGroup X} (h : v * FreeGroup.mk c * v⁻¹ = FreeGroup.mk c) : v ∈ lineStabilizer c :=
  mem_lineStabilizer.mpr (image_axis hc hc cyc cyc h)

/-- `S(c)` is cyclic, by the injective homomorphism `τ` to the integers. -/
theorem exists_generator {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c) :
    ∃ t : FreeGroup X, Subgroup.zpowers t = lineStabilizer c := by
  obtain ⟨τ, inj, _⟩ := exists_tau hc cyc
  exact (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp (isCyclic_of_injective τ inj)

/-- `C(c) = S(c)`. -/
theorem centraliser_eq {c : List (X × Bool)} (hc : c ≠ []) (cyc : IsCyclicallyReduced c) :
    Subgroup.centralizer {FreeGroup.mk c} = lineStabilizer c := by
  ext v
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    exact mem_of_fix hc cyc (by rw [h.eq, mul_inv_cancel_right])
  · intro h
    obtain ⟨t, ht⟩ := exists_generator hc cyc
    have c' := self_mem hc
    rw [← ht] at h c'
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp c'
    rw [← hj]
    exact ((Commute.refl t).zpow_left i).zpow_right j

end

/-- Two elements commute iff they are powers of one element, by the axis. -/
theorem commuting_iff (u v : FreeGroup X) :
    u * v = v * u ↔ ∃ (t : FreeGroup X) (i j : ℤ), u = t ^ i ∧ v = t ^ j := by
  classical
  refine commuting_of_reduced (fun c hc cyc v h => ?_) u v
  -- `c` and `v` both lie in the cyclic group `S(c)`
  have v' := mem_of_fix hc cyc h
  have c' := self_mem hc
  obtain ⟨t, ht⟩ := exists_generator hc cyc
  rw [← ht] at v' c'
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp c'
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp v'
  exact ⟨t, i, j, hi.symm, hj.symm⟩

/-- `grp.free.commuting-elements.proof-common-axis-in-the-tree`. Two elements of a free group
commute iff they are powers of one element. The proof shows more: for a non-empty cyclically reduced
word `c`, the centraliser of `c` is the group `S(c)` of the elements that carry the axis of `c` in
the tree of reduced words onto itself; it is infinite cyclic; and each generator of it is the root
of `c` or its inverse. -/
theorem commuting_by_axis :
    (∀ u v : FreeGroup X,
      u * v = v * u ↔ ∃ (t : FreeGroup X) (i j : ℤ), u = t ^ i ∧ v = t ^ j) ∧
    ∀ c : List (X × Bool), c ≠ [] → IsCyclicallyReduced c →
      (∀ h : FreeGroup X, h ∈ Subgroup.centralizer {FreeGroup.mk c} ↔
        (h * ·) '' axis c = axis c) ∧
      IsCyclic (Subgroup.centralizer {FreeGroup.mk c}) ∧
      Infinite (Subgroup.centralizer {FreeGroup.mk c}) ∧
      ∀ (t r : FreeGroup X) (k : ℕ),
        Subgroup.zpowers t = Subgroup.centralizer {FreeGroup.mk c} →
        IsRoot (FreeGroup.mk c) r k → t = r ∨ t⁻¹ = r := by
  classical
  refine ⟨commuting_iff, fun c hc cyc => ?_⟩
  have S := centraliser_eq hc cyc
  have key := axis_lemma c hc cyc
  obtain ⟨S', hS', -, -, cy, inf⟩ := key.2.2
  have e : S' = Subgroup.centralizer {FreeGroup.mk c} := by
    ext h
    rw [hS', S, mem_lineStabilizer]
  subst e
  refine ⟨hS', cy, inf, fun t r k ht hr => ?_⟩
  -- `t ≠ e`, since it generates an infinite group
  have t1 : t ≠ 1 := by
    rintro rfl
    rw [Subgroup.zpowers_one_eq_bot] at ht
    rw [← ht] at inf
    exact not_finite (⊥ : Subgroup (FreeGroup X))
  have c' : FreeGroup.mk c ∈ Subgroup.zpowers t := by
    rw [ht]
    exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp c'
  -- `t` is not a proper power
  have prim : ¬ IsProperPower t := by
    rintro ⟨x, l, hl, hx⟩
    have hxc : x ∈ Subgroup.centralizer {FreeGroup.mk c} := by
      rw [Subgroup.mem_centralizer_singleton_iff, ← hi, hx]
      exact (((Commute.refl x).pow_right l).zpow_right i).eq
    rw [← ht] at hxc
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hxc
    have one : t ^ (s * l - 1) = 1 := by
      rw [zpow_sub_one, zpow_mul, hs, zpow_natCast, ← hx, mul_inv_cancel]
    have := (IsMulTorsionFree.zpow_eq_one_iff_right t1).mp one
    have : (l : ℤ) ∣ 1 := ⟨s, by rw [mul_comm]; omega⟩
    have := Int.le_of_dvd one_pos this
    omega
  have common : ∀ x : FreeGroup X, x ∈ Subgroup.zpowers t →
      ∃ (y : FreeGroup X) (a b : ℤ), x = y ^ a ∧ r = y ^ b := fun x hx => by
    refine (commuting_iff x r).mp ?_
    have hrc : r ∈ Subgroup.zpowers t := by
      rw [ht, Subgroup.mem_centralizer_singleton_iff, hr.eq]
      exact ((Commute.refl r).pow_right k).eq
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hrc
    rw [← zpow_add, ← zpow_add, add_comm]
  have i0 : i ≠ 0 := by
    rintro rfl
    refine ne_one hr.prim ((pow_eq_one_iff_left hr.ne_zero).mp ?_)
    rw [← hr.eq, ← hi, zpow_zero]
  rcases lt_or_gt_of_ne i0 with neg | pos
  · right
    refine (root_unique (k := i.natAbs) ⟨by omega, ?_, prim_inv prim⟩ hr
      (common _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers t)))).1
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -m := ⟨i.natAbs, by omega⟩
    rw [← hi, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, inv_pow]
  · left
    refine (root_unique (k := i.natAbs) ⟨by omega, ?_, prim⟩ hr
      (common _ (Subgroup.mem_zpowers t))).1
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le pos.le
    rw [← hi, zpow_natCast, Int.natAbs_natCast]

end Arche.Lessons.GroupProofs.FreeCentralisers1.CommutingByAxis
