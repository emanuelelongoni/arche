import Mathlib
import Arche.Lessons.CertFour.PermCycles.Shared

namespace Arche.Lessons.CertFour.PermCycles.Commutators

open Equiv Equiv.Perm Shared
open scoped commutatorElement

/-- Source: grp.permutations.commutator-shrinks-support.proof-regroup-the-commutator. The bound
is stated when `g` moves finitely many points. -/
theorem regroupTheCommutator {X : Type*} (G : Subgroup (Perm X)) (N : Subgroup G) [N.Normal]
    (x g : G) (hx : x ∈ N) :
    g * x * g⁻¹ * x⁻¹ ∈ N ∧
    supp ((g * x * g⁻¹ * x⁻¹ : G) : Perm X) ⊆
      supp (g : Perm X) ∪ (x : Perm X) '' supp (g : Perm X) ∧
    ((supp (g : Perm X)).Finite →
      (supp ((g * x * g⁻¹ * x⁻¹ : G) : Perm X)).Finite ∧
      (supp ((g * x * g⁻¹ * x⁻¹ : G) : Perm X)).ncard ≤ 2 * (supp (g : Perm X)).ncard) := by
  have mem : g * x * g⁻¹ * x⁻¹ ∈ N :=
    N.mul_mem (‹N.Normal›.conj_mem x hx g) (N.inv_mem hx)
  let γ : Perm X := g
  let ξ : Perm X := x
  have regroup : ((g * x * g⁻¹ * x⁻¹ : G) : Perm X) = γ * (ξ * γ⁻¹ * ξ⁻¹) := by
    simp [γ, ξ, mul_assoc]
  have second (y : X) : (ξ * γ⁻¹ * ξ⁻¹) y ≠ y ↔ γ⁻¹ (ξ⁻¹ y) ≠ ξ⁻¹ y := by
    rw [Perm.mul_apply, Perm.mul_apply, Ne, ← Perm.eq_inv_iff_eq]
  have inverse (y : X) : γ⁻¹ y ≠ y ↔ γ y ≠ y := by
    rw [Ne, Perm.inv_eq_iff_eq, eq_comm]
  have contain : supp ((g * x * g⁻¹ * x⁻¹ : G) : Perm X) ⊆ supp γ ∪ ξ '' supp γ := by
    rw [regroup]
    intro y hy
    by_contra out
    rw [Set.mem_union, not_or] at out
    have f1 : γ y = y := not_not.mp out.1
    have f2 : (ξ * γ⁻¹ * ξ⁻¹) y = y := by
      by_contra k
      exact out.2 ⟨ξ⁻¹ y, (inverse _).mp ((second y).mp k), by simp⟩
    exact hy (by rw [Perm.mul_apply, f2, f1])
  refine ⟨mem, contain, fun fin => ?_⟩
  have finU := fin.union (fin.image (x : Perm X))
  refine ⟨finU.subset contain, (Set.ncard_le_ncard contain finU).trans ?_⟩
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_image_of_injective _ (x : Perm X).injective, two_mul]

/-- Source: grp.permutations.commutators-in-sn.proof-sign-kills-commutators-and-one-explicit-commutator.
`List.formPerm [a, b, c]` is the cycle `a ↦ b ↦ c ↦ a`. -/
theorem commutatorsInSn (n : ℕ) :
    (∀ x y : Perm (Fin n), sign ⁅x, y⁆ = 1) ∧
    (∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      ⁅swap a b, swap a c⁆ = List.formPerm [a, b, c]) ∧
    (∀ z : Perm (Fin n), z.IsThreeCycle →
      ∃ s t : Perm (Fin n), s.IsSwap ∧ t.IsSwap ∧ z = ⁅s, t⁆) ∧
    Subgroup.closure {z : Perm (Fin n) | ∃ x y : Perm (Fin n), z = ⁅x, y⁆} = alternatingGroup (Fin n) := by
  have even (x y : Perm (Fin n)) : sign ⁅x, y⁆ = 1 := by
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_right_comm (sign x), mul_inv_cancel, one_mul, mul_inv_cancel]
  have explicit (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      ⁅swap a b, swap a c⁆ = List.formPerm [a, b, c] := by
    have square : ⁅swap a b, swap a c⁆ = (swap a b * swap a c) ^ 2 := by
      rw [commutatorElement_def, swap_inv, swap_inv, pow_two, mul_assoc, mul_assoc]
    let p := swap a b * swap a c
    have pa : p a = c := by simp [p, swap_apply_of_ne_of_ne ac.symm bc.symm]
    have pc : p c = b := by simp [p]
    have pb : p b = a := by simp [p, swap_apply_of_ne_of_ne ab.symm bc]
    rw [square, pow_two, List.formPerm_cons_cons, List.formPerm_pair]
    ext1 x
    change p (p x) = swap a b (swap b c x)
    by_cases xa : x = a
    · subst xa; rw [pa, pc, swap_apply_of_ne_of_ne ab ac, swap_apply_left]
    by_cases xb : x = b
    · subst xb; rw [pb, pa, swap_apply_left, swap_apply_of_ne_of_ne ac.symm bc.symm]
    by_cases xc : x = c
    · subst xc; rw [pc, pb, swap_apply_right, swap_apply_right]
    · have px : p x = x := by
        simp [p, swap_apply_of_ne_of_ne xa xc, swap_apply_of_ne_of_ne xa xb]
      rw [px, px, swap_apply_of_ne_of_ne xb xc, swap_apply_of_ne_of_ne xa xb]
  have three (z : Perm (Fin n)) (hz : z.IsThreeCycle) :
      ∃ s t : Perm (Fin n), s.IsSwap ∧ t.IsSwap ∧ z = ⁅s, t⁆ := by
    obtain ⟨x, hx, _⟩ := hz.isCycle
    have cyc : z.cycleOf x = z := hz.isCycle.cycleOf_eq hx
    have word : (z.toList x).formPerm = z := (formPerm_toList z x).trans cyc
    have len : (z.toList x).length = 3 := by
      rw [length_toList, cyc, hz.card_supportFinset]
    have nd := nodup_toList z x
    obtain ⟨a, b, c, e⟩ := List.length_eq_three.mp len
    rw [e] at word nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    exact ⟨swap a b, swap a c, swap_isSwap_iff.mpr nd.1.1, swap_isSwap_iff.mpr nd.1.2,
      word.symm.trans (explicit a b c nd.1.1 nd.1.2 nd.2.1).symm⟩
  refine ⟨even, explicit, three, le_antisymm ?_ ?_⟩
  · rw [Subgroup.closure_le]
    rintro z ⟨x, y, rfl⟩
    exact mem_alternatingGroup.mpr (even x y)
  · rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro z hz
    obtain ⟨s, t, _, _, e⟩ := three z hz
    exact Subgroup.subset_closure ⟨s, t, e⟩

end Arche.Lessons.CertFour.PermCycles.Commutators
