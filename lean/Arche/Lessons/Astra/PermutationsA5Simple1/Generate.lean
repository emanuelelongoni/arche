import Arche.Lessons.Astra.PermutationsAlternatingGroup1.Spare
import Arche.Lessons.Astra.PermutationsAlternatingGroup1.Pair

namespace Arche.Lessons.Astra.PermutationsA5Simple1.Generate
open Equiv Equiv.Perm Subgroup Arche.Lessons.Astra.PermutationsAlternatingGroup1
variable {n : ℕ} (N : Subgroup (alternatingGroup (Fin n))) [hN : N.Normal]
  (x : alternatingGroup (Fin n))

private lemma conjugate (hx : x ∈ N) (g : Perm (Fin n)) (hg : sign g = 1) :
    g * x.val * g⁻¹ ∈ N.map (alternatingGroup (Fin n)).subtype :=
  ⟨_,hN.conj_mem x hx ⟨g,mem_alternatingGroup.mpr hg⟩,rfl⟩

/-- In degree at least five use a spare transposition. In smaller degrees
an odd relabeling can be repaired by using the inverse cycle in N. -/
theorem generate (hx : x ∈ N) (ht : x.val.IsThreeCycle) : N = ⊤ := by
  have all : alternatingGroup (Fin n) ≤ N.map (alternatingGroup (Fin n)).subtype := by
    conv_lhs => rw [← Pair.pairing n]
    rw [closure_le]
    intro y hy
    change IsThreeCycle y at hy
    by_cases h : 5 ≤ n
    · obtain ⟨g,hg,e⟩ := Spare.parity (by simpa using h) x.val y ht hy
      exact e ▸ conjugate N x hx g hg
    · obtain ⟨g,e⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr
        (ht.cycleType.trans hy.cycleType.symm))
      rcases Int.units_eq_one_or (sign g) with even|odd
      · exact e ▸ conjugate N x hx g even
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < x.val.supportFinset.card by
        rw [ht.card_supportFinset]; decide)
      let s := swap a (x.val a)
      have neg : sign s = -1 := sign_swap (by intro eq; exact (by simpa using ha : x.val a ≠ a) eq.symm)
      have inv : s * x.val⁻¹ * s⁻¹ = x.val := by
        have form := ht.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha
        unfold s
        conv_lhs => arg 1; arg 2; arg 1; rw [form]
        simpa [mul_assoc] using form.symm
      have even : sign (g*s) = 1 := by rw [map_mul,odd,neg,Int.units_mul_self]
      have u := conjugate N x⁻¹ (N.inv_mem hx) (g*s) even
      have eq : g*s*(x⁻¹).val*(g*s)⁻¹ = y := by
        change g*s*x.val⁻¹*(g*s)⁻¹ = _
        rw [mul_inv_rev,← mul_assoc,mul_assoc g s,mul_assoc g,inv,e]
      exact eq ▸ u
  apply top_unique
  intro z _
  obtain ⟨w,hw,e⟩ := all z.property
  exact (Subtype.ext e : w = z) ▸ hw

theorem small {n : ℕ} (h : n ≤ 2) (x : Perm (Fin n)) : ¬ x.IsThreeCycle := by
  intro hx
  have le := Finset.card_le_univ x.supportFinset
  rw [hx.card_supportFinset,Fintype.card_fin] at le
  omega

theorem certificate : (type_of% (@generate)) ∧ (type_of% (@small)) := ⟨@generate,@small⟩

end Arche.Lessons.Astra.PermutationsA5Simple1.Generate
