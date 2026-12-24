import Mathlib

open Polynomial Set
namespace Arche.Lessons.Approximation.Transcendental

private def box (h : ℕ) : Set ℤ[X] :=
  {p | p ≠ 0 ∧ p.natDegree ≤ h ∧ ∀ i, p.coeff i ∈ Icc (-(h:ℤ)) h}

private theorem finiteBox (h : ℕ) : (box h).Finite := by
  let code := fun p : ℤ[X] => fun i : Fin (h+1) => p.coeff i
  apply Set.Finite.of_injOn (f := code) (t := {v | ∀ i, v i ∈ Icc (-(h:ℤ)) h})
  · exact fun _ hp i => hp.2.2 i
  · intro p hp q hq he
    ext i
    by_cases hi : i ≤ h
    · exact congrFun he ⟨i, by omega⟩
    · rw [coeff_eq_zero_of_natDegree_lt (hp.2.1.trans_lt (lt_of_not_ge hi)),
          coeff_eq_zero_of_natDegree_lt (hq.2.1.trans_lt (lt_of_not_ge hi))]
  · exact Set.Finite.pi' fun _ => finite_Icc ..

private theorem inBox (p : ℤ[X]) (hp : p ≠ 0) : ∃ h, p ∈ box h := by
  let h := p.natDegree + p.support.sup (fun i => (p.coeff i).natAbs) + 1
  refine ⟨h,hp,by unfold h; omega,fun i => ?_⟩
  have hb : (p.coeff i).natAbs ≤ h := by
    by_cases hi : i ∈ p.support
    · have := Finset.le_sup (f := fun j => (p.coeff j).natAbs) hi
      unfold h
      omega
    · simp [notMem_support_iff.mp hi]
  constructor <;> omega

/-- nt.approx.transcendental-count.proof. Enumerate height boxes, then remove the
countable union of their finite root sets from each nonempty open interval. -/
theorem count :
    {x : ℝ | IsAlgebraic ℤ x}.Countable ∧
    ∀ x y : ℝ, x < y → ¬ {t ∈ Ioo x y | Transcendental ℤ t}.Countable := by
  have hc : {x : ℝ | IsAlgebraic ℤ x}.Countable := by
    have hu : (⋃ h : ℕ, ⋃ p ∈ box h, (↑(p.aroots ℝ).toFinset : Set ℝ)).Countable :=
      countable_iUnion fun h => ((finiteBox h).biUnion fun p _ => (p.aroots ℝ).toFinset.finite_toSet).countable
    apply hu.mono
    rintro x ⟨p,hp,hx⟩
    obtain ⟨h,hh⟩ := inBox p hp
    exact mem_iUnion.mpr ⟨h, mem_iUnion₂.mpr ⟨p,hh,Multiset.mem_toFinset.mpr
      (mem_aroots.mpr ⟨hp,hx⟩)⟩⟩
  refine ⟨hc, fun x y hxy ht => hxy.not_ge (Cardinal.Real.Ioo_countable_iff.mp ?_)⟩
  apply (hc.union ht).mono
  intro t h
  exact or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩

end Arche.Lessons.Approximation.Transcendental

