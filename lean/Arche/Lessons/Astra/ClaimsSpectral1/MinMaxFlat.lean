import Mathlib
namespace Arche.Lessons.Astra.ClaimsSpectral1.MinMaxFlat
open scoped RealInnerProductSpace Topology
open Finset
noncomputable section

variable {n : ℕ}
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Frame (n : ℕ) := OrthonormalBasis (Fin n) ℝ (V n)

def turn (q : Frame n) (i j : Fin n) (t : ℝ) (k : Fin n) : V n :=
  if k = i then Real.cos t • q i + Real.sin t • q j
  else if k = j then Real.cos t • q j - Real.sin t • q i
  else q k

lemma ortho (q : Frame n) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    Orthonormal ℝ (turn q i j t) := by
  rw [orthonormal_iff_ite]
  intro a b
  have h := orthonormal_iff_ite.mp q.orthonormal
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    subst_vars <;>
    simp_all only [turn, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, ite_false, ite_true, if_pos, if_neg] <;> simp_all [Ne.symm] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

def bad (T : V n →ₗ[ℝ] V n) (q : Frame n) :=
  univ.filter fun i => ⟪q i, T (q i)⟫ ≠ 0


lemma improve (T : V n →ₗ[ℝ] V n) (q : Frame n) {i j : Fin n}
    (hi : ⟪q i,T (q i)⟫ < 0) (hj : 0 < ⟪q j,T (q j)⟫) :
    ∃ p : Frame n, bad T p ⊂ bad T q := by
  have hij : i ≠ j := by rintro rfl; linarith
  let u := fun t : ℝ => Real.cos t • q i + Real.sin t • q j
  have hu : Continuous u := by unfold u; fun_prop
  have h : Continuous (fun t => ⟪u t,T (u t)⟫) :=
    hu.inner (T.continuous_of_finiteDimensional.comp hu)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:ℝ) ≤ Real.pi/2 by positivity)
    h.continuousOn (show (0:ℝ) ∈ Set.Icc ⟪u 0,T (u 0)⟫ ⟪u (Real.pi/2),T (u (Real.pi/2))⟫
      from ⟨by simpa [u] using hi.le,by simpa [u] using hj.le⟩)
  have ho := ortho q hij t
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [V])
  let p := OrthonormalBasis.mk ho hs.ge
  have hp : ⇑p = turn q i j t := OrthonormalBasis.coe_mk ho hs.ge
  have hz : i ∉ bad T p := by
    have he : p i = u t := by simp [hp, turn, u]
    simp [bad, he, ht]
  refine ⟨p, ?_, fun hsub => hz (hsub (mem_filter.mpr ⟨mem_univ _,hi.ne⟩))⟩
  intro k hk
  by_cases hki : k = i
  · exact False.elim (hz (hki ▸ hk))
  by_cases hkj : k = j
  · subst k
    exact mem_filter.mpr ⟨mem_univ _,hj.ne'⟩
  simpa [bad, hp, turn, hki, hkj] using hk

/-- The diagonal can be made zero for any real trace-zero matrix. -/
theorem flat (A : Matrix (Fin n) (Fin n) ℝ) (h : A.trace = 0) :
    ∃ q : Frame n, ∀ i, ⟪q i, Matrix.toEuclideanLin A (q i)⟫ = 0 := by
  classical
  let T := Matrix.toEuclideanLin A
  have ex : ∃ k, ∃ q : Frame n, (bad T q).card = k :=
    ⟨_, EuclideanSpace.basisFun (Fin n) ℝ, rfl⟩
  obtain ⟨q,hq⟩ := Nat.find_spec ex
  refine ⟨q, ?_⟩
  change ∀ i, ⟪q i,T (q i)⟫ = 0
  have hz : ∑ i, ⟪q i,T (q i)⟫ = 0 := by
    rw [← LinearMap.trace_eq_sum_inner]
    exact (A.trace_toLin_eq (PiLp.basisFun 2 ℝ (Fin n))).trans h
  by_contra! hbad
  obtain ⟨k,hk⟩ := hbad
  have hn : ∃ i, ⟪q i,T (q i)⟫ < 0 := by
    by_contra! hn
    exact hk ((sum_eq_zero_iff_of_nonneg fun i _ => hn i).mp hz k (mem_univ _))
  have hp : ∃ j, 0 < ⟪q j,T (q j)⟫ := by
    by_contra! hp
    exact hk ((sum_eq_zero_iff_of_nonpos fun i _ => hp i).mp hz k (mem_univ _))
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hp
  obtain ⟨p,hp⟩ := improve T q hi hj
  exact Nat.find_min ex ((card_lt_card hp).trans_eq hq) ⟨p,rfl⟩

end
end Arche.Lessons.Astra.ClaimsSpectral1.MinMaxFlat
