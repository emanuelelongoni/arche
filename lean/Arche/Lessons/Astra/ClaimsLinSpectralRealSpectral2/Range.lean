import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Range
open Module Module.End Set
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem certificate (T : End ℝ V) (ht : T.IsSymmetric) (l u : ℝ)
    (hl : IsLeast {a | HasEigenvalue T a} l) (hu : IsGreatest {a | HasEigenvalue T a} u) :
    {r : ℝ | ∃ v : V, ‖v‖ = 1 ∧ ⟪T v,v⟫ = r} = Icc l u ∧
    ∀ v, ‖T v‖ ≤ max |u| |l| * ‖v‖ := by
  let b := ht.eigenvectorBasis rfl
  let a := ht.eigenvalues rfl
  have hi (i) : T (b i) = a i • b i := ht.apply_eigenvectorBasis rfl i
  have bounds (i) : l ≤ a i ∧ a i ≤ u :=
    ⟨hl.2 (ht.hasEigenvalue_eigenvalues rfl i), hu.2 (ht.hasEigenvalue_eigenvalues rfl i)⟩
  have coord (v : V) (i) : ⟪T v,b i⟫ = a i * ⟪v,b i⟫ := by
    rw [ht v (b i),hi,real_inner_smul_right]
  have parse (v : V) : ∑ i, ⟪v,b i⟫^2 = ‖v‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_left v
  constructor
  · ext r
    constructor
    · rintro ⟨v,hv,rfl⟩
      have eq : ⟪T v,v⟫ = ∑ i, a i * ⟪v,b i⟫^2 := by
        rw [← b.sum_inner_mul_inner (T v) v]
        apply Finset.sum_congr rfl
        intro i _
        rw [coord, real_inner_comm (b i) v]
        ring
      have hsum : ∑ i, ⟪v,b i⟫^2 = 1 := by rw [parse,hv,one_pow]
      rw [eq,mem_Icc]
      constructor
      · calc
          l = ∑ i, l * ⟪v,b i⟫^2 := by rw [← Finset.mul_sum,hsum,mul_one]
          _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (bounds i).1 (sq_nonneg _)
      · calc
          _ ≤ ∑ i, u * ⟪v,b i⟫^2 := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (bounds i).2 (sq_nonneg _)
          _ = _ := by rw [← Finset.mul_sum,hsum,mul_one]
    · rintro ⟨hr,hs⟩
      obtain ⟨i,ei⟩ := ht.exists_eigenvalues_eq rfl hl.1
      obtain ⟨j,ej⟩ := ht.exists_eigenvalues_eq rfl hu.1
      have ti : T (b i) = l • b i := (hi i).trans (by rw [show a i = l from ei])
      have tj : T (b j) = u • b j := (hi j).trans (by rw [show a j = u from ej])
      have ni : ⟪b i,b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow]
      have nj : ⟪b j,b j⟫ = 1 := by rw [real_inner_self_eq_norm_sq,b.orthonormal.1 j,one_pow]
      by_cases e : l = u
      · refine ⟨b i,b.orthonormal.1 i,?_⟩
        rw [ti,real_inner_smul_left,ni]; linarith
      have hij : i ≠ j := fun he => e (ei.symm.trans ((congrArg a he).trans ej))
      have o := b.orthonormal.2 hij
      have o' : ⟪b j,b i⟫ = 0 := (real_inner_comm _ _).trans o
      have h : 0 < u-l := sub_pos.mpr (lt_of_le_of_ne (hr.trans hs) e)
      let x := √((u-r)/(u-l))
      let y := √((r-l)/(u-l))
      have hx : x^2 = (u-r)/(u-l) := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hs) h.le)
      have hy : y^2 = (r-l)/(u-l) := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hr) h.le)
      refine ⟨x • b i + y • b j,?_,?_⟩
      · have s : x^2 + y^2 = 1 := by rw [hx,hy]; field_simp; ring
        have k : ‖x • b i + y • b j‖^2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,ni,nj,o,o']
          linarith
        nlinarith [norm_nonneg (x • b i + y • b j)]
      · have s : l*x^2 + u*y^2 = r := by rw [hx,hy]; field_simp; ring
        simp only [map_add,map_smul,ti,tj,inner_add_left,inner_add_right,real_inner_smul_left,
          real_inner_smul_right,ni,nj,o,o']
        linarith
  · intro v
    let m := max |u| |l|
    have h (i) : |a i| ≤ m := by
      unfold m
      exact abs_le.mpr ⟨by linarith [(bounds i).1,neg_le_abs l,le_max_right |u| |l|],
        (bounds i).2.trans ((le_abs_self _).trans (le_max_left _ _))⟩
    have k : ‖T v‖^2 ≤ (m*‖v‖)^2 := by
      rw [mul_pow,← parse,← parse,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [coord,mul_pow,← sq_abs (a i)]
      gcongr
      exact h i
    exact le_of_sq_le_sq k (by positivity)
end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Range
