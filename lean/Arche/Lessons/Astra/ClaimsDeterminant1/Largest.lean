import Arche.Lessons.SingularValues.Hadamard

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDeterminant1.Largest
open Arche.Lessons.SingularValues.Hadamard Matrix Finset

variable {n : ℕ} (A : Sq ℝ n)

lemma full (hn : 3 ≤ n) (h : ∀ j, (∑ i, A i j ^ 2) ≤ n)
    (he : |A.det| = (Real.sqrt n)^n) (j : Fin n) : (∑ i, A i j ^ 2) = n := by
  have hl (k : Fin n) : ‖colV A k‖^2 = ∑ i, A i k ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq,colV,Real.norm_eq_abs]
  have hb (k) : ‖colV A k‖ ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le ((hl k).trans_le (h k))
  have d : (Real.sqrt n)^n ≤ ∏ i, ‖colV A i‖ := he ▸ (heights A).1
  have hp : 0 < n := by omega
  have pos := lt_of_lt_of_le (by positivity : 0 < (Real.sqrt n)^n) d
  have nz := prod_ne_zero_iff.mp pos.ne'
  have eq : ‖colV A j‖ = Real.sqrt n := by
    by_contra ne
    have bad := prod_lt_prod₀ (s := univ)
      (fun i hi => lt_of_le_of_ne (norm_nonneg (colV A i)) (nz i hi).symm)
      (fun i _ => hb i) ⟨j,mem_univ _,lt_of_le_of_ne (hb j) ne⟩
    exact d.not_gt (by simpa using bad)
  rw [← hl,eq,Real.sq_sqrt (by positivity)]

lemma orthogonal (hn : 3 ≤ n) (hs : ∀ j, (∑ i, A i j ^ 2) = n)
    (he : |A.det| = (Real.sqrt n)^n) {i j : Fin n} (ne : i ≠ j) :
    ∑ k, A k i * A k j = 0 := by
  let s := ∑ k, A k i * A k j
  let c := -s / (n : ℝ)
  let B := A.updateCol i fun k => A k i + c • A k j
  have det : |B.det| = (Real.sqrt n)^n := by
    unfold B; rw [det_updateCol_add_smul_self A ne c,he]
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have col : ∑ k, B k i ^ 2 = (n : ℝ) - s^2/n := by
    calc
      _ = ∑ k, (A k i ^ 2 + 2*c*(A k i*A k j) + c^2*A k j ^ 2) := by
        apply sum_congr rfl
        intro k _
        simp [B]
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hs,hs]
        change (n:ℝ) + 2*c*s + c^2*n = _
        unfold c
        field_simp
        ring
  have bound (u) : ∑ k, B k u ^ 2 ≤ n := by
    by_cases h : u = i
    · rw [h,col]; exact sub_le_self _ (by positivity)
    · simpa [B,h] using (hs u).le
  have eq := full B hn bound det i
  rw [col] at eq
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (sub_eq_self.mp eq)).resolve_right hp.ne')

theorem certificate (h : ∀ i j, |A i j| ≤ 1) :
    |A.det| ≤ (Real.sqrt n)^n ∧ (3 ≤ n → |A.det| = (Real.sqrt n)^n → 4 ∣ n) := by
  refine ⟨boxBound A h, ?_⟩
  intro hn he
  have le (i j) : A i j ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  have hs := full A hn (fun j => by
    simpa using sum_le_sum (s := univ) (fun i _ => le i j)) he
  have signs (i j) : Sign (A i j) := by
    have e : (∑ k, A k j ^ 2) = ∑ _ : Fin n, (1 : ℝ) := by simp [hs]
    have sq := (sum_eq_sum_iff_of_le (fun k _ => le k j)).mp e i (mem_univ _)
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using sq)
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  let w : Fin n := ⟨2,by omega⟩
  have term (i : Fin n) : ∃ a : ℕ, (A i u + A i v)*(A i u + A i w) = 4 * (a:ℝ) := by
    rcases signs i u with a|a <;> rcases signs i v with b|b <;> rcases signs i w with c|c <;>
      (refine ⟨if A i u = A i v ∧ A i u = A i w then 1 else 0, ?_⟩; norm_num [a,b,c])
  choose a ha using term
  have e : (n : ℝ) = 4 * ↑(∑ i, a i) := by
    rw [Nat.cast_sum,mul_sum]
    simp_rw [← ha, add_mul, mul_add, sum_add_distrib, ← sq,hs,
      orthogonal A hn hs he (show u ≠ w by simp [u,w,Fin.ext_iff]),
      orthogonal A hn hs he (show v ≠ u by simp [u,v,Fin.ext_iff]),
      orthogonal A hn hs he (show v ≠ w by simp [v,w,Fin.ext_iff])]
    ring
  exact ⟨∑ i, a i, by exact_mod_cast e⟩

end Arche.Lessons.Astra.ClaimsDeterminant1.Largest
