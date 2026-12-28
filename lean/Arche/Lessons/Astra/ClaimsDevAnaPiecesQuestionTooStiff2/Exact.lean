import Arche.Lessons.Astra.AnaPiecesComputation1.StringExact
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff2.Exact

open Set intervalIntegral Arche.Lessons.Astra.AnaPiecesComputation1.StringExact
noncomputable section

def mesh : Mesh 4 where
  x i := i.val / (4:ℝ)
  inc := fun i j h => div_lt_div_of_pos_right (by exact_mod_cast (show i.val < j.val from h))
    (by norm_num)
  left := by simp
  right := by norm_num

/-- v is drawn through the computed nodes w, found from the discrete
variational equations. No agreement with the exact solution is assumed. -/
def Calculated (f v : ℝ → ℝ) : Prop :=
  ∃ w, passes mesh f w ∧ ∀ i, EqOn v (piece mesh w i) (Icc (mesh.x i.castSucc) (mesh.x i.succ))

/-- A smooth shape with a double zero at every node. The load is minus
its second derivative, and linear interpolation gives the zero polygon. -/
private def bump (x : ℝ) : ℝ :=
  (x * (4*x - 1) * (2*x - 1) * (4*x - 3) * (x - 1)) ^ 2

theorem certificate :
    (∀ f u p v, Solution u p f → Calculated f v →
      v (1/2) = u (1/2) ∧ v (1/4) + v (3/4) = u (1/4) + u (3/4) ∧
      (∫ x in (1/4 : ℝ)..(1/2), deriv v x) = ∫ x in (1/4 : ℝ)..(1/2), deriv u x) ∧
    (∃ f u p v, Solution u p f ∧ Calculated f v ∧ v (1/3) < u (1/3) ∧
      (∫ x in (0 : ℝ)..1, v x) < ∫ x in (0 : ℝ)..1, u x) := by
  constructor
  · rintro f u p v s ⟨w,hw,hv⟩
    obtain ⟨nodes,ends,_⟩ := (Arche.Lessons.Astra.AnaPiecesComputation1.StringExact.certificate
      mesh s).2.2 w hw
    have left (i : Fin 4) : v (mesh.x i.castSucc) = u (mesh.x i.castSucc) :=
      ((hv i (left_mem_Icc.mpr (lt mesh i).le)).trans (ends i).1).trans (nodes _)
    have a : mesh.x (1 : Fin 4).castSucc = 1/4 := by norm_num [mesh]
    have b : mesh.x (1 : Fin 4).succ = 1/2 := by norm_num [mesh]
    have eq := hv 1
    rw [a,b] at eq
    have va : v (1/4) = u (1/4) := a ▸ left 1
    have vb : v (1/2) = u (1/2) := by rw [← b]; exact left 2
    have vc : v (3/4) = u (3/4) := by simpa [mesh] using left 3
    refine ⟨vb,congrArg₂ (· + ·) va vc,?_⟩
    have hab : (1:ℝ)/4 ≤ 1/2 := by norm_num
    have smooth : ContDiff ℝ 1 (piece mesh w 1) := by unfold piece;fun_prop
    have du (t) (ht : t ∈ Icc (1/4 : ℝ) (1/2)) : HasDerivAt u (p t) t := by
      have hi : t ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
      exact (s.du t (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
    have cp : ContinuousOn p (Icc (1/4 : ℝ) (1/2)) :=
      (show ContinuousOn p (Icc (0:ℝ) 1) from fun t ht =>
        (s.dp t ht).continuousWithinAt).mono (Icc_subset_Icc (by norm_num) (by norm_num))
    have eu : EqOn (deriv u) p (Icc (1/4 : ℝ) (1/2)) := fun t ht => (du t ht).deriv
    rw [integral_congr_Ioo_of_le hab ((eq.mono Ioo_subset_Icc_self).deriv isOpen_Ioo),
      integral_deriv_of_contDiffOn_Icc smooth.contDiffOn hab,
      ← eq (right_mem_Icc.mpr hab), ← eq (left_mem_Icc.mpr hab),va,vb,
      integral_congr (show EqOn (deriv u) p (uIcc (1/4 : ℝ) (1/2)) by rwa [uIcc_of_le hab])]
    exact (integral_eq_sub_of_hasDerivAt_of_le hab
      (fun t ht => (du t ht).continuousAt.continuousWithinAt)
      (fun t ht => du t (Ioo_subset_Icc_self ht)) (cp.intervalIntegrable_of_Icc hab)).symm
  · have hs : ContDiff ℝ 2 bump := by unfold bump; fun_prop
    have hd : ContDiff ℝ 1 (deriv bump) := hs.deriv'
    have hdd : ContDiff ℝ 0 (deriv (deriv bump)) := hd.deriv'
    have hp : 0 < bump (1/3) := by norm_num [bump]
    let f := fun x => -deriv (deriv bump) x
    have s : Solution bump (deriv bump) f := by
      refine ⟨hdd.continuous.neg.continuousOn,fun x _ =>
        ((hs.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt,?_,
        by norm_num [bump],by norm_num [bump]⟩
      intro x _
      simp only [f,neg_neg]
      exact ((hd.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt
    refine ⟨f,bump,deriv bump,fun _ => 0,s,?_,hp,?_⟩
    · refine ⟨_,solve mesh s,?_⟩
      have zero : bump ∘ mesh.x = 0 := by
        funext i
        fin_cases i <;> norm_num [mesh,bump]
      rw [zero]
      intro i t _
      simp [piece,AnaPiecesComputation1.StringExact.slope]
    · exact integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        continuousOn_const hs.continuous.continuousOn (fun x _ => sq_nonneg _)
        ⟨1/3, by norm_num, hp⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff2.Exact
