import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Spectral

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Levels

open Filter Finset Real Matrix Spectral
open scoped Topology
noncomputable section

def laplace (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  of fun i j => if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0


variable {N : ℕ} {a : Fin N → ℝ} {v : Fin N → Fin N → ℝ}

theorem difference (he : eigen (laplace N) a v) (k i : Fin N) :
    a k * v k i = 2 * v k i + -1 * coord (v k) (i.val+1) +
      -1 * coord (v k) (i.val-1) := by
  rw [← he k i]
  apply Spectral.step
  intro j
  simp only [laplace,Matrix.of_apply]
  split_ifs <;> first | rfl | omega

/-- Look at the largest absolute coordinate of the eigenvector. -/
theorem bound (ho : ortho v) (he : eigen (laplace N) a v) (k : Fin N) : |a k| ≤ 4 := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |v k i|) ⟨k,mem_univ k⟩
  have hp : 0 < |v k i| := by
    by_contra! h
    have hz (t : Fin N) : v k t = 0 := abs_nonpos_iff.mp ((hi t (mem_univ _)).trans h)
    simpa [hz] using ho k k
  have hm (x : ℤ) : |coord (v k) x| ≤ |v k i| := by
    unfold coord
    split
    · exact hi _ (mem_univ _)
    · simp
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_mul,difference he]
  refine (abs_add_le ..).trans ?_
  refine (add_le_add (abs_add_le ..) le_rfl).trans ?_
  simp only [abs_mul,abs_neg,abs_one,abs_of_pos (show (0:ℝ) < 2 by norm_num),one_mul]
  linarith [hm (i.val+1),hm (i.val-1)]

theorem in_range (N x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hy : Tendsto (fun n => N n - x n) atTop atTop) :
    Spectral.interior atTop N (fun n => (x n : ℤ)) := by
  intro j
  filter_upwards [hx.eventually (eventually_gt_atTop j.natAbs),
    hy.eventually (eventually_gt_atTop j.natAbs)] with n h hn
  omega

theorem recurrence (N x : ℕ → ℕ) (a : (n : ℕ) → Fin (N n) → ℝ)
    (v : (n : ℕ) → Fin (N n) → Fin (N n) → ℝ)
    (hi : Spectral.interior atTop N (fun n => (x n : ℤ)))
    (he : ∀ n, eigen (laplace (N n)) (a n) (v n)) :
    localRows atTop N a v (fun n => (x n : ℤ)) 2 1 := by
  intro j
  refine ⟨fun _ => 2,fun _ => -1,fun _ => -1,
    tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds,?_⟩
  filter_upwards [hi j] with n hn k
  let i : Fin (N n) := ⟨(x n + j).toNat, by omega⟩
  have e : (x n : ℤ) + j = i.val := by simp [i,hn.1]
  rw [← add_assoc,← add_sub_assoc,e,coord_fin]
  exact difference (he n) k i

/-- Three levels. There is no restriction on the ordering or signs of the
orthonormal eigenvectors, or the rate at which the two distances grow. -/
theorem three_levels (N x : ℕ → ℕ) (hx : Tendsto x atTop atTop)
    (hy : Tendsto (fun n => N n - x n) atTop atTop)
    (a : (n : ℕ) → Fin (N n) → ℝ) (v : (n : ℕ) → Fin (N n) → Fin (N n) → ℝ)
    (ho : ∀ n, ortho (v n)) (he : ∀ n, eigen (laplace (N n)) (a n) (v n)) :
    (∀ n, x n < N n → ∑ k, coord (v n k) (x n) ^ 2 = 1) ∧
    Tendsto (fun n => share (a n) (v n) (x n) 1) atTop (𝓝 (1/3)) ∧
    Tendsto (fun n => share (a n) (v n) (x n) 2) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => share (a n) (v n) (x n) 5) atTop (𝓝 1) := by
  have hi := in_range N x hx hy
  have h (b : ℝ) : Tendsto (fun n => share (a n) (v n) (x n) b) atTop
      (𝓝 (arccos ((2-b)/(2*1)) / π)) :=
    Spectral.limit (.of_forall ho) hi (recurrence N x a v hi he) one_pos
      ⟨4,.of_forall fun n => bound (ho n) (he n)⟩ tendsto_const_nhds
  refine ⟨fun n hn => Spectral.total (ho n) (by omega),?_,?_,?_⟩
  · have e : ((2:ℝ)-1)/(2*1) = cos (π/3) := by rw [cos_pi_div_three]; norm_num
    have r := h 1
    rwa [e,arccos_cos (by positivity) (by linarith [pi_pos]),
      div_right_comm,div_self pi_ne_zero] at r
  · have r := h 2
    rwa [sub_self,zero_div,arccos_zero,div_right_comm,div_self pi_ne_zero] at r
  · have r := h 5
    rwa [arccos_of_le_neg_one (by norm_num : ((2:ℝ)-5)/(2*1) ≤ -1),div_self pi_ne_zero] at r

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Levels
