import Mathlib

namespace Arche.Lessons.SeveralComplex.Cartan
noncomputable section
open Metric Set

/-- ana.several-complex.cartan.proof (a), the contradiction for any
nonzero coefficient of the first nonlinear homogeneous part. -/
theorem coefficient (p : ℂ) (M : ℝ) (hp : p ≠ 0) :
    ∃ m : ℕ, M < ‖(m : ℂ) * p‖ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (M / ‖p‖)
  refine ⟨m, ?_⟩
  rw [norm_mul, Complex.norm_natCast]
  exact (div_lt_iff₀ (norm_pos_iff.mpr hp)).mp hm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma noChord {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hm : ‖x + y‖ = 2) : x = y := by
  have eq : ‖x - y‖ ^ 2 = 0 := by
    have h := parallelogram_law_with_norm ℂ x y
    rw [hx,hy,hm] at h
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp eq))

variable {n : ℕ}
abbrev Space (n : ℕ) := Fin n → ℂ

def edge (i j : Fin n) (t : ℂ) : Space n :=
  fun k => if k = i then 1 else if k = j then t else 0

lemma edgeNorm (i j : Fin n) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖edge i j t‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    unfold edge
    split_ifs <;> simp [ht]
  · simpa [edge] using (norm_le_pi_norm (edge i j t) i)

lemma boundary (L : Space n ≃L[ℂ] E)
    (h : L '' ball 0 1 = ball 0 1) {x : Space n} (hx : ‖x‖ = 1) :
    ‖L x‖ = 1 := by
  have H := L.toHomeomorph.image_frontier (ball 0 1)
  change L '' frontier (ball 0 1) = frontier (L '' ball 0 1) at H
  rw [h, frontier_ball _ one_ne_zero, frontier_ball _ one_ne_zero] at H
  have mem : L x ∈ sphere (0 : E) 1 :=
    H ▸ (show L x ∈ L '' sphere 0 1 from ⟨x, by simpa [mem_sphere] using hx, rfl⟩)
  simpa [mem_sphere] using mem

/-- ana.several-complex.cartan.proof (c), the linear obstruction, using
the two specified endpoints and their midpoint on the boundary. -/
theorem linearObstruction (hn : 2 ≤ n) (L : Space n ≃L[ℂ] E) :
    L '' ball 0 1 ≠ ball 0 1 := by
  intro h
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ne : j ≠ i := by simp [i,j]
  let x := edge i j 0
  let y := edge i j (1/2)
  let m := edge i j (1/4)
  have hx : ‖L x‖ = 1 := boundary L h (edgeNorm i j (by simp))
  have hy : ‖L y‖ = 1 := boundary L h (edgeNorm i j (by norm_num [norm_div]))
  have hm : ‖L m‖ = 1 := boundary L h (edgeNorm i j (by norm_num [norm_div]))
  have mid : x + y = (2 : ℂ) • m := by
    funext k
    simp only [x,y,m,edge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  have hs : ‖L x + L y‖ = 2 := by
    rw [← map_add, mid, map_smul, norm_smul, hm]
    norm_num
  have eq := congrFun (L.injective (noChord hx hy hs)) j
  norm_num [x,y,edge,ne] at eq

end
end Arche.Lessons.SeveralComplex.Cartan
