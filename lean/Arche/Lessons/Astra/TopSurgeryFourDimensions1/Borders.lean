import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rims

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Borders
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims

lemma P_closed (n : ℕ) : IsClosed (P n) := by
  change IsClosed {q | ∀ i : Rim n, 0 ≤ flat i q}
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (flat_cont i)

lemma core_closed (n : ℕ) : IsClosed (core n) := by
  unfold core
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (core_cont i)

lemma core_P (n : ℕ) : core n ⊆ P n := fun q h i => (flat_pos i q (h i)).le

lemma compact_P (n : ℕ) : IsCompact (P n) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0:Plane) (2*(n:ℝ)+5))
    (P_closed n) ?_
  intro q h
  have hh : rho (none : Rim n) q ≤ 2 := by
    simpa [flat,gap,sign,rimRad] using h none
  rw [core_out q (by norm_num),abs_le,abs_le] at hh
  obtain ⟨⟨a,b⟩,c,d⟩ := hh
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  have nn : (0:ℝ) ≤ n := by positivity
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma compact_core (n : ℕ) : IsCompact (core n) :=
  (compact_P n).of_isClosed_subset (core_closed n) (core_P n)

lemma compact_body (n : ℕ) : IsCompact (body n) :=
  ((compact_P n).prod ((isCompact_closedBall (0:Space) 1).of_isClosed_subset
      isClosed_frontier isClosed_closedBall.frontier_subset)).union
    (((compact_P n).of_isClosed_subset isClosed_frontier (P_closed n).frontier_subset).prod
      (isCompact_closedBall _ _))

lemma cube_frontier (w : Space) : w ∈ frontier cube ↔ ‖w‖ = 1 := by
  rw [cube,frontier_closedBall _ one_ne_zero,mem_sphere,dist_zero_right]

lemma cube_mem (w : Space) : w ∈ cube ↔ ‖w‖ ≤ 1 := by
  rw [cube,mem_closedBall,dist_zero_right]

lemma body_iff (z : Five) : z ∈ body n ↔
    z.1 ∈ P n ∧ ‖z.2‖ ≤ 1 ∧ (‖z.2‖ = 1 ∨ z.1 ∈ frontier (P n)) := by
  constructor
  · rintro (⟨p,h⟩|⟨p,h⟩)
    · exact ⟨p,((cube_frontier _).mp h).le,.inl ((cube_frontier _).mp h)⟩
    · exact ⟨(P_closed n).frontier_subset p,(cube_mem _).mp h,.inr p⟩
  · rintro ⟨p,h,e|b⟩
    · exact .inl ⟨p,(cube_frontier _).mpr e⟩
    · exact .inr ⟨b,(cube_mem _).mpr h⟩

lemma pole_norm : ‖pole‖ = 1 := by norm_num [pole,Prod.norm_def]
lemma pole_frontier : pole ∈ frontier cube := (cube_frontier _).mpr pole_norm

lemma rim_iff (q : Plane) (p : q ∈ P n) :
    q ∈ frontier (P n) ↔ ∃ i : Rim n, flat i q = 0 := by
  rw [frontier,(P_closed n).closure_eq]
  constructor
  · intro h
    by_contra! no
    apply h.2
    have t : IsOpen {z | ∀ i : Rim n, 0 < flat i z} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (flat_cont i)
    exact mem_interior.mpr ⟨_,fun _ m j => (m j).le,t,fun i => (p i).lt_of_ne (no i).symm⟩
  · rintro ⟨i,hi⟩
    refine ⟨p,fun b => ?_⟩
    have eq : ‖coords i q‖ = rimRad i := (gap_zero i).mp hi
    let a := fun t : ℝ => point i (t • coords i q)
    have ca : Continuous a := by unfold a; fun_prop
    have ha : a 1 = q := by simp [a]
    have m : ∀ᶠ t in 𝓝 (1:ℝ), a t ∈ P n :=
      ca.continuousAt (mem_interior_iff_mem_nhds.mp (show a 1 ∈ interior (P n) by rwa [ha]))
    obtain ⟨ε,pos,g⟩ := Metric.eventually_nhds_iff.mp m
    let r := min (ε/2) (1/2)
    have rp : 0 < r := by unfold r; positivity
    have rt : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have rl : r ≤ 1/2 := min_le_right _ _
    have key (t : ℝ) (ht : 0 < t) (dt : |t-1| < ε) : 0 ≤ gap i (t * rimRad i) (rimRad i) := by
      have h := g (y := t) (by rwa [Real.dist_eq]) i
      simpa only [flat,rho,a,coords_point,norm_smul,eq,Real.norm_of_nonneg ht.le] using h
    cases i with
    | none =>
      have h := key (1+r) (by linarith) (by simpa [abs_of_pos rp] using rt)
      simp only [rimRad,gap,sign] at h
      linarith
    | some j =>
      have h := key (1-r) (by linarith) (by simpa [abs_of_pos rp] using rt)
      simp only [rimRad,gap,sign] at h
      linarith

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Borders
