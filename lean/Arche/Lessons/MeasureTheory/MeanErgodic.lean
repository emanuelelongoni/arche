import Mathlib

open Filter Topology Set Metric Function
noncomputable section
namespace Arche.Lessons.MeasureTheory.MeanErgodic
open scoped InnerProductSpace
open _root_.MeasureTheory
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] (U : H →ₗᵢ[𝕜] H)

def fixed := (U.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 H).ker

instance completeFixed : CompleteSpace (fixed U) :=
  (U.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 H).isClosed_ker.completeSpace_coe

omit [CompleteSpace H] in
private theorem fixed_iff (x : H) : x ∈ fixed U ↔ U x = x :=
  sub_eq_zero

abbrev differences := LinearMap.range (LinearMap.id - U.toLinearMap)

private theorem complement : (differences U).topologicalClosureᗮ = fixed U := by
  rw [Submodule.orthogonal_closure]
  let A := U.toContinuousLinearMap
  ext x
  have adj : x ∈ (differences U)ᗮ ↔ ContinuousLinearMap.adjoint A x = x := by
    constructor
    · intro h
      apply ext_inner_left 𝕜
      intro y
      have b : ⟪y-U y,x⟫_𝕜 = 0 := h _ ⟨y,rfl⟩
      rw [inner_sub_left,sub_eq_zero] at b
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact b.symm
    · intro h z hz
      obtain ⟨y,rfl⟩ := hz
      change ⟪y-U y,x⟫_𝕜 = 0
      rw [inner_sub_left,sub_eq_zero] -- use the adjoint identity
      simpa only [h] using! ContinuousLinearMap.adjoint_inner_right A y x
  rw [adj,fixed_iff]
  constructor
  · intro h
    have e : ⟪U x,x⟫_𝕜 = ⟪x,x⟫_𝕜 := by
      exact (ContinuousLinearMap.adjoint_inner_right A x x).symm.trans (by rw [h])
    have sq := @norm_sub_sq 𝕜 H _ _ _ (U x) x
    rw [U.norm_map,e,inner_self_eq_norm_sq] at sq
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖U x-x‖ = 0))
  · intro h
    apply ext_inner_left 𝕜
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    simpa only [h] using! U.inner_map_map y x

omit [CompleteSpace H] in
private theorem iterNorm (n : ℕ) (x : H) : ‖U^[n] x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',U.norm_map,ih]

def avg (n : ℕ) (x : H) := ((n : 𝕜)⁻¹) • ∑ i ∈ Finset.range n, U^[i] x

omit [CompleteSpace H] in
private theorem avgSub (n : ℕ) (x y : H) : avg U n (x-y) = avg U n x - avg U n y := by
  have e (i : ℕ) : U^[i] (x-y) = U^[i] x - U^[i] y := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [iterate_succ_apply',ih,map_sub]
  simp only [avg,e,Finset.sum_sub_distrib,smul_sub]

omit [CompleteSpace H] in
private theorem contraction (n : ℕ) (hn : 0 < n) (x : H) : ‖avg U n x‖ ≤ ‖x‖ := by
  unfold avg
  rw [norm_smul,norm_inv,RCLike.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans
  simp [iterNorm,hn.ne']

omit [CompleteSpace H] in
private theorem telescope (y : H) (n : ℕ) :
    ‖avg U n (y-U y)‖ ≤ (1/(n:ℝ)) * (2*‖y‖) := by
  rw [avgSub,avg,avg,← smul_sub,← Finset.sum_sub_distrib]
  have e : (∑ i ∈ Finset.range n, (U^[i] y - U^[i] (U y))) = y - U^[n] y := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,iterate_succ_apply]; abel
  rw [e,norm_smul,norm_inv,RCLike.norm_natCast,one_div]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (by rw [iterNorm,two_mul])) (by positivity)

/-- ana.measure.mean-ergodic.proof. Split off the fixed vector and approximate by differences. -/
theorem convergence (x : H) :
    Tendsto (fun n => avg U n x) atTop (𝓝 ((fixed U).starProjection x)) := by
  let p := (fixed U).starProjection x
  have hp := (fixed_iff U p).mp ((fixed U).starProjection_apply_mem x)
  have hd : x-p ∈ (differences U).topologicalClosure := by
    have a : x-p ∈ (fixed U)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
    rw [← complement,Submodule.orthogonal_closure,Submodule.orthogonal_orthogonal_eq_closure] at a
    exact a
  have fixavg (n : ℕ) (hn : 0 < n) : avg U n p = p := by
    simp [avg,iterate_fixed hp,← Nat.cast_smul_eq_nsmul 𝕜,smul_smul,hn.ne']
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp
    (show x-p ∈ closure (differences U : Set H) from hd) _ (half_pos he)
  rw [dist_eq_norm] at hy
  change ‖x-p-(y-U y)‖ < ε/2 at hy
  have lim : Tendsto (fun n : ℕ => 1/(n:ℝ)*(2*‖y‖)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2*‖y‖)
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds (half_pos he))] with n hn b
  change dist (avg U n x) p < ε
  rw [dist_eq_norm, show avg U n x - p = avg U n (x-p) by rw [avgSub,fixavg n hn]]
  have a := contraction U n hn (x-p-(y-U y))
  rw [avgSub] at a
  linarith [norm_sub_norm_le (avg U n (x-p)) (avg U n (y-U y)),telescope U y n]

/-- ana.measure.mean-ergodic.proof, specialization to composition on L². -/
theorem meanSquare {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} (h : MeasurePreserving T μ μ) (f : Lp 𝕜 2 μ) :
    let V := Lp.compMeasurePreservingₗᵢ (E := 𝕜) (p := 2) 𝕜 T h
    Tendsto (fun n => avg V n f) atTop (𝓝 ((fixed V).starProjection f)) :=
  convergence _ _

end Arche.Lessons.MeasureTheory.MeanErgodic
