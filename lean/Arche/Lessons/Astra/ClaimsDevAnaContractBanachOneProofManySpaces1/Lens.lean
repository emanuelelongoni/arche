import Arche.Developments.OneProof.Claim5

namespace Arche.Lessons.Astra.ClaimsDevAnaContractBanachOneProofManySpaces1.Lens

open Arche.Developments.OneProof.Claim5 (Plane factor)
open Filter Topology

noncomputable def step (y p : Plane) := y + (‖p‖ ^ 2 / 9) • p

noncomputable def walk (y : Plane) (n : ℕ) := (step y)^[n] 0

theorem next_point (y : Plane) (n : ℕ) : walk y (n + 1) = step y (walk y n) :=
  Function.iterate_succ_apply' _ _ _

private theorem contracts (y : Plane) {p q : Plane} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    dist (step y p) (step y q) ≤ (1 / 3) * dist p q := by
  have eq : (‖p‖ ^ 2 / 9) • p - (‖q‖ ^ 2 / 9) • q =
      (1 / 9 : ℝ) • (‖p‖ ^ 2 • p - ‖q‖ ^ 2 • q) := by module
  rw [step, step, dist_add_left, dist_eq_norm, dist_eq_norm, eq, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  linarith [factor hp hq]

/-- Containment of this one orbit suffices. The map need not preserve the whole disc. -/
private theorem converges {y : Plane} (inside : ∀ n, ‖walk y n‖ ≤ 1) :
    ∃ p : Plane, ‖p‖ ≤ 1 ∧ p - (‖p‖ ^ 2 / 9) • p = y ∧
      Tendsto (walk y) atTop (𝓝 p) := by
  have hc : CauchySeq (walk y) := by
    refine cauchySeq_of_le_geometric (1 / 3) (dist (walk y 0) (walk y 1)) (by norm_num) ?_
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [next_point y n, next_point y (n + 1)]
      refine (contracts y (inside n) (inside (n + 1))).trans ?_
      rw [pow_succ, ← mul_assoc, mul_comm _ (1 / 3)]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨p, le_of_tendsto hp.norm (Eventually.of_forall inside), ?_, hp⟩
  have cont : Continuous (step y) := by unfold step; fun_prop
  have lim : Tendsto (fun n => step y (walk y n)) atTop (𝓝 p) := by
    simpa only [next_point] using (tendsto_add_atTop_iff_nat 1).mpr hp
  exact sub_eq_iff_eq_add.mpr (tendsto_nhds_unique lim (cont.continuousAt.tendsto.comp hp))

private theorem image_bound {p : Plane} (hp : ‖p‖ ≤ 1) :
    ‖p - (‖p‖ ^ 2 / 9) • p‖ ≤ 8 / 9 := by
  have h : ‖p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg p) hp
  rw [← show (1 - ‖p‖ ^ 2 / 9) • p = p - (‖p‖ ^ 2 / 9) • p by rw [sub_smul, one_smul],
    norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 8 - ‖p‖ - ‖p‖ ^ 2 by linarith)]

/-- m19, the walk of the lens. The dichotomy holds on the entire plane. -/
theorem certificate (y : Plane) :
    walk y 0 = 0 ∧
    (∀ n, walk y (n+1) = y + (‖walk y n‖ ^ 2 / 9) • walk y n) ∧
    (‖y‖ ≤ 8 / 9 → (∀ n, ‖walk y n‖ ≤ 1) ∧
      ∃ p : Plane, ‖p‖ ≤ 1 ∧ p - (‖p‖ ^ 2 / 9) • p = y ∧ Tendsto (walk y) atTop (𝓝 p) ∧
        ∀ q : Plane, ‖q‖ ≤ 1 → q - (‖q‖ ^ 2 / 9) • q = y → q = p) ∧
    (8 / 9 < ‖y‖ → (¬ ∃ p : Plane, ‖p‖ ≤ 1 ∧ p - (‖p‖ ^ 2 / 9) • p = y) ∧
      ∃ n, 1 < ‖walk y n‖) := by
  refine ⟨rfl, next_point y, ?_, ?_⟩
  · intro small
    have inside (n : ℕ) : ‖walk y n‖ ≤ 1 := by
      induction n with
      | zero => simp [walk]
      | succ n ih =>
        rw [next_point, step]
        apply (norm_add_le _ _).trans
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [pow_le_one₀ (n := 3) (norm_nonneg _) ih]
    obtain ⟨p,hp,e,t⟩ := converges inside
    refine ⟨inside,p,hp,e,t,fun q hq eq => ?_⟩
    have h := contracts y hq hp
    rw [step, step, ← sub_eq_iff_eq_add.mp eq, ← sub_eq_iff_eq_add.mp e] at h
    exact dist_eq_zero.mp (by linarith [dist_nonneg (x := q) (y := p)])
  · intro large
    have impossible : ¬ ∃ p : Plane, ‖p‖ ≤ 1 ∧ p - (‖p‖ ^ 2 / 9) • p = y := by
      rintro ⟨p,hp,rfl⟩
      exact large.not_ge (image_bound hp)
    refine ⟨impossible, ?_⟩
    by_contra! h
    obtain ⟨p,hp,e,_⟩ := converges h
    exact impossible ⟨p,hp,e⟩

end Arche.Lessons.Astra.ClaimsDevAnaContractBanachOneProofManySpaces1.Lens
