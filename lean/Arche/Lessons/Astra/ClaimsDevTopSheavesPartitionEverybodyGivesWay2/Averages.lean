import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay2.Averages

open Set Filter Topology
noncomputable section

/-- On one target open set V the two inputs are the two differences into V.
Their extensions outside the overlaps can be arbitrary since the weights vanish there. -/
def Preserved (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (V : Set ℝ) (U : Fin 2 → Set ℝ) (w : Fin 2 → ℝ → ℝ) (f : Fin 2 → ℝ → E),
    IsOpen V → (∀ k, IsOpen (U k)) → (∀ k, Continuous (w k)) →
    (∀ k x, x ∉ U k → ∀ᶠ y in 𝓝 x, w k y = 0) →
    (∀ k, ContinuousOn (f k) (U k ∩ V)) →
    ContinuousOn (fun x => ∑ k, w k x • f k x) V ∧
    (5 ∈ V → (∀ k, 5 ∈ U k → f k 5 = 0) → ∑ k, w k 5 • f k 5 = 0)

lemma good (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Preserved E := by
  intro V U w f hv hu hw off hf
  constructor
  · refine continuousOn_finsetSum _ fun k _ x hx => ?_
    apply ContinuousAt.continuousWithinAt
    by_cases h : x ∈ U k
    · exact (hw k).continuousAt.smul ((hf k).continuousAt
        (((hu k).inter hv).mem_nhds ⟨h,hx⟩))
    · apply (continuousAt_const (y := (0 : E))).congr
      filter_upwards [off k x h] with y hy
      simp [hy]
  · intro _ h
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : 5 ∈ U k
    · simp [h k hk]
    · simp [(off k 5 hk).self_of_nhds]

/-- On the left ray take the differences 0 and 1, coming from the two
constant integer sections 1 and 0. The average crosses one half. -/
def Bad : Prop :=
  ∀ (a b : ℝ), a < b → ∀ u v : ℝ → ℝ, Continuous u → Continuous v →
    (∀ x, u x + v x = 1) → (∀ x, b ≤ x → u x = 0) → (∀ x, x ≤ a → v x = 0) →
    let g := fun x => u x * 0 + v x * 1
    (¬ IsLocallyConstant (fun x : Iio b => g x)) ∧
    ∃ x ∈ Iio b, ∀ n : ℤ, g x ≠ (n : ℝ)

theorem certificate : Preserved ℝ ∧ Preserved ℂ ∧ Bad := by
  refine ⟨good ℝ, good ℂ, ?_⟩
  intro a b hab u v _ hv sum hu0 hv0 g
  have ha := hv0 a le_rfl
  have hb : v b = 1 := by simpa [hu0 b le_rfl] using sum b
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab.le hv.continuousOn
    (show (1/2 : ℝ) ∈ Icc (v a) (v b) by rw [ha,hb]; constructor <;> norm_num)
  have xb : x < b := hx.2.lt_of_ne (by intro h; rw [h,hb] at he; norm_num at he)
  have gx : g x = 1/2 := by simp [g,he]
  constructor
  · intro h
    have : PreconnectedSpace (Iio b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Iio
    have eq : g a = g x := h.apply_eq_of_preconnectedSpace ⟨a,hab⟩ ⟨x,xb⟩
    rw [gx] at eq
    norm_num [g,ha] at eq
  · refine ⟨x,xb,?_⟩
    intro n e
    have lo : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hi : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega

end
end Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay2.Averages
