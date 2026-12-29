import Arche.Lessons.Dynamics.Hutchinson

namespace Arche.Lessons.Astra.TopDynamicsContraction1.Attractor

open Metric Set Filter Function TopologicalSpace
open scoped Topology NNReal

variable {X : Type*} [MetricSpace X] {k : ℕ}

def Partners (A B : NonemptyCompacts X) (r : ℝ) : Prop :=
  0 ≤ r ∧
  (∀ a ∈ (A : Set X), ∃ b ∈ (B : Set X), dist a b ≤ r) ∧
  (∀ b ∈ (B : Set X), ∃ a ∈ (A : Set X), dist b a ≤ r)

lemma nearest_le (A B : NonemptyCompacts X) {a : X} (ha : a ∈ (A : Set X)) :
    ∃ b ∈ (B : Set X), dist a b ≤ dist A B := by
  obtain ⟨b, hb, e⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
  refine ⟨b, hb, ?_⟩
  rw [← e, TopologicalSpace.NonemptyCompacts.dist_eq]
  exact infDist_le_hausdorffDist_of_mem ha
    (hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      A.isCompact.isBounded B.isCompact.isBounded)

theorem least_distance (A B : NonemptyCompacts X) :
    IsLeast {r | Partners A B r} (dist A B) := by
  refine ⟨⟨dist_nonneg, fun _ h => nearest_le A B h, fun _ h => ?_⟩, ?_⟩
  · rw [dist_comm]; exact nearest_le B A h
  · rintro r ⟨hr, hAB, hBA⟩
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    exact hausdorffDist_le_of_mem_dist hr hAB hBA

def step (hk : 0 < k) (f : Fin k → X → X) (hc : ∀ i, Continuous (f i))
    (A : NonemptyCompacts X) : NonemptyCompacts X :=
  ⟨⟨⋃ i, f i '' (A : Set X), isCompact_iUnion fun i => A.isCompact.image (hc i)⟩, by
    obtain ⟨a, ha⟩ := A.nonempty
    exact ⟨f ⟨0, hk⟩ a, mem_iUnion.mpr ⟨_, mem_image_of_mem _ ha⟩⟩⟩

lemma step_coe (hk : 0 < k) (f : Fin k → X → X) (hc : ∀ i, Continuous (f i))
    (A : NonemptyCompacts X) : (step hk f hc A : Set X) = ⋃ i, f i '' (A : Set X) := rfl

lemma step_contraction (hk : 0 < k) (f : Fin k → X → X) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i x y, dist (f i x) (f i y) ≤ q * dist x y) (hc : ∀ i, Continuous (f i))
    (A B : NonemptyCompacts X) :
    dist (step hk f hc A) (step hk f hc B) ≤ q * dist A B := by
  have move (A B : NonemptyCompacts X) {x : X} (hx : x ∈ (step hk f hc A : Set X)) :
      ∃ y ∈ (step hk f hc B : Set X), dist x y ≤ q * dist A B := by
    rw [step_coe] at hx
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨b, hb, hdist⟩ := nearest_le A B ha
    refine ⟨f i b, ?_, (h i a b).trans (mul_le_mul_of_nonneg_left hdist hq)⟩
    rw [step_coe]
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ hb⟩
  apply (least_distance (step hk f hc A) (step hk f hc B)).2
  refine ⟨mul_nonneg hq dist_nonneg, fun _ hx => move A B hx, fun _ hx => ?_⟩
  rw [dist_comm]
  exact move B A hx

lemma continuous_maps (f : Fin k → X → X) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i x y, dist (f i x) (f i y) ≤ q * dist x y) (i : Fin k) : Continuous (f i) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨q, hq⟩) (h i)).continuous

/-- top.dynamics.attractor-draws.proof. The Hausdorff least radius and the three attractor bounds. -/
theorem certificate [CompleteSpace X] [Nonempty X] (hk : 0 < k) (f : Fin k → X → X)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (h : ∀ i x y, dist (f i x) (f i y) ≤ q * dist x y) (K : NonemptyCompacts X)
    (hK : Arche.Lessons.Dynamics.Hutchinson.Fixed f (K : Set X)) :
    let F := step hk f (continuous_maps f hq h)
    (∀ A B : NonemptyCompacts X, IsLeast {r | Partners A B r} (dist A B)) ∧
    (∀ A B, dist (F A) (F B) ≤ q * dist A B) ∧
    (∀ A n, dist (F^[n] A) K ≤ q ^ n * dist A K) ∧
    (∀ A, Tendsto (fun n => F^[n] A) atTop (𝓝 K)) ∧
    ∀ A, dist A K ≤ dist A (F A) / (1 - q) := by
  dsimp only
  let F := step hk f (continuous_maps f hq h)
  have fixed : F K = K := TopologicalSpace.NonemptyCompacts.ext hK.2.2.symm
  have lip (A B : NonemptyCompacts X) : dist (F A) (F B) ≤ q * dist A B :=
    step_contraction hk f hq h _ A B
  have geom (A : NonemptyCompacts X) (n : ℕ) : dist (F^[n] A) K ≤ q ^ n * dist A K := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      calc
        dist (F (F^[n] A)) K ≤ q * dist (F^[n] A) K := by simpa only [fixed] using lip (F^[n] A) K
        _ ≤ q * (q ^ n * dist A K) := mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (n + 1) * dist A K := by rw [pow_succ]; ring
  refine ⟨least_distance, lip, geom, ?_, ?_⟩
  · intro A
    have d := Arche.Lessons.Dynamics.Hutchinson.decay q hq hq₁ (dist A K)
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (geom A n).trans_eq (mul_comm _ _)) d
  · intro A
    have ht := dist_triangle A (F A) K
    have hl := lip A K
    rw [fixed] at hl
    apply (le_div_iff₀ (sub_pos.mpr hq₁)).mpr
    linarith

end Arche.Lessons.Astra.TopDynamicsContraction1.Attractor
