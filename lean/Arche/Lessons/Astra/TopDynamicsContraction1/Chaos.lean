import Arche.Lessons.Dynamics.Hutchinson
import Arche.Lessons.Next.N14Return.Throws

namespace Arche.Lessons.Astra.TopDynamicsContraction1.Chaos

open Set Metric Filter TopologicalSpace _root_.MeasureTheory
open scoped Topology ENNReal
open Arche.Lessons.Dynamics.Hutchinson (Fixed decay)
open Arche.Lessons.Next.N14Return

variable {X : Type*} [MetricSpace X] {k : ℕ}

def walk (f : Fin k → X → X) (a : ℕ → Fin k) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => f (a n) (walk f a x n)

def occurs (a : ℕ → Fin k) (m : ℕ) (w : Fin m → Fin k) : Prop :=
  ∃ n : ℕ, ∀ j : Fin m, a (n + j) = w j

def allWords (a : ℕ → Fin k) : Prop :=
  ∀ m (w : Fin m → Fin k), occurs a m w

def limits (u : ℕ → X) : Set X :=
  {y | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 y)}

lemma inside {f : Fin k → X → X} {K : Set X} (hK : Fixed f K) (i : Fin k) :
    MapsTo (f i) K K :=
  fun _ hz => hK.2.2.symm.subset (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hz⟩)

lemma orbit_near {f : Fin k → X → X} {K : Set X} (hK : Fixed f K)
    {q : ℝ} (hq : 0 ≤ q) (h : ∀ i x y, dist (f i x) (f i y) ≤ q * dist x y)
    (a : ℕ → Fin k) (x : X) (n : ℕ) :
    infDist (walk f a x n) K ≤ q ^ n * infDist x K := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    let u := walk f a x n
    obtain ⟨z, hz, e⟩ := hK.2.1.exists_infDist_eq_dist hK.1 u
    calc
      infDist (walk f a x (n + 1)) K ≤ dist (f (a n) u) (f (a n) z) :=
        infDist_le_dist_of_mem (inside hK (a n) hz)
      _ ≤ q * infDist u K := by rw [e]; exact h _ _ _
      _ ≤ q * (q ^ n * infDist x K) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (n + 1) * infDist x K := by rw [pow_succ]; ring

lemma block_bound {f : Fin k → X → X} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i x y, dist (f i x) (f i y) ≤ q * dist x y) (a w : ℕ → Fin k)
    (x y : X) (n m : ℕ) (hw : ∀ j < m, a (n + j) = w j) :
    dist (walk f a x (n + m)) (walk f w y m) ≤ q ^ m * dist (walk f a x n) y := by
  induction m with
  | zero => simp [walk]
  | succ m ih =>
    rw [Nat.add_succ, walk, walk, hw m (Nat.lt_succ_self _)]
    calc
      _ ≤ q * dist (walk f a x (n + m)) (walk f w y m) := h _ _ _
      _ ≤ q * (q ^ m * dist (walk f a x n) y) :=
        mul_le_mul_of_nonneg_left (ih fun j hj => hw j (by omega)) hq
      _ = q ^ (m + 1) * dist (walk f a x n) y := by rw [pow_succ]; ring

lemma backwards {f : Fin k → X → X} {K : Set X} (hK : Fixed f K)
    (a : ℕ → Fin k) (m : ℕ) {y : X} (hy : y ∈ K) :
    ∃ z ∈ K, ∃ w : ℕ → Fin k, walk f w z m = y := by
  induction m generalizing y with
  | zero => exact ⟨y, hy, a, rfl⟩
  | succ m ih =>
    have hy' := hK.2.2.subset hy
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp hy'
    obtain ⟨z, hz, w, hw⟩ := ih hu
    refine ⟨z, hz, Function.update w m i, ?_⟩
    have unchanged : walk f (Function.update w m i) z m = walk f w z m := by
      have agree (j : ℕ) (hj : j ≤ m) : walk f (Function.update w m i) z j = walk f w z j := by
        induction j with
        | zero => rfl
        | succ j ih =>
          simp [walk, Function.update_of_ne (show j ≠ m by omega), ih (by omega)]
      exact agree m le_rfl
    simp [walk, unchanged, hw]

lemma late_word {a : ℕ → Fin k} (ha : allWords a) (N m : ℕ) (w : ℕ → Fin k) :
    ∃ n ≥ N, ∀ j < m, a (n + j) = w j := by
  let v (i : Fin (N + m)) := if (i : ℕ) < N then a i else w (i - N)
  obtain ⟨s, hs⟩ := ha (N + m) v
  refine ⟨s + N, by omega, fun j hj => ?_⟩
  have he := hs ⟨N + j, by omega⟩
  simpa [v, Nat.add_assoc] using he

lemma orbit_limits {f : Fin k → X → X} {K : Set X} (hK : Fixed f K)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (h : ∀ i x y, dist (f i x) (f i y) ≤ q * dist x y)
    {a : ℕ → Fin k} (ha : allWords a) (x : X) :
    limits (walk f a x) = K := by
  have dist_decay : Tendsto (fun n => infDist x K * q ^ n) atTop (𝓝 0) := decay q hq hq₁ _
  have bound := orbit_near hK hq h a x
  apply Subset.antisymm
  · rintro y ⟨φ, hφ, hlim⟩
    have near : Tendsto (fun n => infDist (walk f a x n) K) atTop (𝓝 0) := by
      exact squeeze_zero (fun _ => infDist_nonneg) (fun n => (bound n).trans_eq (mul_comm _ _)) dist_decay
    have hc : Continuous (fun z : X => infDist z K) := continuous_infDist_pt K
    have he := tendsto_nhds_unique ((hc.tendsto y).comp hlim) (near.comp hφ.tendsto_atTop)
    exact (hK.2.1.isClosed.mem_iff_infDist_zero hK.1).mpr he
  · intro y hy
    obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hK.2.1.isBounded
    let R := infDist x K + D
    have bounded (n : ℕ) (z : X) (hz : z ∈ K) : dist (walk f a x n) z ≤ R := by
      obtain ⟨u, hu, he⟩ := hK.2.1.exists_infDist_eq_dist hK.1 (walk f a x n)
      have hd := (bound n).trans (mul_le_of_le_one_left infDist_nonneg (pow_le_one₀ hq hq₁.le))
      calc
        _ ≤ dist (walk f a x n) u + dist u z := dist_triangle _ _ _
        _ ≤ R := by rw [← he]; exact add_le_add hd (hD hu hz)
    have late (ε : ℝ) (he : 0 < ε) (N : ℕ) : ∃ n ≥ N, dist (walk f a x n) y < ε := by
      obtain ⟨l, hl⟩ := ((decay q hq hq₁ R).eventually (gt_mem_nhds he)).exists
      obtain ⟨z, hz, w, hw⟩ := backwards hK a l hy
      obtain ⟨n, hn, hnw⟩ := late_word ha N l w
      refine ⟨n + l, by omega, ?_⟩
      rw [← hw]
      exact ((block_bound hq h a w x z n l hnw).trans
        (mul_le_mul_of_nonneg_left (bounded n z hz) (pow_nonneg hq l))).trans_lt
        (by rwa [mul_comm])
    have event : ∀ ε > (0 : ℝ), ∃ᶠ n in atTop, dist (walk f a x n) y < ε := by
      intro ε he
      rw [frequently_atTop]
      exact late ε he
    have cluster : MapClusterPt y atTop (walk f a x) :=
      Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mpr event
    exact cluster.tendsto_subseq

lemma words_almostSure {P : Measure (Fin k)} [IsProbabilityMeasure P]
    (hp : ∀ i, 0 < P {i}) : ∀ᵐ a ∂(Throws.law P), allWords a := by
  have hw (m : ℕ) (w : Fin m → Fin k) : ∀ᵐ a ∂(Throws.law P), occurs a m w := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Eventually.of_forall fun _ => ⟨0, fun j => Fin.elim0 j⟩
    · filter_upwards [Throws.every_word hp hm w] with a ha
      obtain ⟨n, hn⟩ := ha
      exact ⟨n, fun j => by simpa [Throws.piece, Throws.shift_iterate, Nat.add_comm] using hn j⟩
  exact ae_all_iff.mpr fun m => ae_all_iff.mpr (hw m)

/-- top.dynamics.chaos-game.proof. Deterministic tracking and simultaneous almost-sure drawing. -/
theorem certificate [CompleteSpace X] [Nonempty X] (_hk : 0 < k)
    (f : Fin k → X → X) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (h : ∀ i x y, dist (f i x) (f i y) ≤ q * dist x y) (K : Set X) (hK : Fixed f K) :
    (∀ a x n, infDist (walk f a x n) K ≤ q ^ n * infDist x K) ∧
    (∀ a, allWords a → ∀ x, limits (walk f a x) = K) ∧
    ∀ (P : Measure (Fin k)) [IsProbabilityMeasure P], (∀ i, 0 < P {i}) →
      ∀ᵐ a ∂(Throws.law P), allWords a ∧ ∀ x, limits (walk f a x) = K := by
  refine ⟨orbit_near hK hq h, fun _ ha => orbit_limits hK hq hq₁ h ha, ?_⟩
  intro P _ hp
  filter_upwards [words_almostSure hp] with a ha
  exact ⟨ha, orbit_limits hK hq hq₁ h ha⟩

end Arche.Lessons.Astra.TopDynamicsContraction1.Chaos
