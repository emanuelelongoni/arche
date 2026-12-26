import Arche.Lessons.Next.N4Mapping.NeverOpposite
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
There are at most countably many classes of maps from a compact metric space to a sphere: a finite
table of fractions fixes the class.
-/

namespace Arche.Lessons.Next.N4Mapping.Kinds
open Set
open NeverOpposite (Sphere Kind)

variable {K : Type*} [MetricSpace K] [CompactSpace K] {n : ℕ}

/-- Step 1: a finite set such that each point has a distance less than `1/(m+1)` from it. -/
theorem finite_net (K : Type*) [MetricSpace K] [CompactSpace K] (m : ℕ) :
    ∃ E : Set K, E.Finite ∧ ∀ x, ∃ p ∈ E, dist x p < 1 / ((m : ℝ) + 1) := by
  obtain ⟨E, -, fin, cover⟩ := (isCompact_univ (X := K)).finite_cover_balls
    (e := 1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨E, fin, fun x => ?_⟩
  simpa using cover (mem_univ x)

/-- The point with the fractions `q` as coordinates. -/
noncomputable def point (q : Fin (n + 1) → ℚ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i => (q i : ℝ)

/-- The points with rational coordinates are dense. -/
theorem point_dense (y : EuclideanSpace ℝ (Fin (n + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Fin (n + 1) → ℚ, dist y (point q) < ε := by
  have d : DenseRange fun q : Fin (n + 1) → ℚ => (fun i => (q i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have d2 : DenseRange (point (n := n)) :=
    (WithLp.toLp_surjective 2).denseRange.comp d (PiLp.continuous_toLp 2 _)
  exact Metric.denseRange_iff.mp d2 y ε hε

/-- `(m, q)` is a table of `f`, for the finite sets `E`. -/
def IsTable (E : ℕ → Set K) (f : C(K, Sphere n)) (T : Σ m, E m → Fin (n + 1) → ℚ) : Prop :=
  (∀ x y, dist x y < 1 / ((T.1 : ℝ) + 1) → dist (f x) (f y) ≤ 1 / 3) ∧
    ∀ p : E T.1, dist (f p : EuclideanSpace ℝ (Fin (n + 1))) (point (T.2 p)) ≤ 1 / 3

/-- Step 1: every map has a table. -/
theorem exists_table (E : ℕ → Set K) (f : C(K, Sphere n)) : ∃ T, IsTable E f T := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (1 / 3) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  choose q hq using fun p : E m => point_dense (f p : EuclideanSpace ℝ (Fin (n + 1)))
    (show (0 : ℝ) < 1 / 3 by norm_num)
  exact ⟨⟨m, q⟩, fun x y hxy => (h (hxy.trans hm)).le, fun p : E m => (hq p).le⟩

omit [CompactSpace K] in
/-- Step 2: maps with a common table are homotopic. -/
theorem homotopic_of_table {E : ℕ → Set K} (hE : ∀ m x, ∃ p ∈ E m, dist x p < 1 / ((m : ℝ) + 1))
    {f g : C(K, Sphere n)} {T : Σ m, E m → Fin (n + 1) → ℚ} (hf : IsTable E f T)
    (hg : IsTable E g T) : f.Homotopic g := by
  refine NeverOpposite.homotopic_of_close f g fun x => ?_
  obtain ⟨p, hp, hx⟩ := hE T.1 x
  have h1 := hf.1 x p hx
  have h2 := hf.2 ⟨p, hp⟩
  have h3 := hg.2 ⟨p, hp⟩
  have h4 := hg.1 x p hx
  rw [Subtype.dist_eq] at h1 h4 ⊢
  rw [dist_comm] at h3 h4
  have := dist_triangle4 (f x : EuclideanSpace ℝ (Fin (n + 1))) (f p) (point (T.2 ⟨p, hp⟩)) (g x)
  have := dist_triangle (point (T.2 ⟨p, hp⟩)) (g p : EuclideanSpace ℝ (Fin (n + 1))) (g x)
  linarith

/-- Certifies `top.mapping.countably-many-kinds.proof`. -/
theorem countably_many_kinds (K : Type*) [MetricSpace K] [CompactSpace K] (n : ℕ) :
    Countable (Kind K (Sphere n)) := by
  choose E fin hE using finite_net K
  have (m : ℕ) : Finite (E m) := fin m
  -- there are countably many tables
  have tables : Countable (Σ m, E m → Fin (n + 1) → ℚ) := inferInstance
  -- each class gets a table of one of its members
  choose T hT using fun c : Kind K (Sphere n) =>
    exists_table E c.out
  refine Function.Injective.countable (f := T) fun c c' e => ?_
  have h := homotopic_of_table hE (hT c) (e ▸ hT c')
  rw [← c.out_eq, ← c'.out_eq]
  exact Quotient.sound h

end Arche.Lessons.Next.N4Mapping.Kinds
