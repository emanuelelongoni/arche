import Arche.Lessons.Dynamics.Minimal

/-! Minimal orbit closures and return with bounded gaps. -/

open Set Filter Topology Metric
namespace Arche.Lessons.Next.N14Return.BoundedGaps
open Arche.Lessons.Dynamics.Minimal

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- The property (b): among any `g` successive integers `m, …, m + g - 1` there is an `n` for which
`T^n(x)` is nearer to `x` than `ε`. -/
def Punctual (T : X → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ g ≥ 1, ∀ m : ℕ, ∃ n, m ≤ n ∧ n ≤ m+g-1 ∧ dist (T^[n] x) x < ε

/-- The closure of the orbit of `x`. -/
def orbitClosure (T : X → X) (x : X) : Set X := closure (range fun n : ℕ => T^[n] x)

lemma mem_orbitClosure (T : X → X) (x : X) (n : ℕ) : T^[n] x ∈ orbitClosure T x :=
  subset_closure ⟨n, rfl⟩

/-- The closure of an orbit is nonempty, closed and invariant. -/
lemma good (hT : Continuous T) (x : X) : Good T (orbitClosure T x) := by
  refine ⟨⟨x, mem_orbitClosure T x 0⟩, isClosed_closure, MapsTo.closure ?_ hT⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨n+1, Function.iterate_succ_apply' T n x⟩

/-- Step 1. Finitely many of the sets `T^{-j}(U)` cover `M`. -/
lemma step1 [CompactSpace X] (hT : Continuous T) {x : X}
    (h : Minimal (Good T) (orbitClosure T x)) : Punctual T x := by
  intro ε hε
  -- the orbit of every point of `M` meets `U`, so the preimages cover `M`
  have cover : orbitClosure T x ⊆ ⋃ j : ℕ, T^[j] ⁻¹' ball x ε := by
    intro y hy
    have dense := (denseOrbit hT (good hT x)).mp h y hy
    have hx : x ∈ closure (range fun n : ℕ => T^[n] y) := by
      rw [dense]; exact mem_orbitClosure T x 0
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact mem_iUnion.mpr ⟨j, by rw [mem_preimage, mem_ball, dist_comm]; exact hj⟩
  obtain ⟨F, hF⟩ := (isClosed_closure.isCompact (s := orbitClosure T x)).elim_finite_subcover _
    (fun j => isOpen_ball.preimage (hT.iterate j)) cover
  refine ⟨F.sup id + 1, by omega, fun m => ?_⟩
  obtain ⟨j, hj, hm⟩ := mem_iUnion₂.mp (hF (mem_orbitClosure T x m))
  have : j ≤ F.sup id := Finset.le_sup (f := id) hj
  refine ⟨j+m, by omega, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  exact hm

/-- Step 2. The same wait `j` occurs infinitely often along `T^{m_i}(x) → y`. -/
lemma step2 (hT : Continuous T) {x : X} (h : Punctual T x) :
    Minimal (Good T) (orbitClosure T x) := by
  refine (denseOrbit hT (good hT x)).mpr fun y hy => ?_
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp hy
  choose m hm using hu
  -- `x` lies in the closure of the orbit of `y`
  have hx : x ∈ orbitClosure T y := by
    refine Metric.mem_closure_iff.mpr fun η hη => ?_
    obtain ⟨g, hg, wait⟩ := h (η/2) (by linarith)
    choose n h1 h2 h3 using fun i => wait (m i)
    obtain ⟨⟨j, hj⟩, often⟩ := Finite.exists_infinite_fiber
      (fun i : ℕ => (⟨n i-m i, by have := h1 i; have := h2 i; omega⟩ : Fin g))
    have often := Set.infinite_coe_iff.mp often
    obtain ⟨φ, hφ, hmem⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.mpr often)
    have conv : Tendsto (fun i => T^[j] (u (φ i))) atTop (𝓝 (T^[j] y)) :=
      ((hT.iterate j).tendsto y).comp (lim.comp hφ.tendsto_atTop)
    have le : dist (T^[j] y) x ≤ η/2 := by
      refine le_of_tendsto (conv.dist tendsto_const_nhds) (Eventually.of_forall fun i => ?_)
      have e : n (φ i)-m (φ i) = j := congrArg Fin.val (hmem i)
      have e' : n (φ i) = j+m (φ i) := by have := h1 (φ i); omega
      have := h3 (φ i)
      rw [e', Function.iterate_add_apply] at this
      rw [← hm (φ i)]
      exact this.le
    exact ⟨_, ⟨j, rfl⟩, by rw [dist_comm]; change dist (T^[j] y) x < η; linarith⟩
  -- so this closure contains the orbit of `x` and its closure
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (range_subset_iff.mpr fun n => (good hT x).2.2.iterate n hy)
      isClosed_closure
  · exact closure_minimal (range_subset_iff.mpr fun n => (good hT y).2.2.iterate n hx)
      isClosed_closure

/-- `ana.recurrence.bounded-gaps.proof`. Let `T` be a continuous map of a compact metric space to itself.
The closure of the orbit of `x` is minimal (a minimal nonempty closed set that `T` maps into itself) if
and only if `x` comes back near itself with bounded gaps. If the space is not empty, a point that does
so exists. -/
theorem boundedGaps [CompactSpace X] (hT : Continuous T) :
    (∀ x, Minimal (Good T) (closure (range fun n : ℕ => T^[n] x)) ↔
      ∀ ε > 0, ∃ g ≥ 1, ∀ m : ℕ, ∃ n, m ≤ n ∧ n ≤ m+g-1 ∧ dist (T^[n] x) x < ε) ∧
    (Nonempty X →
      ∃ x, ∀ ε > 0, ∃ g ≥ 1, ∀ m : ℕ, ∃ n, m ≤ n ∧ n ≤ m+g-1 ∧ dist (T^[n] x) x < ε) := by
  refine ⟨fun x => ⟨step1 hT, step2 hT⟩, fun _ => ?_⟩
  -- Step 3
  obtain ⟨M, hM⟩ := existence T
  obtain ⟨x, hx⟩ := hM.1.1
  have e : orbitClosure T x = M := (denseOrbit hT hM.1).mp hM x hx
  exact ⟨x, step1 hT (e ▸ hM)⟩

end Arche.Lessons.Next.N14Return.BoundedGaps
