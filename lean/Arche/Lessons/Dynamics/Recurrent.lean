import Mathlib

open Set Filter Topology Metric TopologicalSpace
namespace Arche.Lessons.Dynamics.Recurrent

variable {X : Type*} [TopologicalSpace X] {T : X → X}

def Good (T : X → X) (M : Set X) :=
  M.Nonempty ∧ IsClosed M ∧ MapsTo T M M

/-- top.dynamics.minimal.proof-by-zorn (a). -/
lemma existence [CompactSpace X] [Nonempty X] (T : X → X) :
    ∃ M, Minimal (Good T) M := by
  have bound : ∀ c ⊆ {M | Good T M}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ b ∈ {M | Good T M}, ∀ s ∈ c, b ⊆ s := by
    intro c sub chain ne
    have H : ∀ s ∈ c, Good T s := fun _ h => sub h
    let : Nonempty c := ne.to_subtype
    have common := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (show IsChain (fun a b : Set X => b ⊆ a) c from chain.symm).directedOn (fun s h => (H s h).1)
      (fun s h => (H s h).2.1.isCompact) (fun s h => (H s h).2.1)
    refine ⟨⋂₀ c, ⟨common, isClosed_sInter (fun s h => (H s h).2.1), ?_⟩,
      fun _ h => sInter_subset_of_mem h⟩
    exact fun _ hx => mem_sInter.mpr fun s hs => (H s hs).2.2 (mem_sInter.mp hx s hs)
  obtain ⟨M, _, h⟩ := zorn_superset_nonempty _ bound univ
    ⟨univ_nonempty, isClosed_univ, mapsTo_univ _ _⟩
  exact ⟨M, h⟩

/-- top.dynamics.minimal.proof-by-zorn (b). -/
lemma denseOrbit (hT : Continuous T) {M : Set X} (h : Good T M) :
    Minimal (Good T) M ↔ ∀ x ∈ M, closure (range fun n : ℕ => T^[n] x) = M := by
  constructor
  · intro hm x hx
    have sub : range (fun n : ℕ => T^[n] x) ⊆ M :=
      range_subset_iff.mpr fun n => h.2.2.iterate n hx
    have inv : MapsTo T (range fun n : ℕ => T^[n] x) (range fun n : ℕ => T^[n] x) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨n+1, Function.iterate_succ_apply' T n x⟩
    have hs := closure_minimal sub h.2.1
    exact Subset.antisymm hs (hm.2 ⟨(range_nonempty _).closure, isClosed_closure,
      inv.closure hT⟩ hs)
  · refine fun hd => ⟨h, ?_⟩
    intro A ha _
    obtain ⟨x, hx⟩ := ha.1
    have sub : A ⊆ M := by assumption
    rw [← hd x (sub hx)]
    exact closure_minimal (range_subset_iff.mpr fun n => ha.2.2.iterate n hx) ha.2.1

def Returns {Y : Type*} [MetricSpace Y] (f : Y → Y) (x : Y) :=
  ∃ n : ℕ → ℕ, (∀ k, 0 < n k) ∧ StrictMono n ∧
    Tendsto (fun k => f^[n k] x) atTop (𝓝 x)

/-- top.dynamics.recurrent.proof. Both existence and all minimal points. -/
theorem recurrence {Y : Type*} [MetricSpace Y] [Nonempty Y] [CompactSpace Y]
    {f : Y → Y} (hf : Continuous f) :
    (∃ x, Returns f x) ∧ ∀ M, Minimal (Good f) M → ∀ x ∈ M, Returns f x := by
  suffices H : ∀ M, Minimal (Good f) M → ∀ x ∈ M, Returns f x by
    obtain ⟨M, hm⟩ := existence f
    obtain ⟨x, hx⟩ := hm.1.1
    exact ⟨⟨x, H M hm x hx⟩, H⟩
  intro M hm x hx
  have once (e : ℝ) (he : 0 < e) : ∃ n : ℕ, 0 < n ∧ dist (f^[n] x) x < e := by
    have mem : x ∈ closure (range fun j : ℕ => f^[j] (f x)) := by
      rwa [(denseOrbit hf hm.1).mp hm _ (hm.1.2.2 hx)]
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp mem e he
    exact ⟨j+1, Nat.succ_pos _, (dist_comm _ _).trans_lt hj⟩
  by_cases periodic : ∃ n : ℕ, 0 < n ∧ f^[n] x = x
  · obtain ⟨n, hn, fix⟩ := periodic
    refine ⟨fun k => n*(k+1), fun k => by positivity,
      strictMono_nat_of_lt_succ fun k => Nat.mul_lt_mul_of_pos_left (by omega) hn, ?_⟩
    simp only [Function.iterate_mul, Function.iterate_fixed fix]
    exact tendsto_const_nhds
  push Not at periodic
  have small (k m : ℕ) : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / ((k : ℝ)+1) ∧
      ∀ j : ℕ, 0 < j → j ≤ m → e < dist (f^[j] x) x := by
    induction m with
    | zero => exact ⟨_, by positivity, le_refl _, fun j h hj => by omega⟩
    | succ m ih =>
      obtain ⟨e, he, le, bound⟩ := ih
      have pos := dist_pos.mpr (periodic (m+1) (Nat.succ_pos _))
      refine ⟨min e (dist (f^[m+1] x) x / 2), lt_min he (by positivity),
        (min_le_left _ _).trans le, fun j hj hjm => ?_⟩
      rcases Nat.eq_or_lt_of_le hjm with rfl | lt
      · exact (min_le_right _ _).trans_lt (by linarith)
      · exact (min_le_left _ _).trans_lt (bound j hj (by omega))
  have later (k m : ℕ) : ∃ n : ℕ, m < n ∧ dist (f^[n] x) x < 1 / ((k : ℝ)+1) := by
    obtain ⟨e, he, le, bound⟩ := small k m
    obtain ⟨n, hn, near⟩ := once e he
    exact ⟨n, lt_of_not_ge fun h => (bound n hn h).asymm near, near.trans_le le⟩
  choose pick spec using later
  let a : ℕ → ℕ := Nat.rec 0 pick
  refine ⟨fun k => a (k+1), fun k => Nat.zero_le _ |>.trans_lt (spec k (a k)).1,
    strictMono_nat_of_lt_succ fun k => (spec (k+1) (a (k+1))).1, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds he)] with k hk
  exact (spec k (a k)).2.trans hk

end Arche.Lessons.Dynamics.Recurrent
