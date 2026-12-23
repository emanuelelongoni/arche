import Mathlib

open Set Filter Topology Metric TopologicalSpace
namespace Arche.Lessons.Dynamics.Minimal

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

/-- top.dynamics.minimal.proof-by-zorn (c). -/
lemma onto [CompactSpace X] [T2Space X] (hT : Continuous T) {M : Set X}
    (hm : Minimal (Good T) M) : T '' M = M := by
  have h := hm.1
  have sub := h.2.2.image_subset
  exact Subset.antisymm sub (hm.2 ⟨h.1.image T, (h.2.1.isCompact.image hT).isClosed,
    fun x hx => ⟨x, sub hx, rfl⟩⟩ sub)

/-- top.dynamics.minimal.proof-by-a-countable-base. -/
theorem byBasis {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : Y → Y} (hf : Continuous f) : ∃ M, Minimal (Good f) M := by
  classical
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have pos (n : ℕ) : 0 < r n := by unfold r; positivity
  choose centers _ finite cover using fun n =>
    (isCompact_univ (X := Y)).finite_cover_balls (pos n)
  let B := ⋃ n : ℕ, (fun y => ball y (r n)) '' centers n
  have count : B.Countable := countable_iUnion fun n => (finite n).countable.image _
  have opened : ∀ V ∈ B, IsOpen V := by
    intro V h
    obtain ⟨n,y,_,rfl⟩ := mem_iUnion.mp h
    exact isOpen_ball
  have refineOpen {z : Y} {O : Set Y} (hz : z ∈ O) (ho : IsOpen O) :
      ∃ V ∈ B, z ∈ V ∧ V ⊆ O := by
    obtain ⟨e,he,sub⟩ := Metric.isOpen_iff.mp ho z hz
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.eventually
      (gt_mem_nhds (half_pos he))).exists
    obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.mp (cover n (mem_univ z))
    refine ⟨_, mem_iUnion.mpr ⟨n,y,hy,rfl⟩, hzy, fun w hw => sub ?_⟩
    exact (dist_triangle_right w z y).trans_lt
      ((add_lt_add ((mem_ball.mp hw).trans hn) ((mem_ball.mp hzy).trans hn)).trans_eq
        (add_halves e))
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨V, hv, _⟩ := refineOpen (mem_univ y) isOpen_univ
  obtain ⟨U, hU⟩ := count.exists_eq_range ⟨V, hv⟩
  rw [hU] at opened refineOpen
  have step (n : ℕ) (A : {s // Good f s}) :
      ∃ D : {s // Good f s}, D.val ⊆ A.val ∧
        (Disjoint D.val (U n) ∨ ∀ x ∈ A.val, ∃ j : ℕ, f^[j] x ∈ U n) := by
    let W := A.val ∩ ⋂ j : ℕ, (f^[j] ⁻¹' U n)ᶜ
    by_cases ne : W.Nonempty
    · have cl : IsClosed W := A.property.2.1.inter (isClosed_iInter fun j =>
        ((opened _ (mem_range_self n)).preimage (hf.iterate j)).isClosed_compl)
      have inv : MapsTo f W W := by
        intro x hx
        refine ⟨A.property.2.2 hx.1, mem_iInter.mpr fun j => ?_⟩
        exact mem_iInter.mp hx.2 (j+1)
      exact ⟨⟨W, ne, cl, inv⟩, inter_subset_left, Or.inl
        (disjoint_left.mpr fun _ h => mem_iInter.mp h.2 0)⟩
    · refine ⟨A, Subset.rfl, Or.inr fun x hx => ?_⟩
      by_contra! h
      exact ne ⟨x, hx, mem_iInter.mpr fun j => h j⟩
  choose nextD spec using step
  let F : ℕ → {s // Good f s} := Nat.rec ⟨univ, univ_nonempty, isClosed_univ,
    mapsTo_univ _ _⟩ nextD
  let M := ⋂ n, (F n).val
  have good : Good f M := by
    refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      _ (fun n => (spec n (F n)).1) (fun n => (F n).property.1)
      (F 0).property.2.1.isCompact (fun n => (F n).property.2.1),
      isClosed_iInter (fun n => (F n).property.2.1), ?_⟩
    exact fun _ hx => mem_iInter.mpr fun n => (F n).property.2.2 (mem_iInter.mp hx n)
  refine ⟨M, (denseOrbit hf good).2 fun x hx => Subset.antisymm
    (closure_minimal (range_subset_iff.mpr fun j => good.2.2.iterate j hx) good.2.1) ?_⟩
  intro z hz
  apply _root_.mem_closure_iff.mpr
  intro O ho hzo
  obtain ⟨_, ⟨n, rfl⟩, hzn, sub⟩ := refineOpen hzo ho
  have hit := (spec n (F n)).2.resolve_left fun h =>
    disjoint_left.mp h (mem_iInter.mp hz (n+1)) hzn
  obtain ⟨j, hj⟩ := hit x (mem_iInter.mp hx n)
  exact ⟨_, sub hj, j, rfl⟩

/-- top.dynamics.minimal.proof-by-zorn. Existence, characterization and image. -/
theorem minimalSets [CompactSpace X] [T2Space X] [Nonempty X] (hT : Continuous T) :
    (∃ M, Minimal (Good T) M) ∧
    (∀ M, Good T M → (Minimal (Good T) M ↔
      ∀ x ∈ M, closure (range fun n : ℕ => T^[n] x) = M)) ∧
    ∀ M, Minimal (Good T) M → T '' M = M :=
  ⟨existence T, fun _ => denseOrbit hT, fun _ => onto hT⟩

/-- top.dynamics.minimal.proof-by-a-countable-base. Existence, characterization and image. -/
theorem metricMinimalSets {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {T : Y → Y} (hT : Continuous T) :
    (∃ M, Minimal (Good T) M) ∧
    (∀ M, Good T M → (Minimal (Good T) M ↔
      ∀ x ∈ M, closure (range fun n : ℕ => T^[n] x) = M)) ∧
    ∀ M, Minimal (Good T) M → T '' M = M :=
  ⟨byBasis hT, fun _ => denseOrbit hT, fun _ => onto hT⟩

end Arche.Lessons.Dynamics.Minimal
