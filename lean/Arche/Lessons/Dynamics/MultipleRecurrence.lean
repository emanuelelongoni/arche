import Mathlib

open Set Filter Topology Metric TopologicalSpace
namespace Arche.Lessons.Dynamics.MultipleRecurrence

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

/-- top.dynamics.multiple-recurrence.proof. Work inside the minimal set throughout. -/
theorem multiple {Y : Type*} [MetricSpace Y] [Nonempty Y] [CompactSpace Y]
    (f : Y ≃ₜ Y) (k : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ x : Y, ∃ n : ℕ, 0 < n ∧ ∀ i : ℕ, 0 < i → i ≤ k → dist (f^[i*n] x) x < e := by
  classical
  obtain ⟨M, hm⟩ := existence (⇑f)
  have hc := hm.1.2.1.isCompact
  have inv := hm.1.2.2
  have back : MapsTo (⇑f.symm) M M := by
    intro x hx
    rw [← onto f.continuous hm] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  suffices claim : ∀ r : ℕ, ∀ b : ℝ, 0 < b → ∃ x ∈ M, ∃ n : ℕ, 0 < n ∧
      ∀ i : ℕ, 0 < i → i ≤ r → dist (f^[i*n] x) x < b by
    obtain ⟨x, _, h⟩ := claim k e he
    exact ⟨x, h⟩
  intro r
  induction r with
  | zero =>
    intro b _
    obtain ⟨x, hx⟩ := hm.1.1
    exact ⟨x, hx, 1, by decide, fun i hi hi' => by omega⟩
  | succ r ih =>
    have returns (U : Set Y) (hu : IsOpen U) (hne : (U ∩ M).Nonempty) :
        ∃ y ∈ M, ∃ n : ℕ, 0 < n ∧ ∀ i : ℕ, i ≤ r → f^[i*n] y ∈ U := by
      have cover : M ⊆ ⋃ j : ℕ, f^[j] ⁻¹' U := by
        intro x hx
        obtain ⟨z, hz, hzm⟩ := hne
        rw [← (denseOrbit f.continuous hm.1).mp hm x hx] at hzm
        obtain ⟨_, hw, j, rfl⟩ := _root_.mem_closure_iff.mp hzm U hu hz
        exact mem_iUnion.mpr ⟨j, hw⟩
      obtain ⟨d, hd, balls⟩ := lebesgue_number_lemma_of_metric hc
        (fun j => hu.preimage (f.continuous.iterate j)) cover
      obtain ⟨x, hx, n, hn, near⟩ := ih d hd
      obtain ⟨j, hj⟩ := balls x hx
      refine ⟨f^[j] x, inv.iterate j hx, n, hn, fun i hi => ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      apply hj
      cases i with
      | zero => simpa using hd
      | succ i => exact near _ (Nat.succ_pos _) hi
    intro b hb
    let State := {p : Y × Set Y // p.1 ∈ M ∧ IsOpen p.2 ∧ p.1 ∈ p.2}
    let W (p : State) := p.val.2 ∩ ball p.val.1 (b/2)
    have advance (p : State) : ∃ q : State, ∃ n : ℕ, 0 < n ∧
        ∀ z ∈ q.val.2, ∀ i : ℕ, 0 < i → i ≤ r+1 → f^[i*n] z ∈ W p := by
      have op : IsOpen (W p) := p.property.2.1.inter isOpen_ball
      obtain ⟨y, hy, n, hn, ret⟩ := returns _ op
        ⟨_, ⟨p.property.2.2, mem_ball_self (half_pos hb)⟩, p.property.1⟩
      let z := f.symm^[n] y
      have cancel : f^[n] z = y := (Function.LeftInverse.iterate f.apply_symm_apply n) y
      let V := ⋂ i ∈ Finset.Icc 1 (r+1), f^[i*n] ⁻¹' W p
      have vo : IsOpen V := isOpen_biInter_finset fun i _ =>
        op.preimage (f.continuous.iterate _)
      have vz : z ∈ V := by
        apply mem_iInter₂.mpr
        intro i hi
        obtain ⟨lo, up⟩ := Finset.mem_Icc.mp hi
        cases i with
        | zero => omega
        | succ i =>
          change f^[(i+1)*n] z ∈ W p
          rw [Nat.succ_mul, Function.iterate_add_apply, cancel]
          exact ret i (by omega)
      exact ⟨⟨(z,V), back.iterate n hy, vo, vz⟩, n, hn, fun _ hz i hi up =>
        mem_iInter₂.mp (show _ ∈ V from hz) i (Finset.mem_Icc.mpr ⟨hi,up⟩)⟩
    choose nextP step using advance
    obtain ⟨x, hx⟩ := hm.1.1
    let P : ℕ → State := Nat.rec ⟨(x,univ), hx, isOpen_univ, mem_univ _⟩ (fun _ => nextP)
    have chain (j l : ℕ) (lt : l < j) : ∃ N : ℕ, 0 < N ∧
        ∀ z ∈ (P j).val.2, ∀ i : ℕ, 0 < i → i ≤ r+1 →
          dist (f^[i*N] z) (P l).val.1 < b/2 := by
      induction j with
      | zero => omega
      | succ j ihj =>
        obtain ⟨n, hn, h⟩ := step (P j)
        by_cases eq : l = j
        · subst l
          exact ⟨n, hn, fun z hz i hi up => (h z hz i hi up).2⟩
        obtain ⟨N, hN, old⟩ := ihj (by omega)
        refine ⟨N+n, by omega, fun z hz i hi up => ?_⟩
        rw [Nat.mul_add, Function.iterate_add_apply]
        exact old _ (h z hz i hi up).1 i hi up
    let a (j : ℕ) := (P j).val.1
    obtain ⟨w, _, φ, mono, conv⟩ := hc.tendsto_subseq (x := a) fun j => (P j).property.1
    obtain ⟨m, close⟩ := Metric.tendsto_atTop.mp conv (b/4) (by positivity)
    have pair : dist (a (φ m)) (a (φ (m+1))) < b/2 := by
      have u : dist (a (φ m)) w < b/4 := close m le_rfl
      have v : dist (a (φ (m+1))) w < b/4 := close (m+1) (by omega)
      linarith [dist_triangle_right (a (φ m)) (a (φ (m+1))) w]
    obtain ⟨N, hN, near⟩ := chain _ _ (mono (Nat.lt_succ_self m))
    refine ⟨_, (P (φ (m+1))).property.1, N, hN, fun i hi up => ?_⟩
    have d := near _ (P (φ (m+1))).property.2.2 i hi up
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add d pair).trans_eq (add_halves b))

end Arche.Lessons.Dynamics.MultipleRecurrence
