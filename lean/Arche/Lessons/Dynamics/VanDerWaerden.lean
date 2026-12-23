import Mathlib

open Set Filter Topology Metric TopologicalSpace
namespace Arche.Lessons.Dynamics.VanDerWaerden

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

variable {c : ℕ}

def shift : (ℤ → Fin c) ≃ₜ (ℤ → Fin c) where
  toFun g m := g (m+1)
  invFun g m := g (m-1)
  left_inv g := by ext; simp
  right_inv g := by ext; simp
  continuous_toFun := continuous_pi fun m => continuous_apply _
  continuous_invFun := continuous_pi fun m => continuous_apply _

lemma integers (g : ℤ → Fin c) (k : ℕ) :
    ∃ a : ℤ, ∃ d : ℕ, 0 < d ∧ ∀ i : Fin k, g (a + ↑(i.val*d)) = g a := by
  let R := range fun a : ℤ => fun m : ℤ => g (m+a)
  let A := closure R
  have stable : MapsTo (⇑shift) R R := by
    rintro _ ⟨a, rfl⟩
    exact ⟨1+a, funext fun m => congrArg g (add_assoc m 1 a).symm⟩
  have back : MapsTo (⇑shift.symm) R R := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-1+a, funext fun m => congrArg g (by omega : m+(-1+a) = m-1+a)⟩
  have iffA (x : ℤ → Fin c) : x ∈ A ↔ shift x ∈ A := by
    refine ⟨fun h => stable.closure shift.continuous h, fun h => ?_⟩
    simpa using back.closure shift.symm.continuous h
  let S : A ≃ₜ A := shift.subtype iffA
  let : CompactSpace A := isCompact_iff_compactSpace.mp (show IsCompact A from isClosed_closure.isCompact)
  let : Nonempty A := (show A.Nonempty from (range_nonempty _).closure).to_subtype
  let : MetricSpace A := metrizableSpaceMetric A
  let C (j : Fin c) := {w : A | w.val 0 = j}
  have op (j : Fin c) : IsOpen (C j) :=
    (isOpen_discrete ({j} : Set (Fin c))).preimage
      (show Continuous (fun w : A => w.val 0) from
        (continuous_apply (A := fun _ : ℤ => Fin c) 0).comp continuous_subtypeVal)
  obtain ⟨e, he, cover⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ (X := A)) op (fun w _ => mem_iUnion.mpr ⟨w.val 0, rfl⟩)
  obtain ⟨w,d,hd,near⟩ := multiple S k e he
  obtain ⟨j,hj⟩ := cover w (mem_univ _)
  have it (n : ℕ) (m : ℤ) : (S^[n] w).val m = w.val (m+n) := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (S^[n] w).val (m+1) = _
      rw [ih]
      exact congrArg w.val (by omega)
  have same (i : ℕ) (hi : i ≤ k) : w.val ↑(i*d) = j := by
    have mem : S^[i*d] w ∈ ball w e := by
      by_cases h : i = 0
      · simpa [h] using (mem_ball_self (x := w) he)
      exact near i (by omega) hi
    have eq : (S^[i*d] w).val 0 = j := hj mem
    rwa [it, zero_add] at eq
  let D (i : Fin (k+1)) := {v : ℤ → Fin c | v ↑(i.val*d) = j}
  have od : IsOpen (⋂ i, D i) := isOpen_iInter_of_finite fun i =>
    (isOpen_discrete ({j} : Set (Fin c))).preimage (continuous_apply (A := fun _ : ℤ => Fin c) (↑(i.val*d) : ℤ))
  obtain ⟨_, matchD, a, rfl⟩ := _root_.mem_closure_iff.mp w.property _ od
    (mem_iInter.mpr fun i => same i.val (by omega))
  have agree (i : ℕ) (hi : i ≤ k) : g (↑(i*d)+a) = j :=
    mem_iInter.mp matchD ⟨i, by omega⟩
  refine ⟨a,d,hd, fun i => ?_⟩
  rw [add_comm, agree i.val (by omega)]
  simpa using (agree 0 (Nat.zero_le _)).symm

/-- comb.ramsey.van-der-waerden.proof-by-dynamics. Only values on [1,N] are used. -/
theorem finiteProgression (k c : ℕ) (hk : 0 < k) (_hc : 0 < c) :
    ∃ N : ℕ, ∀ g : ℕ → Fin c, ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧
      ∀ i : Fin k, a+i.val*d ≤ N ∧ g (a+i.val*d) = g a := by
  classical
  by_contra! bad
  choose g fail using bad
  let u (n : ℕ) (m : ℤ) := g (2*n+1) (m+n+1).toNat
  obtain ⟨γ, _, φ, mono, conv⟩ := isCompact_univ.tendsto_subseq
    (x := u) fun _ => mem_univ _
  obtain ⟨a,d,hd,prog⟩ := integers γ k
  have ev : ∀ᶠ n in atTop, ∀ i : Fin k,
      u (φ n) (a + ↑(i.val*d)) = γ a ∧
      -(φ n : ℤ) ≤ a + ↑(i.val*d) ∧ a + ↑(i.val*d) ≤ φ n := by
    apply eventually_all.mpr
    intro i
    let m := a + (↑(i.val*d) : ℤ)
    have h := (tendsto_pi_nhds.mp conv m).eventually
      (isOpen_discrete ({γ m} : Set (Fin c)) |>.mem_nhds (mem_singleton _))
    filter_upwards [h, mono.tendsto_atTop.eventually (eventually_ge_atTop m.natAbs)]
      with n hn bound
    exact ⟨(show u (φ n) m = γ m from hn).trans (prog i), by unfold m at *; omega,
      by unfold m at *; omega⟩
  obtain ⟨n, hn⟩ := ev.exists
  have first := hn ⟨0,hk⟩
  simp only [zero_mul, Nat.cast_zero, add_zero] at first
  obtain ⟨i, hi⟩ := fail (2*φ n+1) (a+φ n+1).toNat d (by omega) hd
  obtain ⟨eq, lo, up⟩ := hn i
  have val : (a+φ n+1).toNat + i.val*d = (a + ↑(i.val*d) + φ n + 1).toNat := by omega
  exact hi (by omega) (by rw [val]; exact eq.trans first.1.symm)

end Arche.Lessons.Dynamics.VanDerWaerden
