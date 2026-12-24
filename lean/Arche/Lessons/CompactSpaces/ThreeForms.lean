import Mathlib

open Set Filter Topology Metric

namespace Arche.Lessons.CompactSpaces.ThreeForms

universe u
variable {X : Type u} [MetricSpace X]

def Sequential (X : Type u) [MetricSpace X] : Prop :=
  ∀ x : ℕ → X, ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)

def Complete (X : Type u) [MetricSpace X] : Prop :=
  ∀ x : ℕ → X, CauchySeq x → ∃ a, Tendsto x atTop (𝓝 a)

def Nets (X : Type u) [MetricSpace X] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset X, ∀ x : X, ∃ y ∈ s, x ∈ ball y ε

private theorem first (h : CompactSpace X) : Sequential X := by
  intro x
  by_contra bad
  have avoid (a : X) : ∃ r > 0, ∀ᶠ n in atTop, x n ∉ ball a r := by
    by_contra! no
    apply bad
    refine ⟨a, MapClusterPt.tendsto_subseq (mapClusterPt_iff_frequently.mpr ?_)⟩
    intro S hs
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hs
    exact (no r hr).mono fun _ hn => sub hn
  choose r hr ha using avoid
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun a => ball a (r a))
    (fun _ => isOpen_ball) (fun a _ => mem_iUnion.mpr ⟨a, mem_ball_self (hr a)⟩)
  obtain ⟨n, hn⟩ := ((eventually_all_finset s).mpr (fun a _ => ha a)).exists
  obtain ⟨a, h₁, h₂⟩ := mem_iUnion₂.mp (hs (mem_univ (x n)))
  exact hn a h₁ h₂

private theorem second (h : Sequential X) : Complete X ∧ Nets X := by
  constructor
  · intro x hx
    obtain ⟨a, φ, hm, ht⟩ := h x
    exact ⟨a, tendsto_nhds_of_cauchySeq_of_subseq hx hm.tendsto_atTop ht⟩
  intro ε he
  by_contra! fail
  have next (s : Finset X) (_ : ∀ x ∈ s, True) :
      ∃ y : X, True ∧ ∀ x ∈ s, ε ≤ dist y x := by
    obtain ⟨y, hy⟩ := fail s
    exact ⟨y, trivial, fun x hx => le_of_not_gt fun lt => hy x hx (mem_ball.mpr lt)⟩
  obtain ⟨x, _, sep⟩ := exists_seq_of_forall_finset_exists (fun _ : X => True)
    (fun a b => ε ≤ dist b a) next
  obtain ⟨_, φ, hm, ht⟩ := h x
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε he
  exact (hn (N+1) (by omega) N le_rfl).not_ge (sep _ _ (hm (Nat.lt_succ_self N)))

variable {ι : Type u}

private def Bad (U : ι → Set X) (A : Set X) : Prop :=
  ¬ ∃ s : Finset ι, A ⊆ ⋃ i ∈ s, U i

private theorem refineBall (nets : Nets X) {U : ι → Set X} {A : Set X}
    (bad : Bad U A) (r : ℝ) (hr : 0 < r) :
    ∃ x, Bad U (ball x r) ∧ (A ∩ ball x r).Nonempty := by
  classical
  obtain ⟨s, hs⟩ := nets r hr
  by_contra! no
  have good (x : X) : ∃ t : Finset ι, A ∩ ball x r ⊆ ⋃ i ∈ t, U i := by
    by_cases h : Bad U (ball x r)
    · exact ⟨∅, fun y hy => False.elim (Set.ne_empty_iff_nonempty.mpr ⟨y, hy⟩ (no x h))⟩
    unfold Bad at h
    obtain ⟨t, ht⟩ := not_not.mp h
    exact ⟨t, fun y hy => ht hy.2⟩
  choose t ht using good
  apply bad
  refine ⟨s.biUnion t, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hs y
  obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (ht x ⟨hy, hxy⟩)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨x, hx, hi⟩, hiy⟩

private theorem third (h : Complete X ∧ Nets X) : CompactSpace X := by
  classical
  constructor
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho cov
  by_contra bad
  let r := fun n : ℕ => (1/2 : ℝ)^n
  have pos (n) : 0 < r n := by unfold r; positivity
  obtain ⟨a, ha, _⟩ := refineBall h.2 (U := U) (A := univ) bad _ (pos 0)
  let P := fun n => {x : X // Bad U (ball x (r n))}
  have step (n) (x : P n) :
      ∃ y : P (n+1), (ball x.val (r n) ∩ ball y.val (r (n+1))).Nonempty := by
    obtain ⟨y, hy, hit⟩ := refineBall h.2 x.property _ (pos (n+1))
    exact ⟨⟨y, hy⟩, hit⟩
  let z : ∀ n, P n := Nat.rec (motive := P) ⟨a, ha⟩ (fun n x => (step n x).choose)
  let x := fun n => (z n).val
  have bound (n) : dist (x n) (x (n+1)) < r n + r (n+1) := by
    have meet : (ball (x n) (r n) ∩ ball (x (n+1)) (r (n+1))).Nonempty :=
      (step n (z n)).choose_spec
    obtain ⟨y, hy, hy'⟩ := meet
    exact lt_of_le_of_lt (dist_triangle_left _ _ y)
      (add_lt_add (mem_ball.mp hy) (mem_ball.mp hy'))
  have c : CauchySeq x := by
    apply cauchySeq_of_le_geometric (1/2) (3/2) (by norm_num)
    intro n
    apply (bound n).le.trans
    unfold r
    rw [pow_succ]
    linarith
  obtain ⟨b, hb⟩ := h.1 x c
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cov (mem_univ b))
  obtain ⟨ε, he, sub⟩ := Metric.isOpen_iff.mp (ho i) b hi
  have lim : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn, hn'⟩ := ((Metric.tendsto_nhds.mp hb _ (half_pos he)).and
    (lim.eventually (gt_mem_nhds (half_pos he)))).exists
  apply (z n).property
  refine ⟨{i}, fun y hy => mem_iUnion₂.mpr ⟨i, by simp, sub ?_⟩⟩
  have d : dist y (x n) < r n := hy
  rw [mem_ball]
  linarith [dist_triangle y (x n) b]

/-- top.compact.three-forms.proof -/
theorem cycle (X : Type u) [MetricSpace X] :
    (CompactSpace X → Sequential X) ∧
    (Sequential X → Complete X ∧ Nets X) ∧
    (Complete X ∧ Nets X → CompactSpace X) :=
  ⟨first, second, third⟩


end Arche.Lessons.CompactSpaces.ThreeForms
