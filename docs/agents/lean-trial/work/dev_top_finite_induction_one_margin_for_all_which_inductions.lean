import Mathlib

namespace Trial

open Filter Set Topology

/-! Two-point metric space of distance `1`, the counterexample in the explanation. -/

inductive TwoPt
  | p
  | q
  deriving DecidableEq, Fintype

def twoEmbed : TwoPt → ℝ
  | .p => 0
  | .q => 1

lemma twoEmbed_injective : Function.Injective twoEmbed := by
  rintro ⟨⟩ ⟨⟩ h
  · rfl
  · exact (zero_ne_one h).elim
  · exact (one_ne_zero h).elim
  · rfl

noncomputable instance : MetricSpace TwoPt :=
  MetricSpace.induced twoEmbed twoEmbed_injective inferInstance

instance : CompactSpace TwoPt := inferInstance

lemma dist_p_q : dist TwoPt.p TwoPt.q = 1 := by
  change dist (0 : ℝ) (1 : ℝ) = 1
  simp [Real.dist_eq]

lemma dist_q_p : dist TwoPt.q TwoPt.p = 1 := by
  rw [dist_comm, dist_p_q]

lemma dist_two (x y : TwoPt) : dist x y = if x = y then 0 else 1 := by
  cases x <;> cases y <;> simp [dist_p_q, dist_q_p, dist_self]

lemma isOpen_singleton_two (x : TwoPt) : IsOpen ({x} : Set TwoPt) := by
  rw [Metric.isOpen_iff]
  intro y hy
  rw [mem_singleton_iff] at hy
  subst y
  refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
  intro z hz
  rw [Metric.mem_ball, dist_two] at hz
  split_ifs at hz with h
  · exact h
  · norm_num at hz

lemma not_connected_two : ¬ ConnectedSpace TwoPt := by
  intro _
  have hp : IsOpen ({TwoPt.p} : Set TwoPt) := isOpen_singleton_two _
  have hq : IsOpen ({TwoPt.q} : Set TwoPt) := isOpen_singleton_two _
  have hpre := isPreconnected_univ ({TwoPt.p} : Set TwoPt) {TwoPt.q} hp hq
    (by
      intro x _
      cases x <;> simp)
    ⟨TwoPt.p, trivial, rfl⟩ ⟨TwoPt.q, trivial, rfl⟩
  simp at hpre

lemma not_pathConnected_two : ¬ PathConnectedSpace TwoPt := fun _ =>
  not_connected_two inferInstance

lemma not_empty_two : ¬ IsEmpty TwoPt := fun h => h.false TwoPt.p

/-! Option 0: countability (and finiteness) pass from local opens to a compact space. -/

lemma countable_of_local {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) : Countable X := by
  choose U hUo hx hUc using h
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  have hct : (⋃ i ∈ t, U i).Countable :=
    (t.finite_toSet.countable).biUnion fun i _ => hUc i
  exact countable_univ_iff.mp (hct.mono ht)

lemma finite_of_local {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Finite) : Finite X := by
  choose U hUo hx hUf using h
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  have hf : (⋃ i ∈ t, U i).Finite := t.finite_toSet.biUnion fun i _ => hUf i
  exact finite_univ_iff.mp (hf.subset ht)

/-! Option 2: a countable subcover from a given family passes from local opens to compact `X`. -/

lemma countable_cover_of_local {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (ℱ : Set (Set X))
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ 𝒞 : Set (Set X), 𝒞 ⊆ ℱ ∧ 𝒞.Countable ∧ U ⊆ ⋃₀ 𝒞) :
    ∃ 𝒞 : Set (Set X), 𝒞 ⊆ ℱ ∧ 𝒞.Countable ∧ (univ : Set X) ⊆ ⋃₀ 𝒞 := by
  have h' : ∀ x, ∃ (U : Set X) (𝒞 : Set (Set X)),
      IsOpen U ∧ x ∈ U ∧ 𝒞 ⊆ ℱ ∧ 𝒞.Countable ∧ U ⊆ ⋃₀ 𝒞 := by
    intro x
    obtain ⟨U, hUo, hx, 𝒞, h𝒞, hct, hUs⟩ := h x
    exact ⟨U, 𝒞, hUo, hx, h𝒞, hct, hUs⟩
  choose U 𝒞 hUo hx hsub hct hUs using h'
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  refine ⟨⋃ i ∈ t, 𝒞 i, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨i, hi, hVi⟩ := mem_iUnion₂.1 hV
    exact hsub i hVi
  · exact (t.finite_toSet.countable).biUnion fun i _ => hct i
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (hUs i hxi)
    exact mem_sUnion.2 ⟨V, mem_iUnion₂.2 ⟨i, hi, hV⟩, hxV⟩

/-! Option 4: uniform convergence to `0` passes from local opens to compact `X`. -/

lemma tendstoUniformly_of_local {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ℕ → X → ℝ)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      TendstoUniformlyOn f (fun _ => (0 : ℝ)) atTop U) :
    TendstoUniformly f (fun _ => (0 : ℝ)) atTop := by
  choose U hUo hx hT using h
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover U hUo fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have loc : ∀ i ∈ t, ∀ᶠ n in atTop, ∀ x ∈ U i, dist (0 : ℝ) (f n x) < ε := by
    intro i _hi
    exact (Metric.tendstoUniformlyOn_iff.1 (hT i) ε hε)
  have : ∀ᶠ n in atTop, ∀ i ∈ t, ∀ x ∈ U i, dist (0 : ℝ) (f n x) < ε :=
    (Filter.eventually_all_finset t).2 loc
  filter_upwards [this] with n hn x
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact hn i hi x hxi

/-! Options 1 and 3 fail on `TwoPt`. -/

lemma local_path_two (x : TwoPt) :
    ∃ U : Set TwoPt, IsOpen U ∧ x ∈ U ∧ (IsPathConnected U ∨ U = ∅) :=
  ⟨{x}, isOpen_singleton_two x, rfl, Or.inl (isPathConnected_singleton (x := x))⟩

lemma local_close_two (x : TwoPt) :
    ∃ U : Set TwoPt, IsOpen U ∧ x ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, dist a b < 1 :=
  ⟨{x}, isOpen_singleton_two x, rfl, by
    intro a ha b hb
    rw [mem_singleton_iff] at ha hb
    subst ha; subst hb
    simp [dist_self]⟩

lemma not_pairwise_close_two : ¬ ∀ a b : TwoPt, dist a b < 1 := by
  intro h
  have := h .p .q
  rw [dist_p_q] at this
  norm_num at this

theorem main :
    (∀ {X : Type*} [TopologicalSpace X] [CompactSpace X],
      (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (U.Countable ∨ U.Finite)) →
        Countable X ∨ Finite X) ∧
    (∀ {X : Type*} [TopologicalSpace X] [CompactSpace X],
      (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Finite) → Finite X) ∧
    (∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] (ℱ : Set (Set X)),
      (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ 𝒞 : Set (Set X), 𝒞 ⊆ ℱ ∧ 𝒞.Countable ∧ U ⊆ ⋃₀ 𝒞) →
      ∃ 𝒞 : Set (Set X), 𝒞 ⊆ ℱ ∧ 𝒞.Countable ∧ (univ : Set X) ⊆ ⋃₀ 𝒞) ∧
    (∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : ℕ → X → ℝ),
      (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        TendstoUniformlyOn f (fun _ => (0 : ℝ)) atTop U) →
      TendstoUniformly f (fun _ => (0 : ℝ)) atTop) ∧
    CompactSpace TwoPt ∧
    dist TwoPt.p TwoPt.q = 1 ∧
    (∀ x : TwoPt, IsOpen ({x} : Set TwoPt) ∧ IsPathConnected ({x} : Set TwoPt) ∧
      ∀ a ∈ ({x} : Set TwoPt), ∀ b ∈ ({x} : Set TwoPt), dist a b < 1) ∧
    ¬ (PathConnectedSpace TwoPt ∨ IsEmpty TwoPt) ∧
    (¬ ∀ a b : TwoPt, dist a b < 1) ∧
    ¬ (∀ {X : Type} [TopologicalSpace X] [CompactSpace X],
      (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        (IsPathConnected U ∨ U = ∅)) →
      PathConnectedSpace X ∨ IsEmpty X) ∧
    ¬ (∀ {X : Type} [MetricSpace X] [CompactSpace X],
      (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, dist a b < 1) →
      ∀ a b : X, dist a b < 1) := by
  refine ⟨?opt0, ?opt0fin, ?opt2, ?opt4, inferInstance, dist_p_q, ?sing, ?npath,
    not_pairwise_close_two, ?fail1, ?fail3⟩
  · intro X _ _ h
    refine Or.inl (countable_of_local fun x => ?_)
    obtain ⟨U, hUo, hx, hP⟩ := h x
    exact ⟨U, hUo, hx, hP.elim id fun hF => hF.countable⟩
  · intro X _ _; exact finite_of_local
  · intro X _ _; exact countable_cover_of_local
  · intro X _ _; exact tendstoUniformly_of_local
  · intro x
    exact ⟨isOpen_singleton_two x, isPathConnected_singleton (x := x), by
      intro a ha b hb
      rw [mem_singleton_iff] at ha hb
      subst ha; subst hb
      simp [dist_self]⟩
  · exact fun h => h.elim not_pathConnected_two not_empty_two
  · intro h
    have := @h TwoPt _ _ local_path_two
    exact this.elim not_pathConnected_two not_empty_two
  · intro h
    exact not_pairwise_close_two (@h TwoPt _ _ local_close_two)

end Trial
