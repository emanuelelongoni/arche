import Mathlib.Topology.Separation.Hausdorff

/-! M067. Regularity and normality carry no singleton axiom.
An alarm covers an entire region, even if the region is a singleton. -/
namespace Arche.Separation

open Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X]

def Apart (A F : Set X) : Prop :=
  ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ A ⊆ V ∧ F ⊆ W ∧ Disjoint V W

def Protect (A : Set X) : Prop :=
  ∀ F : Set X, IsClosed F → Disjoint A F → Apart A F

def Shrink (A : Set X) : Prop :=
  ∀ O : Set X, IsOpen O → A ⊆ O →
    ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ closure V ∧ closure V ⊆ O

/-- Complement the closure to obtain the second open alarm. -/
theorem pay {A : Set X} (rule : Shrink A) : Protect A := by
  intro F hF avoid
  obtain ⟨V, hv, ha, sub, inside⟩ :=
    rule Fᶜ hF.isOpen_compl (fun _ hz => avoid.notMem_of_mem_left hz)
  exact ⟨V, (closure V)ᶜ, hv, isClosed_closure.isOpen_compl, ha,
    fun _ hz h => inside h hz, disjoint_left.mpr fun _ hz h => h (sub hz)⟩

/-- The closed container applies to either kind of customer. -/
theorem container {V W O : Set X} (hw : IsOpen W) (avoid : Disjoint V W) (out : Oᶜ ⊆ W) :
    closure V ⊆ Wᶜ ∧ Wᶜ ⊆ O := by
  refine ⟨closure_minimal (fun _ h => avoid.notMem_of_mem_left h) hw.isClosed_compl, ?_⟩
  exact fun _ h => Classical.byContradiction fun hz => h (out hz)

theorem recover {A : Set X} (sep : Protect A) : Shrink A := by
  intro O ho ha
  obtain ⟨V, W, hv, hw, av, out, avoid⟩ :=
    sep Oᶜ ho.isClosed_compl (disjoint_left.mpr fun _ h hc => hc (ha h))
  obtain ⟨left, right⟩ := container hw avoid out
  exact ⟨V, hv, av, subset_closure, left.trans right⟩

theorem regionCriterion (A : Set X) : Protect A ↔ Shrink A := ⟨recover, pay⟩

theorem pointCriterion (x : X) :
    (∀ F : Set X, IsClosed F → x ∉ F →
      ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ F ⊆ W ∧ Disjoint V W) ↔
    (∀ O : Set X, IsOpen O → x ∈ O →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ closure V ∧ closure V ⊆ O) := by
  simpa only [Protect, Apart, Shrink, disjoint_singleton_left, singleton_subset_iff] using
    regionCriterion ({x} : Set X)


/-- The order matters: a reading at x and silence at y. -/
def Detect (x y : X) : Prop := ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ y ∉ U

def OneWay (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → Detect x y ∨ Detect y x

def BothWays (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → Detect x y ∧ Detect y x

theorem silence (X : Type*) [TopologicalSpace X] [T2Space X] : BothWays X := by
  intro x y ne
  obtain ⟨U, V, hu, hv, hx, hy, d⟩ := t2_separation ne
  exact ⟨⟨U, hu, hx, d.notMem_of_mem_right hy⟩, ⟨V, hv, hy, d.notMem_of_mem_left hx⟩⟩

theorem forget (h : BothWays X) : OneWay X := fun x y ne => .inl (h x y ne).1

@[instance_reducible] def oneWay : TopologicalSpace Bool where
  IsOpen U := false ∈ U → true ∈ U
  isOpen_univ := fun _ => trivial
  isOpen_inter _ _ hu hv h := ⟨hu h.1, hv h.2⟩
  isOpen_sUnion _ ho := by
    rintro ⟨U, hu, h⟩
    exact ⟨U, hu, ho U hu h⟩

section
local instance : TopologicalSpace Bool := oneWay

theorem readings (U : Set Bool) : IsOpen U ↔ U = ∅ ∨ U = {true} ∨ U = univ := by
  change (false ∈ U → true ∈ U) ↔ _
  constructor
  · intro h
    by_cases hz : false ∈ U
    · exact .inr (.inr (Set.ext fun x => by cases x <;> simp [hz, h hz]))
    by_cases ho : true ∈ U
    · exact .inr (.inl (Set.ext fun x => by cases x <;> simp [hz, ho]))
    exact .inl (Set.ext fun x => by cases x <;> simp [hz, ho])
  · rintro (rfl | rfl | rfl) <;> simp

theorem twoReadings :
    (∀ U : Set Bool, IsOpen U ↔ U = ∅ ∨ U = {true} ∨ U = univ) ∧
    OneWay Bool ∧ ¬ BothWays Bool := by
  have one : Detect true false :=
    ⟨{true}, (readings _).mpr (.inr (.inl rfl)), rfl, by simp⟩
  refine ⟨readings, ?_, ?_⟩
  · intro x y h
    cases x <;> cases y
    · exact (h rfl).elim
    · exact .inr one
    · exact .inl one
    · exact (h rfl).elim
  · intro both
    obtain ⟨U, hu, hz, ho⟩ := (both false true (by decide)).1
    exact ho ((show false ∈ U → true ∈ U from hu) hz)

end

section
local instance : TopologicalSpace ℕ := .cofinite

theorem missOne {x y : ℕ} (h : x ≠ y) : Detect x y := by
  refine ⟨{y}ᶜ, ?_, h, fun hy => hy rfl⟩
  change ({y}ᶜ : Set ℕ).Nonempty → (({y}ᶜ : Set ℕ)ᶜ).Finite
  simp

theorem overlap {U V : Set ℕ} (hu : IsOpen U) (hv : IsOpen V)
    (u : U.Nonempty) (v : V.Nonempty) : ∃ n, n ∈ U ∧ n ∈ V := by
  have fu : Uᶜ.Finite := (show U.Nonempty → Uᶜ.Finite from hu) u
  have fv : Vᶜ.Finite := (show V.Nonempty → Vᶜ.Finite from hv) v
  obtain ⟨n, hn⟩ := (fu.union fv).exists_notMem
  exact ⟨n, Classical.byContradiction fun h => hn (.inl h),
    Classical.byContradiction fun h => hn (.inr h)⟩

theorem cofiniteFailure : BothWays ℕ ∧ ¬ T2Space ℕ := by
  refine ⟨fun _ _ h => ⟨missOne h, missOne h.symm⟩, ?_⟩
  intro t
  obtain ⟨U, V, hu, hv, hx, hy, d⟩ := t.t2 (show (0 : ℕ) ≠ 1 by decide)
  obtain ⟨_, hz, hw⟩ := overlap hu hv ⟨0, hx⟩ ⟨1, hy⟩
  exact d.notMem_of_mem_left hz hw

end

theorem closedPoint (h : BothWays X) (y : X) : IsClosed ({y} : Set X) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U, hu, here, miss⟩ := (h x y hx).1
  refine ⟨U, ?_, hu, here⟩
  rintro z hz (rfl : z = y)
  exact miss hz

theorem keep (h : BothWays X) [Finite X] (x : X) : IsOpen ({x} : Set X) := by
  have eq : (⋂ y : {y : X // y ≠ x}, ({y.val} : Set X)ᶜ) = {x} := by
    ext z
    constructor
    · intro hz
      exact Classical.byContradiction fun ne => mem_iInter.mp hz ⟨z, ne⟩ rfl
    · rintro (rfl : z = x)
      exact mem_iInter.mpr fun y => y.property.symm
  rw [← eq]
  exact isOpen_iInter_of_finite fun y => (closedPoint h y.val).isOpen_compl

theorem finiteRescue (h : BothWays X) [Finite X] : T2Space X :=
  ⟨fun {x y} ne => ⟨{x}, {y}, keep h x, keep h y, rfl, rfl,
    disjoint_singleton_left.mpr ne⟩⟩

theorem normalToRegular (h : BothWays X) (n : ∀ A : Set X, IsClosed A → Protect A) :
    ∀ x : X, Protect {x} := fun x => n _ (closedPoint h x)

theorem regularToT2 (h : BothWays X) (r : ∀ x : X, Protect {x}) : T2Space X := by
  constructor
  intro x y ne
  obtain ⟨V, W, hv, hw, hx, hy, d⟩ :=
    r x {y} (closedPoint h y) (disjoint_singleton_left.mpr ne)
  exact ⟨V, W, hv, hw, hx rfl, hy rfl, d⟩

variable {A K L : Set X}

/-- Keep the same rows for the two operations. -/
theorem combine {ι : Type*} (I : Finset ι) (U V : ι → Set X)
    (rows : ∀ i, IsOpen (U i) ∧ IsOpen (V i) ∧ A ⊆ U i ∧ Disjoint (U i) (V i))
    (cover : K ⊆ ⋃ i ∈ I, V i) :
    IsOpen (⋂ i ∈ I, U i) ∧ IsOpen (⋃ i ∈ I, V i) ∧
    A ⊆ ⋂ i ∈ I, U i ∧ K ⊆ ⋃ i ∈ I, V i ∧
    Disjoint (⋂ i ∈ I, U i) (⋃ i ∈ I, V i) := by
  refine ⟨isOpen_biInter_finset fun i _ => (rows i).1,
    isOpen_biUnion fun i _ => (rows i).2.1, ?_, cover, ?_⟩
  · exact fun _ ha => mem_iInter₂.mpr fun i _ => (rows i).2.2.1 ha
  · apply disjoint_left.mpr
    intro z hz h
    obtain ⟨i, hi, hit⟩ := mem_iUnion₂.mp h
    exact (rows i).2.2.2.notMem_of_mem_left (mem_iInter₂.mp hz i hi) hit

omit [TopologicalSpace X] in
theorem noRows {ι : Type*} (U V : ι → Set X) :
    (⋂ i ∈ (∅ : Finset ι), U i) = univ ∧ (⋃ i ∈ (∅ : Finset ι), V i) = ∅ := by
  simp

/-- Only the right column has to cover the compact set. -/
theorem cutDown (hc : IsCompact K)
    (pairs : ∀ y : K, ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ (y : X) ∈ V ∧ Disjoint U V) :
    Apart A K := by
  choose U V rows using pairs
  have cover : K ⊆ ⋃ y : K, V y :=
    fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, (rows ⟨z, hz⟩).2.2.2.1⟩
  obtain ⟨I, sub⟩ := hc.elim_finite_subcover V (fun y => (rows y).2.1) cover
  exact ⟨_, _, combine I U V (fun y =>
    ⟨(rows y).1, (rows y).2.1, (rows y).2.2.1, (rows y).2.2.2.2⟩) sub⟩

variable [T2Space X]

theorem pointCompact {x : X} (hc : IsCompact K) (out : x ∉ K) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ K ⊆ V ∧ Disjoint U V := by
  have alarms : Apart {x} K := by
    apply cutDown hc
    intro y
    have ne : x ≠ y.val := fun e => out (e.symm ▸ y.property)
    obtain ⟨U, V, hu, hv, hx, hy, d⟩ := t2_separation ne
    exact ⟨U, V, hu, hv, singleton_subset_iff.mpr hx, hy, d⟩
  simpa only [Apart, singleton_subset_iff] using alarms

theorem closedCompact (hc : IsCompact K) : IsClosed K := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U, V, hu, _, here, sub, d⟩ := pointCompact hc hx
  exact ⟨U, fun _ hz h => d.notMem_of_mem_left hz (sub h), hu, here⟩

theorem twoTeams (hc : IsCompact K) (hl : IsCompact L) (avoid : Disjoint K L) :
    Apart K L := by
  apply cutDown hl
  intro y
  obtain ⟨U, V, hu, hv, here, sub, d⟩ :=
    pointCompact hc (avoid.notMem_of_mem_right y.property)
  exact ⟨V, U, hv, hu, sub, here, d.symm⟩

theorem zones [CompactSpace X] (A : Set X) (h : IsClosed A) : Protect A ∧ Shrink A := by
  have sep : Protect A := fun _ hF d => twoTeams h.isCompact hF.isCompact d
  exact ⟨sep, (regionCriterion A).mp sep⟩

variable [WeaklyLocallyCompactSpace X]

/-- The extra closure compactness used for a single compact-open test. -/
theorem sensor {O : Set X} (ho : IsOpen O) {x : X} (hx : x ∈ O) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ closure V ∧
      IsCompact (closure V) ∧ closure V ⊆ O := by
  obtain ⟨C, hc, nh⟩ := exists_compact_mem_nhds x
  obtain ⟨N, sub, hn, here⟩ := mem_nhds_iff.mp nh
  have outside : x ∉ C \ O := fun h => h.2 hx
  obtain ⟨U, W, hu, hw, hxU, cover, d⟩ := pointCompact (hc.diff ho) outside
  have inC : closure (N ∩ U) ⊆ C :=
    closure_minimal (fun _ hz => sub hz.1) (closedCompact hc)
  have miss : closure (N ∩ U) ⊆ Wᶜ :=
    closure_minimal (fun _ hz => d.notMem_of_mem_left hz.2) hw.isClosed_compl
  refine ⟨N ∩ U, hn.inter hu, ⟨here, hxU⟩, subset_closure,
    hc.of_isClosed_subset isClosed_closure inC, ?_⟩
  exact fun _ hz => Classical.byContradiction fun h => miss hz (cover ⟨inC hz, h⟩)

theorem sensorProtection (x : X) : Protect {x} := by
  apply pay
  intro O ho hx
  obtain ⟨V, hv, here, sub, _, inside⟩ := sensor ho (hx rfl)
  exact ⟨V, hv, singleton_subset_iff.mpr here, sub, inside⟩

end Arche.Separation
