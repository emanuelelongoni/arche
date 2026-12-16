import Arche.Lessons.SineCurve

/-! M070. Connected neighbourhoods need not themselves be open.
The same reasoning applies to path components, with different input facts. -/

namespace Arche.Windows
open Set Filter Topology
universe u
variable {X : Type u} [TopologicalSpace X]

def Local (K : Set X → Prop) : Prop :=
  ∀ x : X, ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝 x, K V ∧ V ⊆ N

def OpenPieces (C : Set X → X → Set X) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ O : Set X, IsOpen O ∧ C U x = U ∩ O

/-- Move from the point naming a component to an arbitrary point of it. -/
theorem move (K : Set X → Prop) (C : Set X → X → Set X)
    (inside : ∀ U x, C U x ⊆ U)
    (same : ∀ {U x y}, y ∈ C U x → C U x = C U y)
    (largest : ∀ {V U : Set X} {x}, K V → x ∈ V → V ⊆ U → V ⊆ C U x)
    (h : Local K) : OpenPieces C := by
  intro U hu x _
  refine ⟨C U x, ?_, (inter_eq_self_of_subset_right (inside U x)).symm⟩
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨V, hv, hk, hsub⟩ := h y U (hu.mem_nhds (inside U x hy))
  have inPiece := largest hk (mem_of_mem_nhds hv) hsub
  rw [same hy]
  exact mem_of_superset hv inPiece

/-- Pay attention to which space the open set belongs to. -/
theorem enlarge (K : Set X → Prop) (C : Set X → X → Set X)
    (inside : ∀ U x, C U x ⊆ U)
    (through : ∀ {U x}, x ∈ U → x ∈ C U x)
    (good : ∀ {U x}, x ∈ U → K (C U x)) (h : OpenPieces C) :
    ∀ x : X, ∀ N ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ K V ∧ V ⊆ N := by
  intro x N hn
  obtain ⟨U, hun, hu, hx⟩ := mem_nhds_iff.mp hn
  obtain ⟨O, ho, he⟩ := h U hu x hx
  refine ⟨C U x, ?_, through hx, good hx, (inside U x).trans hun⟩
  exact he.symm ▸ hu.inter ho

theorem basis (h : OpenPieces (connectedComponentIn (α := X))) :
    ∀ x : X, ∀ N ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsConnected V ∧ V ⊆ N :=
  enlarge IsConnected connectedComponentIn connectedComponentIn_subset
    mem_connectedComponentIn (fun hx => isConnected_connectedComponentIn_iff.mpr hx) h

theorem criterion : Local (IsConnected (α := X)) ↔ OpenPieces (connectedComponentIn (α := X)) := by
  constructor
  · exact move IsConnected connectedComponentIn connectedComponentIn_subset
      connectedComponentIn_eq (fun h => h.isPreconnected.subset_connectedComponentIn)
  · intro h x N hn
    obtain ⟨V, ho, hx, hc, hv⟩ := basis h x N hn
    exact ⟨V, ho.mem_nhds hx, hc, hv⟩

theorem whole (h : Local (IsConnected (α := X))) (x : X) :
    IsOpen (connectedComponentIn univ x) := by
  obtain ⟨O, ho, he⟩ := criterion.mp h univ isOpen_univ x (mem_univ _)
  rw [he]
  exact isOpen_univ.inter ho

theorem pathBasis (h : OpenPieces (pathComponentIn (X := X))) :
    ∀ x : X, ∀ N ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsPathConnected V ∧ V ⊆ N :=
  enlarge IsPathConnected pathComponentIn (fun _ _ => pathComponentIn_subset)
    mem_pathComponentIn_self isPathConnected_pathComponentIn h

theorem pathTest : Local (IsPathConnected (X := X)) ↔ OpenPieces (pathComponentIn (X := X)) := by
  constructor
  · exact move IsPathConnected pathComponentIn (fun _ _ => pathComponentIn_subset)
      (fun hy => (pathComponentIn_congr hy).symm) (fun h => h.subset_pathComponentIn)
  · intro h x N hn
    obtain ⟨V, ho, hx, hc, hv⟩ := pathBasis h x N hn
    exact ⟨V, ho.mem_nhds hx, hc, hv⟩

/-- Apply the M061 two-colour argument to the subspace. -/
theorem byPaths {V : Set X} (h : IsPathConnected V) : IsConnected V := by
  refine ⟨h.nonempty, isPreconnected_iff_preconnectedSpace.mpr ⟨SineCurve.byPaths ?_⟩⟩
  intro x y
  exact (h.joinedIn _ x.property _ y.property).joined_subtype

theorem forget (h : Local (IsPathConnected (X := X))) : Local (IsConnected (α := X)) := by
  intro x N hn
  obtain ⟨V, ho, hx, hp, hv⟩ := pathBasis (pathTest.mp h) x N hn
  exact ⟨V, ho.mem_nhds hx, byPaths hp, hv⟩

/-- Cut a connected component by one path component and its relative complement. -/
theorem agree (h : Local (IsPathConnected (X := X))) :
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, pathComponentIn U x = connectedComponentIn U x := by
  intro U hu x hx
  have openPiece (y : X) (hy : y ∈ U) : IsOpen (pathComponentIn U y) := by
    obtain ⟨O, ho, he⟩ := pathTest.mp h U hu y hy
    rw [he]
    exact hu.inter ho
  have through := mem_pathComponentIn_self hx
  refine Subset.antisymm
    ((byPaths (isPathConnected_pathComponentIn hx)).isPreconnected.subset_connectedComponentIn
      through pathComponentIn_subset) ?_
  have others : IsOpen (U \ pathComponentIn U x) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    refine mem_of_superset ((openPiece y hy.1).mem_nhds (mem_pathComponentIn_self hy.1)) ?_
    intro z hz
    refine ⟨pathComponentIn_subset hz, fun hz' => hy.2 ?_⟩
    rw [← pathComponentIn_congr hz', pathComponentIn_congr hz]
    exact mem_pathComponentIn_self hy.1
  apply isPreconnected_connectedComponentIn.subset_left_of_subset_union (openPiece x hx)
    others (disjoint_left.mpr fun _ hp ho => ho.2 hp) _ ⟨x, mem_connectedComponentIn hx, through⟩
  intro y hy
  by_cases hp : y ∈ pathComponentIn U x
  · exact Or.inl hp
  · exact Or.inr ⟨connectedComponentIn_subset U x hy, hp⟩

theorem book (h : Local (IsPathConnected (X := X))) (x : X) :
    pathComponent x = connectedComponent x := by
  simpa only [pathComponentIn_univ, connectedComponentIn_univ] using
    agree h univ isOpen_univ x (mem_univ _)

theorem journeys (h : Local (IsPathConnected (X := X))) (hc : IsPreconnected (univ : Set X))
    (x y : X) : Joined x y := by
  change y ∈ pathComponent x
  rw [book h, ← connectedComponentIn_univ, hc.connectedComponentIn (mem_univ x)]
  exact mem_univ _

inductive Lamp
  | hub
  | limit
  | dot (n : ℕ)

open Lamp

/-- Two rules for a set of lights to be open. -/
instance board : TopologicalSpace Lamp where
  IsOpen U := (hub ∈ U → ∀ x, x ∈ U) ∧ (limit ∈ U → ∃ k, ∀ n ≥ k, dot n ∈ U)
  isOpen_univ := ⟨fun _ _ => trivial, fun _ => ⟨0, fun _ _ => trivial⟩⟩
  isOpen_inter := by
    intro U V hu hv
    refine ⟨fun h x => ⟨hu.1 h.1 x, hv.1 h.2 x⟩, fun h => ?_⟩
    obtain ⟨i, hi⟩ := hu.2 h.1
    obtain ⟨j, hj⟩ := hv.2 h.2
    exact ⟨max i j, fun n hn =>
      ⟨hi n (le_trans (le_max_left _ _) hn), hj n (le_trans (le_max_right _ _) hn)⟩⟩
  isOpen_sUnion := by
    intro F h
    constructor
    · rintro ⟨U, hu, hx⟩ y
      exact ⟨U, hu, (h U hu).1 hx y⟩
    · rintro ⟨U, hu, hx⟩
      obtain ⟨i, hi⟩ := (h U hu).2 hx
      exact ⟨i, fun n hn => ⟨U, hu, hi n hn⟩⟩

def panel : Set Lamp := {hub}ᶜ
def pair : Set Lamp := {dot 0, dot 1}

theorem connected : IsPreconnected (univ : Set Lamp) := by
  rintro U V hu hv cover ⟨x, _, hx⟩ ⟨y, _, hy⟩
  rcases cover (mem_univ hub) with h | h
  · exact ⟨y, trivial, hu.1 h y, hy⟩
  · exact ⟨x, trivial, hx, hv.1 h x⟩

theorem window : IsOpen panel :=
  ⟨fun h => False.elim (h rfl), fun _ => ⟨0, fun n _ => by simp [panel]⟩⟩

theorem split (n : ℕ) : IsOpen ({dot n} : Set Lamp) ∧ IsOpen (panel \ {dot n}) := by
  refine ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, fun h => False.elim (h.1 rfl),
    fun _ => ⟨n+1, fun m hm => ?_⟩⟩
  have h : m ≠ n := by omega
  simp [panel, h]

theorem single (x : Lamp) (hx : x ∈ panel) : connectedComponentIn panel x = {x} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_connectedComponentIn hx))
  have side (n : ℕ) (y : Lamp) (hy : y ∈ connectedComponentIn panel x) (hey : y = dot n) :
      connectedComponentIn panel x ⊆ {dot n} := by
    apply isPreconnected_connectedComponentIn.subset_left_of_subset_union (split n).1 (split n).2
      (disjoint_left.mpr fun _ hp ho => ho.2 hp) _ ⟨y, hy, hey⟩
    intro z hz
    by_cases h : z ∈ ({dot n} : Set Lamp)
    · exact Or.inl h
    · exact Or.inr ⟨connectedComponentIn_subset _ _ hz, h⟩
  cases x with
  | hub => exact False.elim (hx rfl)
  | dot n => exact side n _ (mem_connectedComponentIn hx) rfl
  | limit =>
    intro y hy
    cases y with
    | hub => exact False.elim ((connectedComponentIn_subset _ _ hy) rfl)
    | limit => exact rfl
    | dot n =>
      have bad : limit = dot n := side n _ hy rfl (mem_connectedComponentIn hx)
      cases bad

theorem globalFailure :
    IsPreconnected (univ : Set Lamp) ∧ (∀ x : Lamp, connectedComponentIn univ x = univ) ∧
    (∀ x : Lamp, IsOpen (connectedComponentIn univ x)) ∧ IsOpen panel ∧
    (∀ x ∈ panel, connectedComponentIn panel x = {x}) ∧
    (∀ n, ∃ O, IsOpen O ∧ connectedComponentIn panel (dot n) = panel ∩ O) ∧
    (∀ O : Set Lamp, IsOpen O → limit ∈ panel ∩ O → ∃ k, ∀ n ≥ k, dot n ∈ panel ∩ O) ∧
    (¬ ∃ O : Set Lamp, IsOpen O ∧ connectedComponentIn panel limit = panel ∩ O) ∧
    ¬ Local (IsConnected (α := Lamp)) := by
  have only (x : Lamp) := connected.connectedComponentIn (mem_univ x)
  have tail (O : Set Lamp) (ho : IsOpen O) (h : limit ∈ panel ∩ O) :
      ∃ k, ∀ n ≥ k, dot n ∈ panel ∩ O := by
    obtain ⟨i, hi⟩ := ho.2 h.2
    exact ⟨i, fun n hn => ⟨by simp [panel], hi n hn⟩⟩
  have member : limit ∈ panel := by simp [panel]
  have missed : ¬ ∃ O : Set Lamp, IsOpen O ∧ connectedComponentIn panel limit = panel ∩ O := by
    rintro ⟨O, ho, he⟩
    rw [single limit member] at he
    obtain ⟨k, hk⟩ := tail O ho (he ▸ mem_singleton limit)
    have bad : dot k ∈ ({limit} : Set Lamp) := he.symm ▸ hk k le_rfl
    cases bad
  refine ⟨connected, only, fun x => by rw [only]; exact isOpen_univ, window, single,
    fun n => ⟨{dot n}, (split n).1, ?_⟩, tail, missed, fun h => ?_⟩
  · rw [single _ (by simp [panel])]
    exact (inter_eq_self_of_subset_right (singleton_subset_iff.mpr (by simp [panel]))).symm
  · exact missed (criterion.mp h panel window limit member)

theorem pairFailure :
    Local (IsConnected (α := ↥pair)) ∧ ¬ IsPreconnected (univ : Set ↥pair) := by
  have light (i : ℕ) : IsOpen {x : ↥pair | x.val = dot i} :=
    (split i).1.preimage continuous_subtypeVal
  have cases' (x : ↥pair) : x.val = dot 0 ∨ x.val = dot 1 := x.property
  constructor
  · intro x N hn
    obtain ⟨i, hi⟩ : ∃ i, x.val = dot i := (cases' x).elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
    have e : {x} = {y : ↥pair | y.val = dot i} := by
      ext y
      exact ⟨fun h => (congrArg Subtype.val (show y = x from h)).trans hi,
        fun h => Subtype.ext ((show y.val = dot i from h).trans hi.symm)⟩
    have ho : IsOpen ({x} : Set ↥pair) := e.symm ▸ light i
    exact ⟨{x}, ho.mem_nhds rfl, isConnected_singleton, singleton_subset_iff.mpr (mem_of_mem_nhds hn)⟩
  · intro h
    obtain ⟨z, _, h₀, h₁⟩ := h _ _ (light 0) (light 1) (fun x _ => cases' x)
      ⟨⟨dot 0, by simp [pair]⟩, trivial, rfl⟩ ⟨⟨dot 1, by simp [pair]⟩, trivial, rfl⟩
    have bad : dot 0 = dot 1 := (show z.val = dot 0 from h₀).symm.trans h₁
    cases bad


/-- Public solutions collect all parts of each intact task. -/
theorem windowAnswer :
    (Local (IsConnected (α := X)) ↔ OpenPieces (connectedComponentIn (α := X))) ∧
    (Local (IsConnected (α := X)) → ∀ x : X, ∀ N ∈ 𝓝 x,
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsConnected V ∧ V ⊆ N) ∧
    (Local (IsConnected (α := X)) → ∀ x : X, IsOpen (connectedComponentIn univ x)) :=
  ⟨criterion, fun h => basis (criterion.mp h), whole⟩

theorem pathsAnswer :
    (Local (IsPathConnected (X := X)) ↔ OpenPieces (pathComponentIn (X := X))) ∧
    (Local (IsPathConnected (X := X)) →
      (∀ x : X, ∀ N ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsPathConnected V ∧ V ⊆ N) ∧
      Local (IsConnected (α := X)) ∧
      (∀ U : Set X, IsOpen U → ∀ x ∈ U, pathComponentIn U x = connectedComponentIn U x) ∧
      (∀ x : X, pathComponent x = connectedComponent x) ∧
      (IsPreconnected (univ : Set X) → ∀ x y : X, Joined x y)) :=
  ⟨pathTest, fun h => ⟨pathBasis (pathTest.mp h), forget h, agree h, book h, journeys h⟩⟩

theorem valid (U : Set Lamp) :
    IsOpen U ↔ (hub ∈ U → ∀ x, x ∈ U) ∧ (limit ∈ U → ∃ k, ∀ n ≥ k, dot n ∈ U) :=
  Iff.rfl

theorem switchAnswer :
    (∀ U : Set Lamp, IsOpen U ↔
      (hub ∈ U → ∀ x, x ∈ U) ∧ (limit ∈ U → ∃ k, ∀ n ≥ k, dot n ∈ U)) ∧
    (IsPreconnected (univ : Set Lamp) ∧ (∀ x : Lamp, connectedComponentIn univ x = univ) ∧
      (∀ x : Lamp, IsOpen (connectedComponentIn univ x)) ∧ IsOpen panel ∧
      (∀ x ∈ panel, connectedComponentIn panel x = {x}) ∧
      (∀ n, ∃ O, IsOpen O ∧ connectedComponentIn panel (dot n) = panel ∩ O) ∧
      (∀ O : Set Lamp, IsOpen O → limit ∈ panel ∩ O → ∃ k, ∀ n ≥ k, dot n ∈ panel ∩ O) ∧
      (¬ ∃ O : Set Lamp, IsOpen O ∧ connectedComponentIn panel limit = panel ∩ O) ∧
      ¬ Local (IsConnected (α := Lamp))) ∧
    (Local (IsConnected (α := ↥pair)) ∧ ¬ IsPreconnected (univ : Set ↥pair)) ∧
    (∀ x : ↥pair, IsOpen (connectedComponentIn univ x)) :=
  ⟨valid, globalFailure, pairFailure, whole pairFailure.1⟩

end Arche.Windows
