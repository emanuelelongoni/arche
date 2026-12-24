import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

open Set TopologicalSpace

namespace Arche.Lessons.Recognition.NonCut

variable {X : Type*} [TopologicalSpace X]

/-- A cut point of a connected space: the rest of the space is not connected. (The empty set counts
as connected here; this matters only for the space with one point.) -/
def CutPoint (x : X) : Prop := ¬ IsPreconnected ({x}ᶜ : Set X)

/-- The complement of `x` is the union of the disjoint nonempty open sets `U` and `V`. -/
structure Splits (x : X) (U V : Set X) : Prop where
  openLeft : IsOpen U
  openRight : IsOpen V
  left : U.Nonempty
  right : V.Nonempty
  disjoint : Disjoint U V
  compl : ({x}ᶜ : Set X) = U ∪ V

namespace Splits
variable {x : X} {U V : Set X}

lemma symm (h : Splits x U V) : Splits x V U :=
  ⟨h.openRight, h.openLeft, h.right, h.left, h.disjoint.symm, h.compl.trans (union_comm _ _)⟩

lemma mem_or (h : Splits x U V) {y : X} (hy : y ≠ x) : y ∈ U ∨ y ∈ V := by
  have : y ∈ ({x}ᶜ : Set X) := hy
  rwa [h.compl] at this

lemma notMem (h : Splits x U V) : x ∉ U := fun hx => by
  have : x ∈ ({x}ᶜ : Set X) := h.compl ▸ Or.inl hx
  exact this rfl

/-- The set `U ∪ {x}` is the complement of `V`. -/
lemma union_eq (h : Splits x U V) : U ∪ {x} = Vᶜ := by
  ext y
  constructor
  · rintro (hy | rfl)
    · exact h.disjoint.notMem_of_mem_left hy
    · exact h.symm.notMem
  · intro hy
    by_cases e : y = x
    · exact Or.inr e
    · exact Or.inl ((h.mem_or e).resolve_right hy)

lemma isClosed (h : Splits x U V) : IsClosed (U ∪ {x}) := by
  rw [h.union_eq]; exact h.openRight.isClosed_compl

/-- Step 1. The set `U ∪ {x}` is connected. -/
lemma isConnected [ConnectedSpace X] (h : Splits x U V) : IsConnected (U ∪ {x}) := by
  refine ⟨⟨x, Or.inr rfl⟩, ?_⟩
  -- if `x` lies in the closed part `S`, the other part is clopen in `X`, hence empty
  have key : ∀ S T : Set X, IsClosed S → IsClosed T → U ∪ {x} ⊆ S ∪ T →
      (U ∪ {x}) ∩ (S ∩ T) = ∅ → x ∈ S → U ∪ {x} ⊆ S := by
    intro S T hS hT cover meet xS
    have e : (U ∪ {x}) ∩ T = U \ S := by
      ext y
      constructor
      · rintro ⟨hy, yT⟩
        have yS : y ∉ S := fun yS => eq_empty_iff_forall_notMem.mp meet y ⟨hy, yS, yT⟩
        exact ⟨hy.resolve_right fun e => yS (by rwa [mem_singleton_iff.mp e]), yS⟩
      · rintro ⟨hy, yS⟩
        exact ⟨Or.inl hy, (cover (Or.inl hy)).resolve_left yS⟩
    have clopen : IsClopen ((U ∪ {x}) ∩ T) :=
      ⟨h.isClosed.inter hT, e ▸ h.openLeft.sdiff hS⟩
    rcases isClopen_iff.mp clopen with empty | all
    · intro y hy
      refine (cover hy).resolve_right fun yT => ?_
      exact eq_empty_iff_forall_notMem.mp empty y ⟨hy, yT⟩
    · have : x ∈ U \ S := by rw [← e, all]; trivial
      exact absurd xS this.2
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro S T hS hT cover meet
  rcases cover (Or.inr rfl : x ∈ U ∪ {x}) with xS | xT
  · exact Or.inl (key S T hS hT cover meet xS)
  · exact Or.inr (key T S hT hS (by rwa [union_comm T S]) (by rwa [inter_comm T S]) xT)

/-- A connected set that avoids `x` and meets `V` lies in `V`. -/
lemma subset_right (h : Splits x U V) {C : Set X} (hC : IsPreconnected C) (avoid : x ∉ C)
    {y : X} (hy : y ∈ C) (yV : y ∈ V) : C ⊆ V := by
  refine hC.subset_right_of_subset_union h.openLeft h.openRight h.disjoint ?_ ⟨y, hy, yV⟩
  intro z hz
  exact h.mem_or fun e => avoid (e ▸ hz)

/-- The comparison used in step 2: if `w` lies in `U`, and `V` and `V'` are the sides of `x` and `w`
with a common point, then the side `U'` of `w` lies in `U` together with `w`. -/
lemma nested [ConnectedSpace X] (h : Splits x U V) {w : X} {U' V' : Set X} (h' : Splits w U' V')
    (hw : w ∈ U) {y : X} (hy : y ∈ V ∪ {x}) (yV' : y ∈ V') : U' ∪ {w} ⊆ U := by
  have avoid : w ∉ V ∪ {x} := by rw [h.symm.union_eq]; exact not_not.mpr hw
  have inside := h'.subset_right h.symm.isConnected.isPreconnected avoid hy yV'
  rw [h'.union_eq]
  rw [h.symm.union_eq] at inside
  exact compl_subset_comm.mp inside

end Splits

/-- A cut point has a decomposition of its complement. -/
lemma CutPoint.splits [T1Space X] {x : X} (h : CutPoint x) : ∃ U V, Splits x U V := by
  simp only [CutPoint, IsPreconnected, not_forall] at h
  obtain ⟨u, v, hu, hv, cover, ⟨p, hp⟩, ⟨q, hq⟩, meet⟩ := h
  refine ⟨u ∩ {x}ᶜ, v ∩ {x}ᶜ, hu.inter isOpen_compl_singleton, hv.inter isOpen_compl_singleton,
    ⟨p, hp.2, hp.1⟩, ⟨q, hq.2, hq.1⟩, ?_, ?_⟩
  · exact disjoint_left.mpr fun y y₁ y₂ => meet ⟨y, y₁.2, y₁.1, y₂.1⟩
  · rw [← union_inter_distrib_right, inter_eq_right.mpr cover]

/-- Step 2. If all points of `U` are cut points, there are branches inside branches. -/
lemma branches [ConnectedSpace X] [T1Space X] {x : X} {U V : Set X} (h : Splits x U V)
    (cut : ∀ u ∈ U, CutPoint u) :
    ∃ W : X → Set X, ∀ u ∈ U, IsOpen (W u) ∧ (W u).Nonempty ∧ W u ⊆ U ∧ u ∉ W u ∧
      IsClosed (W u ∪ {u}) ∧ ∀ w ∈ W u, W w ∪ {w} ⊆ W u := by
  have pick : ∀ u ∈ U, ∃ A B, Splits u A B ∧ x ∈ B := by
    intro u hu
    obtain ⟨A, B, s⟩ := (cut u hu).splits
    rcases s.mem_or (fun e => h.notMem (e ▸ hu) : x ≠ u) with xA | xB
    · exact ⟨B, A, s.symm, xA⟩
    · exact ⟨A, B, s, xB⟩
  choose! W B split xB using pick
  have inside : ∀ u ∈ U, W u ⊆ U := fun u hu =>
    subset_union_left.trans (h.nested (split u hu) hu (Or.inr rfl) (xB u hu))
  refine ⟨W, fun u hu => ⟨(split u hu).openLeft, (split u hu).left, inside u hu,
    (split u hu).notMem, (split u hu).isClosed, fun w hw => ?_⟩⟩
  exact (split u hu).nested (split w (inside u hu hw)) hw (Or.inl (xB u hu))
    (xB w (inside u hu hw))

/-- Step 3. A branch contains a point that is not a cut point. -/
lemma Splits.exists_nonCut [CompactSpace X] [ConnectedSpace X] [MetrizableSpace X] {x : X}
    {U V : Set X} (h : Splits x U V) : ∃ u ∈ U, ¬ CutPoint u := by
  classical
  by_contra! cut
  obtain ⟨W, hW⟩ := branches h cut
  have sep : SeparableSpace X := by
    let := metrizableSpaceMetric X
    infer_instance
  let d := denseSeq X
  have meets : ∀ u ∈ U, ∃ i, d i ∈ W u := fun u hu =>
    (denseRange_denseSeq X).exists_mem_open (hW u hu).1 (hW u hu).2.1
  -- the next point is the first member of the dense sequence in the branch
  let next : U → U := fun u =>
    ⟨d (Nat.find (meets u u.2)), (hW u u.2).2.2.1 (Nat.find_spec (meets u u.2))⟩
  obtain ⟨u₁, hu₁⟩ := h.left
  let u : ℕ → U := fun n => next^[n] ⟨u₁, hu₁⟩
  have step (n : ℕ) : u (n + 1) = next (u n) := Function.iterate_succ_apply' _ _ _
  have mem (n : ℕ) : (u (n + 1) : X) ∈ W (u n) := by
    rw [step]; exact Nat.find_spec (meets (u n) (u n).2)
  let K : ℕ → Set X := fun n => W (u n) ∪ {(u n : X)}
  have Ksub (n : ℕ) : K (n + 1) ⊆ W (u n) := (hW _ (u n).2).2.2.2.2.2 _ (mem n)
  have Kclosed (n : ℕ) : IsClosed (K n) := (hW _ (u n).2).2.2.2.2.1
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n => (Ksub n).trans subset_union_left) (fun n => ⟨u n, Or.inr rfl⟩)
    (Kclosed 0).isCompact Kclosed
  have zW (n : ℕ) : z ∈ W (u n) := Ksub n (mem_iInter.mp hz (n + 1))
  have zU : z ∈ U := (hW _ (u 0).2).2.2.1 (zW 0)
  have sub (n : ℕ) : W z ⊆ W (u n) :=
    subset_union_left.trans ((hW _ (u n).2).2.2.2.2.2 z (zW n))
  obtain ⟨i, hi⟩ := meets z zU
  -- all later points are among the first members of the dense sequence
  have early (n : ℕ) : (u (n + 1) : X) ∈ d '' Iic i := by
    rw [step]
    exact ⟨_, Nat.find_min' (meets (u n) (u n).2) (sub n hi), rfl⟩
  -- but the points are all different
  have anti : Antitone fun n => W (u n) :=
    antitone_nat_of_succ_le fun n => subset_union_left.trans (Ksub n)
  have later {n m : ℕ} (l : n < m) : (u m : X) ≠ u n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt l
    intro e
    have inside : (u (n + k + 1) : X) ∈ W (u n) := anti (Nat.le_add_right n k) (mem (n + k))
    rw [e] at inside
    exact (hW _ (u n).2).2.2.2.1 inside
  have inj : Function.Injective fun n => (u (n + 1) : X) := by
    intro n m e
    rcases lt_trichotomy n m with l | l | l
    · exact absurd e.symm (later (by omega))
    · exact l
    · exact absurd e (later (by omega))
  exact infinite_of_injective_forall_mem inj early ((finite_Iic i).image d)

/-- top.characterisations.non-cut.proof. Both sides of a cut of a continuum are closed and connected
together with the cut point, and both contain points that do not cut. So a continuum with more than
one point has two points that are not cut points. -/
theorem nonCut {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    [MetrizableSpace X] :
    (∀ (x : X) (U V : Set X), IsOpen U → IsOpen V → U.Nonempty → V.Nonempty → Disjoint U V →
      ({x}ᶜ : Set X) = U ∪ V →
      ((IsClosed (U ∪ {x}) ∧ IsConnected (U ∪ {x})) ∧
        (IsClosed (V ∪ {x}) ∧ IsConnected (V ∪ {x}))) ∧
      (∃ u ∈ U, ¬ CutPoint u) ∧ ∃ v ∈ V, ¬ CutPoint v) ∧
    (Nontrivial X → ∃ p q : X, p ≠ q ∧ ¬ CutPoint p ∧ ¬ CutPoint q) := by
  refine ⟨fun x U V hU hV nU nV disj e => ?_, fun _ => ?_⟩
  · have s : Splits x U V := ⟨hU, hV, nU, nV, disj, e⟩
    exact ⟨⟨⟨s.isClosed, s.isConnected⟩, s.symm.isClosed, s.symm.isConnected⟩,
      s.exists_nonCut, s.symm.exists_nonCut⟩
  · by_cases h : ∃ x : X, CutPoint x
    · obtain ⟨x, hx⟩ := h
      obtain ⟨U, V, s⟩ := hx.splits
      obtain ⟨p, pU, hp⟩ := s.exists_nonCut
      obtain ⟨q, qV, hq⟩ := s.symm.exists_nonCut
      exact ⟨p, q, fun e => s.disjoint.notMem_of_mem_left pU (e ▸ qV), hp, hq⟩
    · push Not at h
      obtain ⟨p, q, ne⟩ := exists_pair_ne X
      exact ⟨p, q, ne, h p, h q⟩

end Arche.Lessons.Recognition.NonCut
