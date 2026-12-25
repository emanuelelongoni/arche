import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.TwoPointMaps

/-!
Certificate for the claim `m2` of `dev.top.sierpinski.restore.two-point-maps`, stated in "The list that
was lost". The first part of the file defines the spaces `S` and `R` with the points 0 and 1, which
the other claims and the drills use.
-/

/-! ### Two points, one of them open -/

theorem sets_iff (i : Fin 2) (U : Set (Fin 2)) :
    (U = ∅ ∨ U = {i} ∨ U = univ) ↔ ∀ j ∈ U, i ∈ U := by
  constructor
  · rintro (rfl | rfl | rfl) j h
    · exact h.elim
    · rfl
    · trivial
  · intro h
    rcases U.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · exact .inl rfl
    have hi := h k hk
    by_cases hj : ∃ j ∈ U, j ≠ i
    · obtain ⟨j, hj, ne⟩ := hj
      refine .inr (.inr (eq_univ_of_forall fun l => ?_))
      obtain rfl | rfl : l = i ∨ l = j := by omega
      · exact hi
      · exact hj
    · push Not at hj
      exact .inr (.inl (Subset.antisymm hj (singleton_subset_iff.2 hi)))

/-- The points 0 and 1 with the open sets `∅`, `{i}` and the whole. -/
@[instance_reducible]
def onePoint (i : Fin 2) : TopologicalSpace (Fin 2) where
  IsOpen U := U = ∅ ∨ U = {i} ∨ U = univ
  isOpen_univ := .inr (.inr rfl)
  isOpen_inter U V hU hV := by
    rw [sets_iff] at *
    exact fun j h => ⟨hU j h.1, hV j h.2⟩
  isOpen_sUnion F hF := by
    rw [sets_iff]
    rintro j ⟨U, hU, h⟩
    exact ⟨U, hU, (sets_iff i U).1 (hF U hU) j h⟩

/-- The space `S`: the points 0 and 1 with the open sets `∅`, `{1}` and the whole. -/
abbrev S : TopologicalSpace (Fin 2) := onePoint 1

/-- The space `R`: the points 0 and 1 with the open sets `∅`, `{0}` and the whole. -/
abbrev R : TopologicalSpace (Fin 2) := onePoint 0

theorem open_S (U : Set (Fin 2)) : IsOpen[S] U ↔ U = ∅ ∨ U = {1} ∨ U = univ := Iff.rfl

theorem open_R (U : Set (Fin 2)) : IsOpen[R] U ↔ U = ∅ ∨ U = {0} ∨ U = univ := Iff.rfl

section Maps
variable {X : Type*}

/-- Three sets have to be open: the empty set, the whole, and the set where the value is `i`. -/
theorem continuous_onePoint [t : TopologicalSpace X] (i : Fin 2) (f : X → Fin 2) :
    Continuous[t, onePoint i] f ↔ IsOpen {x | f x = i} := by
  constructor
  · exact fun h => (@continuous_def _ _ t (onePoint i) f).1 h {i} (.inr (.inl rfl))
  · refine fun h => (@continuous_def _ _ t (onePoint i) f).2 ?_
    rintro V (rfl | rfl | rfl)
    · exact isOpen_empty
    · exact h
    · exact isOpen_univ

theorem continuous_S [t : TopologicalSpace X] (f : X → Fin 2) :
    Continuous[t, S] f ↔ IsOpen {x | f x = 1} := continuous_onePoint 1 f

theorem continuous_R [t : TopologicalSpace X] (f : X → Fin 2) :
    Continuous[t, R] f ↔ IsOpen {x | f x = 0} := continuous_onePoint 0 f

open scoped Classical in
/-- The map that is 1 on `U` and 0 elsewhere. -/
noncomputable def mark (U : Set X) (x : X) : Fin 2 := if x ∈ U then 1 else 0

theorem mark_one (U : Set X) (x : X) : mark U x = 1 ↔ x ∈ U := by
  by_cases h : x ∈ U <;> simp [mark, h]

theorem mark_zero (U : Set X) (x : X) : mark U x = 0 ↔ x ∉ U := by
  by_cases h : x ∈ U <;> simp [mark, h]

theorem ones_mark (U : Set X) : {x | mark U x = 1} = U := ext (mark_one U)

/-- A map to 0 and 1 is known if one knows where it is 1. -/
theorem ext_ones {f g : X → Fin 2} (h : ∀ x, f x = 1 ↔ g x = 1) : f = g := by
  funext x
  have := h x
  omega

theorem ones_inj {f g : X → Fin 2} (h : {x | f x = 1} = {x | g x = 1}) : f = g :=
  ext_ones (Set.ext_iff.1 h)

theorem mark_ones (f : X → Fin 2) : mark {x | f x = 1} = f := ext_ones (mark_one _)

theorem continuous_mark [t : TopologicalSpace X] (U : Set X) :
    Continuous[t, S] (mark U) ↔ IsOpen U := by rw [continuous_S, ones_mark]

/-- Two topologies with the same continuous maps to `S` are equal. -/
theorem same_maps {t s : TopologicalSpace X}
    (h : ∀ f : X → Fin 2, Continuous[t, S] f ↔ Continuous[s, S] f) : t = s :=
  TopologicalSpace.ext_iff.2 fun U => by
    rw [← @continuous_mark X t, ← @continuous_mark X s, h]

end Maps

/-! ### The list with three points -/

/-- The three points. -/
inductive Three : Type
  | a | b | c
  deriving DecidableEq, Fintype

open Three

/-- The map with the values `i`, `j`, `k` at `a`, `b`, `c`. -/
def row (i j k : Fin 2) : Three → Fin 2
  | a => i
  | b => j
  | c => k

theorem lost_iff (U : Set Three) :
    (U = ∅ ∨ U = {b} ∨ U = {a, b} ∨ U = {b, c} ∨ U = univ) ↔ ∀ x ∈ U, b ∈ U := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) x h <;> simp at h ⊢
  · intro h
    by_cases hb : b ∈ U
    · by_cases ha : a ∈ U <;> by_cases hc : c ∈ U
      · exact .inr (.inr (.inr (.inr (ext fun x => by cases x <;> simp [ha, hb, hc]))))
      · exact .inr (.inr (.inl (ext fun x => by cases x <;> simp [ha, hb, hc])))
      · exact .inr (.inr (.inr (.inl (ext fun x => by cases x <;> simp [ha, hb, hc]))))
      · exact .inr (.inl (ext fun x => by cases x <;> simp [ha, hb, hc]))
    · exact .inl (eq_empty_of_forall_notMem fun x hx => hb (h x hx))

/-- The sets `∅`, `{b}`, `{a, b}`, `{b, c}` and the whole are the open sets of a topology. -/
@[instance_reducible]
def lost : TopologicalSpace Three where
  IsOpen U := U = ∅ ∨ U = {b} ∨ U = {a, b} ∨ U = {b, c} ∨ U = univ
  isOpen_univ := .inr (.inr (.inr (.inr rfl)))
  isOpen_inter U V hU hV := by
    rw [lost_iff] at *
    exact fun x h => ⟨hU x h.1, hV x h.2⟩
  isOpen_sUnion F hF := by
    rw [lost_iff]
    rintro x ⟨U, hU, h⟩
    exact ⟨U, hU, (lost_iff U).1 (hF U hU) x h⟩

/-- The list that was found. -/
def rows : Set (Three → Fin 2) := {row 0 0 0, row 0 1 0, row 1 1 0, row 0 1 1, row 1 1 1}

theorem continuous_lost (f : Three → Fin 2) : Continuous[lost, S] f ↔ f ∈ rows := by
  rw [@continuous_S _ lost]
  refine (lost_iff _).trans ?_
  simp only [mem_ofPred_eq, rows, mem_insert_iff, mem_singleton_iff]
  revert f
  decide

/-! ### Which lists are lists of a space? -/

/-- `m` is in each place the largest value of the maps in `A`. For no maps at all this is 0. -/
def IsMax {X : Type*} (A : Set (X → Fin 2)) (m : X → Fin 2) : Prop :=
  ∀ x, IsLUB ((fun f => f x) '' A) (m x)

theorem isMax_iff {X : Type*} (A : Set (X → Fin 2)) (m : X → Fin 2) :
    IsMax A m ↔ m = mark {x | ∃ f ∈ A, f x = 1} := by
  have key : IsMax A (mark {x | ∃ f ∈ A, f x = 1}) := by
    refine fun x => ⟨?_, fun u hu => ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      have : f x = 1 → mark {x | ∃ f ∈ A, f x = 1} x = 1 := fun h => (mark_one _ x).2 ⟨f, hf, h⟩
      change f x ≤ _
      omega
    · by_cases h : ∃ f ∈ A, f x = 1
      · rw [(mark_one _ x).2 h]
        obtain ⟨f, hf, h⟩ := h
        exact h ▸ hu ⟨f, hf, rfl⟩
      · rw [(mark_zero _ x).2 h]
        exact Fin.zero_le u
  exact ⟨fun h => funext fun x => (h x).unique (key x), fun h => h ▸ key⟩

/-- `L` contains the two constant maps, with any of its members their largest values, and with any two
their smallest values. -/
def IsList {X : Type*} (L : Set (X → Fin 2)) : Prop :=
  (fun _ => 0) ∈ L ∧ (fun _ => 1) ∈ L ∧ (∀ A ⊆ L, ∀ m, IsMax A m → m ∈ L) ∧
    ∀ f ∈ L, ∀ g ∈ L, (fun x => min (f x) (g x)) ∈ L

theorem min_mark {X : Type*} (U V : Set X) :
    (fun x => min (mark U x) (mark V x)) = mark (U ∩ V) := by
  funext x
  by_cases h : x ∈ U <;> by_cases k : x ∈ V <;> simp [mark, h, k]

theorem isList_maps {X : Type*} (t : TopologicalSpace X) :
    IsList {f : X → Fin 2 | Continuous[t, S] f} := by
  refine ⟨(continuous_S _).2 (by simp), (continuous_S _).2 (by simp), fun A hA m hm => ?_,
    fun f hf g hg => ?_⟩
  · rw [(isMax_iff A m).1 hm]
    refine (continuous_mark _).2 ?_
    have : {x | ∃ f ∈ A, f x = 1} = ⋃ f ∈ A, {x | f x = 1} := by ext; simp
    rw [this]
    exact isOpen_biUnion fun f hf => (continuous_S f).1 (hA hf)
  · rw [← mark_ones f, ← mark_ones g, min_mark]
    exact (continuous_mark _).2 (((continuous_S f).1 hf).inter ((continuous_S g).1 hg))

/-- The topology of a list: a set is open if its map is in the list. -/
@[instance_reducible]
def ofList {X : Type*} (L : Set (X → Fin 2)) (h : IsList L) : TopologicalSpace X where
  IsOpen U := mark U ∈ L
  isOpen_univ := by
    have : mark (univ : Set X) = fun _ => 1 := funext fun x => (mark_one _ x).2 trivial
    rw [this]
    exact h.2.1
  isOpen_inter U V hU hV := min_mark U V ▸ h.2.2.2 _ hU _ hV
  isOpen_sUnion F hF := by
    refine h.2.2.1 (mark '' F) (by rintro _ ⟨U, hU, rfl⟩; exact hF U hU) _ ((isMax_iff _ _).2 ?_)
    congr 1
    ext x
    simp [mark_one]

theorem maps_ofList {X : Type*} (L : Set (X → Fin 2)) (h : IsList L) :
    {f : X → Fin 2 | Continuous[ofList L h, S] f} = L := by
  ext f
  refine (@continuous_S X (ofList L h) f).trans ?_
  change mark {x | f x = 1} ∈ L ↔ _
  rw [mark_ones]

theorem Claim2.certificate :
    -- the space with three points
    ((∀ x : Three, x = a ∨ x = b ∨ x = c) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
    (∀ U : Set Three, IsOpen[lost] U ↔
      U = ∅ ∨ U = {b} ∨ U = {a, b} ∨ U = {b, c} ∨ U = {a, b, c}) ∧
    (∀ f : Three → Fin 2, Continuous[lost, S] f ↔
      f = row 0 0 0 ∨ f = row 0 1 0 ∨ f = row 1 1 0 ∨ f = row 0 1 1 ∨ f = row 1 1 1) ∧
    -- which lists are the list of a space, and of which one
    (∀ (X : Type*) (L : Set (X → Fin 2)),
      ((∃ t : TopologicalSpace X, {f | Continuous[t, S] f} = L) ↔
        (fun _ => 0) ∈ L ∧ (fun _ => 1) ∈ L ∧ (∀ A ⊆ L, ∀ m, IsMax A m → m ∈ L) ∧
          ∀ f ∈ L, ∀ g ∈ L, (fun x => min (f x) (g x)) ∈ L) ∧
      ∀ t s : TopologicalSpace X, {f | Continuous[t, S] f} = L → {f | Continuous[s, S] f} = L →
        t = s) ∧
    -- every family of maps has a pointwise maximum, and the empty one gives 0
    (∀ (X : Type*) (A : Set (X → Fin 2)), ∃! m, IsMax A m) ∧
    (∀ (X : Type*) (m : X → Fin 2), IsMax ∅ m ↔ m = fun _ => 0) := by
  have hu : (univ : Set Three) = {a, b, c} := ext fun x => by cases x <;> simp
  refine ⟨by decide, fun U => hu ▸ Iff.rfl, continuous_lost, fun X L => ⟨⟨?_, fun h =>
    ⟨ofList L h, maps_ofList L h⟩⟩, fun t s ht hs => same_maps fun f => ?_⟩,
    fun X A => ⟨_, (isMax_iff A _).2 rfl, fun m => (isMax_iff A m).1⟩, fun X m => ?_⟩
  · rintro ⟨t, rfl⟩
    exact isList_maps t
  · exact Set.ext_iff.1 (ht.trans hs.symm) f
  · have : mark {x : X | ∃ f ∈ (∅ : Set (X → Fin 2)), f x = 1} = fun _ => 0 :=
      funext fun x => (mark_zero _ x).2 (by simp)
    rw [isMax_iff, this]

end Arche.Developments.TwoPointMaps
