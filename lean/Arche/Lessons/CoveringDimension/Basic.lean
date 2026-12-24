import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Covering dimension: shared definitions

The definition `top.dimension.covering`. The integer `n ≥ -1` of the prose is encoded by the
natural number `m = n + 1`: `dim X ≤ n` is `CovLE X (n + 1)`, and `dim X = -1` is `CovLE X 0`.
So `dim X = n` for `n ≥ 0` is `CovLE X (n + 1) ∧ ¬ CovLE X n`.
-/

namespace Arche.Lessons.CoveringDimension.Basic
open Set

variable {X Y ι κ : Type*}

/-- The list `V` has order at most `m`: every point is in at most `m` of the sets, counted by
their index. -/
def OrdLE (m : ℕ) (V : ι → Set X) : Prop := ∀ x, {i | x ∈ V i}.encard ≤ m

/-- `V` is a shrinking of `U`: an open covering with `V i ⊆ U i` for all `i`. -/
structure IsShrinking [TopologicalSpace X] (U V : ι → Set X) : Prop where
  isOpen : ∀ i, IsOpen (V i)
  cover : ∀ x, ∃ i, x ∈ V i
  sub : ∀ i, V i ⊆ U i

/-- Every finite open covering has a shrinking of order at most `m`. This is `dim X ≤ m - 1`. -/
def CovLE (X : Type*) [TopologicalSpace X] (m : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ V : Fin k → Set X, IsShrinking U V ∧ OrdLE m V

theorem OrdLE.mono_nat {m m' : ℕ} {V : ι → Set X} (h : OrdLE m V) (hm : m ≤ m') : OrdLE m' V :=
  fun x => (h x).trans (by exact_mod_cast hm)

theorem OrdLE.mono {m : ℕ} {V W : ι → Set X} (h : OrdLE m V) (hW : ∀ i, W i ⊆ V i) : OrdLE m W :=
  fun x =>
  (encard_le_encard (show {i | x ∈ W i} ⊆ {i | x ∈ V i} from fun i hi => hW i hi)).trans (h x)

theorem OrdLE.preimage {m : ℕ} {V : ι → Set X} (h : OrdLE m V) (f : Y → X) :
    OrdLE m fun i => f ⁻¹' V i := fun y => h (f y)

/-- Order at most `m` says that no `m + 1` indices have a common point. -/
theorem ordLE_iff_finset {m : ℕ} {V : ι → Set X} :
    OrdLE m V ↔ ∀ (J : Finset ι), J.card = m + 1 → ∀ x, ∃ i ∈ J, x ∉ V i := by
  constructor
  · intro h J hJ x
    by_contra! hx
    have h1 : (J : Set ι).encard ≤ m := (encard_le_encard fun i hi => hx i hi).trans (h x)
    rw [encard_coe_eq_coe_finsetCard, hJ] at h1
    have : m + 1 ≤ m := by exact_mod_cast h1
    omega
  · intro h x
    by_contra! hx
    have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ {i | x ∈ V i}.encard := by
      push_cast; exact Order.add_one_le_of_lt hx
    obtain ⟨t, ht, hc⟩ := exists_subset_encard_eq h1
    have hf : t.Finite := finite_of_encard_eq_coe hc
    obtain ⟨i, hi, hn⟩ := h hf.toFinset (by
      rw [hf.encard_eq_coe_toFinset_card] at hc; exact_mod_cast hc) x
    exact hn (ht (hf.mem_toFinset.1 hi))

/-- A list with at most `m` indices has order at most `m`. -/
theorem ordLE_of_card [Fintype ι] {m : ℕ} (h : Fintype.card ι ≤ m) (V : ι → Set X) :
    OrdLE m V := fun x => by
  refine (encard_le_encard (subset_univ _)).trans ?_
  rw [encard_univ, ENat.card_eq_coe_fintype_card]; exact_mod_cast h

/-- If each `V i` is covered by the `W j` with `r j = i`, the order does not grow. -/
theorem OrdLE.of_choice {m : ℕ} {W : κ → Set X} (h : OrdLE m W) {V : ι → Set X} (r : κ → ι)
    (hV : ∀ i, ∀ x ∈ V i, ∃ j, r j = i ∧ x ∈ W j) : OrdLE m V := fun x => by
  refine le_trans ?_ ((encard_image_le r {j | x ∈ W j}).trans (h x))
  refine encard_le_encard fun i hi => ?_
  obtain ⟨j, rfl, hj⟩ := hV i x hi
  exact ⟨j, hj, rfl⟩

section top
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The remark of the definition: an open covering `W` of order at most `m` (with any index
type) such that each `W j` lies in some `U i` gives a shrinking of `U` of order at most `m`. -/
theorem exists_shrinking_of_refinement {m : ℕ} {U : ι → Set X} {W : κ → Set X}
    (hW : ∀ j, IsOpen (W j)) (hc : ∀ x, ∃ j, x ∈ W j) (hr : ∀ j, ∃ i, W j ⊆ U i)
    (ho : OrdLE m W) : ∃ V : ι → Set X, IsShrinking U V ∧ OrdLE m V := by
  choose r hr using hr
  refine ⟨fun i => ⋃ (j) (_ : r j = i), W j, ⟨fun i => ?_, fun x => ?_, fun i => ?_⟩, ?_⟩
  · exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hW j
  · obtain ⟨j, hj⟩ := hc x
    exact ⟨r j, by simp only [mem_iUnion]; exact ⟨j, rfl, hj⟩⟩
  · simp only [iUnion_subset_iff]; rintro j rfl; exact hr j
  · refine ho.of_choice r fun i x hx => ?_
    simpa only [mem_iUnion, exists_prop] using hx

/-- The definition for coverings with any finite index type. -/
theorem CovLE.exists_shrinking [Finite ι] {m : ℕ} (h : CovLE X m) {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ V : ι → Set X, IsShrinking U V ∧ OrdLE m V := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨V, hV, ho⟩ := h k (fun a => U (e.symm a)) (fun a => hU _) fun x => by
    obtain ⟨i, hi⟩ := hc x
    exact ⟨e i, by simpa using hi⟩
  exact exists_shrinking_of_refinement hV.isOpen hV.cover (fun a => ⟨_, hV.sub a⟩) ho

/-- The remark of the definition as an equivalence: `dim X ≤ m - 1` if and only if every finite
open covering has a finite open refinement of order at most `m`. -/
theorem covLE_iff_refinement {m : ℕ} : CovLE X m ↔
    ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      ∃ (l : ℕ) (W : Fin l → Set X), (∀ j, IsOpen (W j)) ∧ (∀ x, ∃ j, x ∈ W j) ∧
        (∀ j, ∃ i, W j ⊆ U i) ∧ OrdLE m W := by
  constructor
  · intro h k U hU hc
    obtain ⟨V, hV, ho⟩ := h k U hU hc
    exact ⟨k, V, hV.isOpen, hV.cover, fun j => ⟨j, hV.sub j⟩, ho⟩
  · intro h k U hU hc
    obtain ⟨l, W, h1, h2, h3, h4⟩ := h k U hU hc
    exact exists_shrinking_of_refinement h1 h2 h3 h4

/-- `dim X = -1` if and only if `X` is empty. -/
theorem covLE_zero_iff : CovLE X 0 ↔ IsEmpty X := by
  constructor
  · intro h
    obtain ⟨V, hV, ho⟩ := h 1 (fun _ => univ) (fun _ => isOpen_univ) fun x => ⟨0, trivial⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨i, hi⟩ := hV.cover x
    have h0 := ho x
    simp only [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at h0
    exact (h0 ▸ (show i ∈ {i | x ∈ V i} from hi) : i ∈ (∅ : Set _))
  · intro h k U hU _
    exact ⟨U, ⟨hU, fun x => h.elim x, fun _ => subset_rfl⟩, fun x => h.elim x⟩

/-- If `dim X ≤ n`, then `dim X ≤ m` for all `m ≥ n`. -/
theorem CovLE.mono {m m' : ℕ} (h : CovLE X m) (hm : m ≤ m') : CovLE X m' := fun k U hU hc => by
  obtain ⟨V, hV, ho⟩ := h k U hU hc
  exact ⟨V, hV, ho.mono_nat hm⟩

theorem CovLE.of_isEmpty [h : IsEmpty X] (m : ℕ) : CovLE X m :=
  (covLE_zero_iff.2 h).mono (Nat.zero_le m)

theorem CovLE.homeomorph {m : ℕ} (h : CovLE X m) (e : X ≃ₜ Y) : CovLE Y m := fun k U hU hc => by
  obtain ⟨V, hV, ho⟩ := h k (fun i => e ⁻¹' U i) (fun i => (hU i).preimage e.continuous)
    fun x => hc (e x)
  refine ⟨fun i => e.symm ⁻¹' V i, ⟨fun i => (hV.isOpen i).preimage e.symm.continuous,
    fun y => hV.cover (e.symm y), fun i y hy => ?_⟩, ho.preimage _⟩
  simpa using hV.sub i hy

/-- Homeomorphic spaces have the same dimension. -/
theorem covLE_congr {m : ℕ} (e : X ≃ₜ Y) : CovLE X m ↔ CovLE Y m :=
  ⟨fun h => h.homeomorph e, fun h => h.homeomorph e.symm⟩

/-- The dimension of a subset `A` of `X`, in terms of open subsets of `X`: open sets of `X` that
cover `A` have smaller traces on `A`, given by open sets `O i` of `X`, of order at most `m`. -/
theorem covLE_coe_iff {m : ℕ} {A : Set X} : CovLE A m ↔
    ∀ (k : ℕ) (U : Fin k → Set X), (∀ i, IsOpen (U i)) → (∀ x ∈ A, ∃ i, x ∈ U i) →
      ∃ O : Fin k → Set X, (∀ i, IsOpen (O i)) ∧ (∀ x ∈ A, ∃ i, x ∈ O i) ∧
        (∀ i, O i ∩ A ⊆ U i) ∧ ∀ x ∈ A, {i | x ∈ O i}.encard ≤ m := by
  constructor
  · intro h k U hU hc
    obtain ⟨V, hV, ho⟩ := h k (fun i => Subtype.val ⁻¹' U i)
      (fun i => (hU i).preimage continuous_subtypeVal) fun x => hc x x.2
    choose O hO hOV using fun i => isOpen_induced_iff.1 (hV.isOpen i)
    have key : ∀ i (x : X) (hx : x ∈ A), x ∈ O i ↔ (⟨x, hx⟩ : A) ∈ V i := fun i x hx => by
      rw [← hOV i]; rfl
    refine ⟨O, hO, fun x hx => ?_, fun i x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨i, hi⟩ := hV.cover ⟨x, hx⟩
      exact ⟨i, (key i x hx).2 hi⟩
    · exact hV.sub i ((key i x hx.2).1 hx.1)
    · simpa only [key _ x hx] using ho ⟨x, hx⟩
  · intro h k U hU hc
    choose U' hU' hUU using fun i => isOpen_induced_iff.1 (hU i)
    obtain ⟨O, hO, hOc, hOs, hOo⟩ := h k U' hU' fun x hx => by
      obtain ⟨i, hi⟩ := hc ⟨x, hx⟩
      rw [← hUU i] at hi
      exact ⟨i, hi⟩
    refine ⟨fun i => Subtype.val ⁻¹' O i, ⟨fun i => (hO i).preimage continuous_subtypeVal,
      fun x => hOc x x.2, fun i x hx => ?_⟩, fun x => hOo x x.2⟩
    rw [← hUU i]
    exact hOs i ⟨hx, x.2⟩

/-- The whole space, regarded as a subset, has the same dimension. -/
theorem covLE_univ_iff {m : ℕ} : CovLE (univ : Set X) m ↔ CovLE X m :=
  covLE_congr (Homeomorph.Set.univ X)

end top
end Arche.Lessons.CoveringDimension.Basic
