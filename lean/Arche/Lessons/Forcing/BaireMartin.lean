import Arche.Lessons.Forcing.Shared
import Mathlib.Topology.Instances.Real.Lemmas

/-! Dense open sets of real numbers under Martin's axiom. -/

namespace Arche.Lessons.Forcing.BaireMartin

open Set Cardinal

/-- The closed intervals `[a, b] ⊆ S` with `a < b`, ordered by inclusion. -/
abbrev Interval (S : Set ℝ) := {s : Set ℝ // s ⊆ S ∧ ∃ a b, a < b ∧ s = Icc a b}

variable {S : Set ℝ}

/-- Every nonempty open set contains a closed interval. -/
lemma exists_interval {U : Set ℝ} (hU : IsOpen U) (h : U.Nonempty) :
    ∃ a b, a < b ∧ Icc a b ⊆ U := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  obtain ⟨b, hb, hb'⟩ := exists_between hu
  exact ⟨x, b, hb, fun y hy => hs ⟨hl.trans_le hy.1, hy.2.trans_lt hb'⟩⟩

/-- Intervals with a common interior point are compatible. -/
lemma compatible_of_mem {p q : Interval S} {x : ℝ} (hp : x ∈ interior p.1)
    (hq : x ∈ interior q.1) : Compatible p q := by
  obtain ⟨a, b, hab, h⟩ := exists_interval (isOpen_interior.inter isOpen_interior) ⟨x, hp, hq⟩
  have h₁ : Icc a b ⊆ p.1 := fun y hy => interior_subset (h hy).1
  have h₂ : Icc a b ⊆ q.1 := fun y hy => interior_subset (h hy).2
  exact ⟨⟨Icc a b, h₁.trans p.2.1, a, b, hab, rfl⟩, h₁, h₂⟩

/-- Step 1. The interiors of an antichain are disjoint, and each contains a rational number. -/
lemma chainCondition : CCC (Interval S) := by
  intro A hA
  have rat (p : Interval S) : ∃ q : ℚ, (q : ℝ) ∈ interior p.1 := by
    obtain ⟨-, a, b, hab, e⟩ := p.2
    obtain ⟨q, hq⟩ := exists_rat_btwn hab
    exact ⟨q, by rw [e, interior_Icc]; exact hq⟩
  choose r hr using rat
  apply MapsTo.countable_of_injOn (mapsTo_univ r A) _ (to_countable _)
  intro p hp q hq e
  by_contra ne
  exact hA p hp q hq ne (compatible_of_mem (hr p) (e ▸ hr q))

/-- Step 1. The intervals inside a dense open set are dense. -/
lemma dense_inside {U : Set ℝ} (hU : IsOpen U) (hd : Dense U) :
    IsDense {p : Interval S | p.1 ⊆ U} := by
  intro p
  obtain ⟨-, a, b, hab, e⟩ := p.2
  have ne : (interior p.1).Nonempty := by
    rw [e, interior_Icc]
    exact nonempty_Ioo.mpr hab
  obtain ⟨c, d, hcd, h⟩ := exists_interval (isOpen_interior.inter hU)
    (hd.inter_open_nonempty _ isOpen_interior ne)
  have hp : Icc c d ⊆ p.1 := fun y hy => interior_subset (h hy).1
  exact ⟨⟨Icc c d, hp.trans p.2.1, c, d, hcd, rfl⟩, fun y hy => (h hy).2, hp⟩

/-- A filter of closed intervals has a common point, since the intervals are compact. -/
lemma common_point {G : Set (Interval S)} (hG : IsFilter G) : ∃ x, ∀ p ∈ G, x ∈ p.1 := by
  have := (hG.nonempty.image Subtype.val).to_subtype
  have h : (⋂₀ (Subtype.val '' G)).Nonempty := by
    apply IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      obtain ⟨r, hr, hrp, hrq⟩ := hG.down hp hq
      exact ⟨r.1, mem_image_of_mem _ hr, hrp, hrq⟩
    · rintro _ ⟨p, -, rfl⟩
      obtain ⟨-, a, b, hab, e⟩ := p.2
      rw [e]
      exact nonempty_Icc.mpr hab.le
    · rintro _ ⟨p, -, rfl⟩
      obtain ⟨-, a, b, -, e⟩ := p.2
      rw [e]
      exact isCompact_Icc
    · rintro _ ⟨p, -, rfl⟩
      obtain ⟨-, a, b, -, e⟩ := p.2
      rw [e]
      exact isClosed_Icc
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun p hp => hx _ (mem_image_of_mem _ hp)⟩

/-- Step 2. The point in `J ∩ ⋂ U α`, for an open interval `J`. -/
lemma point {κ : Cardinal.{0}} (hκ : MartinAt.{0} κ) {ι : Type} (hι : #ι ≤ κ) (U : ι → Set ℝ)
    (hU : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) {l u : ℝ} (hlu : l < u) :
    (Ioo l u ∩ ⋂ i, U i).Nonempty := by
  obtain ⟨a, b, hab, h⟩ := exists_interval isOpen_Ioo (nonempty_Ioo.mpr hlu)
  have : Nonempty (Interval (Ioo l u)) := ⟨⟨Icc a b, h, a, b, hab, rfl⟩⟩
  obtain ⟨G, hG, hm⟩ := hκ (Interval (Ioo l u)) chainCondition ι
    (fun i => {p | p.1 ⊆ U i}) hι fun i => dense_inside (hU i) (hd i)
  obtain ⟨x, hx⟩ := common_point hG
  obtain ⟨p, hp⟩ := hG.nonempty
  refine ⟨x, p.2.1 (hx p hp), mem_iInter.mpr fun i => ?_⟩
  obtain ⟨q, hq, hqU⟩ := hm i
  exact hqU (hx q hq)

lemma dense_inter {κ : Cardinal.{0}} (hκ : MartinAt.{0} κ) {ι : Type} (hι : #ι ≤ κ)
    (U : ι → Set ℝ) (hU : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) : Dense (⋂ i, U i) := by
  rw [dense_iff_inter_open]
  intro V hV hne
  obtain ⟨a, b, hab, h⟩ := exists_interval hV hne
  obtain ⟨x, hx, hxU⟩ := point hκ hι U hU hd hab
  exact ⟨x, h (Ioo_subset_Icc_self hx), hxU⟩

/-- logic.forcing.baire.proof. Under `MAκ` the intersection of at most `κ` dense open sets is dense,
and `ℝ` is not a union of at most `κ` closed sets without interior points. -/
theorem baire (κ : Cardinal.{0}) (hκ : MartinAt.{0} κ) (ι : Type) (hι : #ι ≤ κ) :
    (∀ U : ι → Set ℝ, (∀ i, IsOpen (U i)) → (∀ i, Dense (U i)) → Dense (⋂ i, U i)) ∧
    ∀ F : ι → Set ℝ, (∀ i, IsClosed (F i)) → (∀ i, interior (F i) = ∅) → ⋃ i, F i ≠ Set.univ := by
  refine ⟨dense_inter hκ hι, fun F hF hi e => ?_⟩
  obtain ⟨x, hx⟩ := (dense_inter hκ hι (fun i => (F i)ᶜ) (fun i => (hF i).isOpen_compl)
    fun i => interior_eq_empty_iff_dense_compl.mp (hi i)).nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp (e ▸ mem_univ x)
  exact mem_iInter.mp hx i hi

end Arche.Lessons.Forcing.BaireMartin
