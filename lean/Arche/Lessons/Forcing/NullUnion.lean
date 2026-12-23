import Arche.Lessons.Forcing.Shared
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Arche.Lessons.Forcing.NullUnion

open Set Cardinal MeasureTheory
open scoped ENNReal

/-- Open sets of measure less than `ε`. -/
structure Small (ε : ℝ≥0∞) where
  carrier : Set ℝ
  isOpen : IsOpen carrier
  small : volume carrier < ε

variable {ε : ℝ≥0∞}

/-- A smaller condition is a larger open set. -/
instance : PartialOrder (Small ε) where
  le q p := p.carrier ⊆ q.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := k.trans h
  le_antisymm := by
    rintro ⟨p, _, _⟩ ⟨q, _, _⟩ h k
    obtain rfl : p = q := Subset.antisymm k h
    rfl

theorem le_iff {p q : Small ε} : q ≤ p ↔ p.carrier ⊆ q.carrier := Iff.rfl

/-- Compatible means that the union is still small. -/
theorem compatible_iff (p q : Small ε) :
    Compatible p q ↔ volume (p.carrier ∪ q.carrier) < ε := by
  constructor
  · rintro ⟨r, hp, hq⟩
    exact (measure_mono (union_subset hp hq)).trans_lt r.small
  · intro h
    exact ⟨⟨_, p.isOpen.union q.isOpen, h⟩, subset_union_left, subset_union_right⟩

/-- Step 1. -/
theorem dense {N : Set ℝ} (hN : volume N = 0) : IsDense {p : Small ε | N ⊆ p.carrier} := by
  intro p
  have pos : volume N < ε - volume p.carrier := hN ▸ tsub_pos_of_lt p.small
  obtain ⟨u, hu, ou, su⟩ := N.exists_isOpen_lt_of_lt _ pos
  have s : volume (p.carrier ∪ u) < ε :=
    (measure_union_le _ _).trans_lt (by
      rw [add_comm]; exact lt_tsub_iff_right.mp su)
  exact ⟨⟨_, p.isOpen.union ou, s⟩, hu.trans subset_union_right, subset_union_left⟩

/-- The finite unions of intervals with rational ends. -/
def rational (F : Finset (ℚ × ℚ)) : Set ℝ := ⋃ i ∈ F, Ioo (i.1 : ℝ) i.2

/-- An open set is a countable union of intervals with rational ends. -/
theorem rational_cover {p : Set ℝ} (hp : IsOpen p) :
    p = ⋃ i : {i : ℚ × ℚ // Ioo (i.1 : ℝ) i.2 ⊆ p}, Ioo (i.1.1 : ℝ) i.1.2 := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨u, hu, xu, up⟩ := Real.isTopologicalBasis_Ioo_rat.exists_subset_of_mem_open hx hp
    simp only [mem_iUnion, mem_singleton_iff] at hu
    obtain ⟨a, b, _, rfl⟩ := hu
    exact mem_iUnion.mpr ⟨⟨(a, b), up⟩, xu⟩
  · exact iUnion_subset fun i => i.2

/-- So up to `δ` an open set of finite measure is a finite union of such intervals. -/
theorem approximate {p : Set ℝ} (hp : IsOpen p) (fin : volume p ≠ ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ F, rational F ⊆ p ∧ volume (p \ rational F) < δ := by
  classical
  let I := {i : ℚ × ℚ // Ioo (i.1 : ℝ) i.2 ⊆ p}
  let r (F : Finset I) : Set ℝ := ⋃ i ∈ F, Ioo (i.1.1 : ℝ) i.1.2
  have mono : Monotone r := fun F F' h => biUnion_subset_biUnion_left h
  have sub (F) : r F ⊆ p := iUnion₂_subset fun i _ => i.2
  have all : ⋃ F, r F = p := by
    apply Subset.antisymm (iUnion_subset sub)
    intro x hx
    rw [rational_cover hp] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨{i}, by simpa [r] using hi⟩
  have meas (F) : MeasurableSet (r F) :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo
  have fin' (F) : volume (r F) ≠ ∞ := ne_top_of_le_ne_top fin (measure_mono (sub F))
  have : ∃ F, volume (p \ r F) < δ := by
    by_cases z : volume p = 0
    · exact ⟨∅, (measure_mono sdiff_subset).trans_lt (z ▸ hδ)⟩
    have l : volume p - δ < ⨆ F, volume (r F) := by
      rw [← mono.directed_le.measure_iUnion, all]
      exact ENNReal.sub_lt_self fin z hδ.ne'
    obtain ⟨F, hF⟩ := lt_iSup_iff.mp l
    refine ⟨F, ?_⟩
    rw [measure_sdiff (sub F) (meas F).nullMeasurableSet (fin' F)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono (sub F)) (by
      rw [add_comm]; exact ENNReal.lt_add_of_sub_lt_right (Or.inl fin) hF)
  obtain ⟨F, hF⟩ := this
  have e : rational (F.image Subtype.val) = r F := by
    ext x; simp [rational, r, I]
  exact ⟨_, e ▸ sub F, e ▸ hF⟩

/-- Step 2. Uncountably many conditions leave the same room `3δ`; two of them contain the same
finite union of rational intervals up to `δ`. -/
theorem ccc : CCC (Small ε) := by
  intro A hA
  by_contra unc
  have room : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≠ ∞ ∧
      ¬ {p ∈ A | volume p.carrier + 3 * δ < ε}.Countable := by
    by_contra! k
    refine unc ((countable_iUnion fun n : ℕ => k ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
      (by simp) (by simp)).mono fun p hp => ?_)
    have pos : (ε - volume p.carrier) / 3 ≠ 0 :=
      (ENNReal.div_pos (tsub_pos_of_lt p.small).ne' (by simp)).ne'
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt pos
    refine mem_iUnion.mpr ⟨n, hp, ?_⟩
    have l : (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ < (ε - volume p.carrier) / 3 :=
      (ENNReal.inv_le_inv.mpr (by exact_mod_cast n.le_succ)).trans_lt hn
    rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at l
    rw [add_comm, mul_comm]
    exact lt_tsub_iff_right.mp l
  obtain ⟨δ, pos, top, many⟩ := room
  choose r rsub rsmall using fun p : Small ε => approximate p.isOpen (p.small.trans_le le_top).ne pos
  have two : ∃ p ∈ {p ∈ A | volume p.carrier + 3 * δ < ε},
      ∃ q ∈ {p ∈ A | volume p.carrier + 3 * δ < ε}, r p = r q ∧ p ≠ q := by
    by_contra! k
    exact many ((mapsTo_univ r _).countable_of_injOn (fun p hp q hq e => k p hp q hq e)
      (to_countable _))
  obtain ⟨p, ⟨pA, hp⟩, q, ⟨qA, _⟩, e, ne⟩ := two
  refine hA p pA q qA ne ((compatible_iff p q).mpr ?_)
  have sub : p.carrier ∪ q.carrier ⊆ p.carrier ∪ (q.carrier \ rational (r q)) := by
    rintro x (hx | hx)
    · exact Or.inl hx
    · by_cases h : x ∈ rational (r q)
      · exact Or.inl (rsub p (e ▸ h))
      · exact Or.inr ⟨hx, h⟩
  calc volume (p.carrier ∪ q.carrier)
      ≤ volume p.carrier + volume (q.carrier \ rational (r q)) :=
        (measure_mono sub).trans (measure_union_le _ _)
    _ ≤ volume p.carrier + 3 * δ := by
        gcongr
        exact (rsmall q).le.trans (le_mul_of_one_le_left zero_le (by norm_num))
    _ < ε := hp

/-- Step 3. The union of a filter of conditions has measure at most `ε`. -/
theorem union_small {G : Set (Small ε)} (hG : IsFilter G) :
    volume (⋃ p ∈ G, p.carrier) ≤ ε := by
  let J := {i : ℚ × ℚ // ∃ p ∈ G, Ioo (i.1 : ℝ) i.2 ⊆ p.carrier}
  choose c cG hc using fun i : J => i.2
  have eJ : ⋃ p ∈ G, p.carrier = ⋃ i, (c i).carrier := by
    apply Subset.antisymm
    · refine iUnion₂_subset fun p hp x hx => ?_
      rw [rational_cover p.isOpen] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨i.1, p, hp, i.2⟩, hc _ hi⟩
    · exact iUnion_subset fun i => subset_biUnion_of_mem (u := fun p : Small ε => p.carrier) (cG i)
  have dir : ∀ F : Finset J, ∃ r ∈ G, ∀ i ∈ F, (c i).carrier ⊆ r.carrier := by
    classical
    intro F
    induction F using Finset.induction_on with
    | empty => obtain ⟨r, hr⟩ := hG.nonempty; exact ⟨r, hr, by simp⟩
    | insert p F _ ih =>
      obtain ⟨r, hr, h⟩ := ih
      obtain ⟨t, ht, tr, tp⟩ := hG.down hr (cG p)
      refine ⟨t, ht, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact tp
      · exact (h q hq).trans tr
  have mono : Monotone fun F : Finset J => ⋃ i ∈ F, (c i).carrier :=
    fun F F' h => biUnion_subset_biUnion_left h
  have cover : ⋃ p ∈ G, p.carrier = ⋃ F : Finset J, ⋃ i ∈ F, (c i).carrier := by
    rw [eJ]
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, hx⟩ => ⟨{i}, i, by simp, hx⟩, fun ⟨_, i, _, hx⟩ => ⟨i, hx⟩⟩
  rw [cover, mono.directed_le.measure_iUnion]
  refine iSup_le fun F => ?_
  obtain ⟨r, _, h⟩ := dir F
  exact (measure_mono (iUnion₂_subset h)).trans r.small.le

/-- `logic.forcing.null.proof`. Under `MAκ` the union of `κ` null sets is a null set; under
`MA` for `ℵ₁` every set of `ℵ₁` real numbers is a null set. -/
theorem null_union :
    (∀ κ : Cardinal.{0}, MartinAt.{0} κ → ∀ (ι : Type) (N : ι → Set ℝ), #ι ≤ κ →
      (∀ i, volume (N i) = 0) → volume (⋃ i, N i) = 0) ∧
    (MartinAt.{0} ℵ₁ → ∀ A : Set ℝ, #A = ℵ₁ → volume A = 0) := by
  have main : ∀ κ : Cardinal.{0}, MartinAt.{0} κ → ∀ (ι : Type) (N : ι → Set ℝ), #ι ≤ κ →
      (∀ i, volume (N i) = 0) → volume (⋃ i, N i) = 0 := by
    intro κ ma ι N hι hN
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_) zero_le
    have : Nonempty (Small ε) := ⟨⟨∅, isOpen_empty, by simpa using pos⟩⟩
    obtain ⟨G, hG, meets⟩ := ma (Small ε) ccc ι
      (fun i => {p | N i ⊆ p.carrier}) hι fun i => dense (hN i)
    refine (measure_mono (iUnion_subset fun i => ?_)).trans (union_small hG)
    obtain ⟨p, hp, h⟩ := meets i
    exact h.trans (subset_biUnion_of_mem (u := fun p : Small ε => p.carrier) hp)
  refine ⟨main, fun ma A hA => ?_⟩
  have := main _ ma A (fun a => {a.1}) hA.le fun a => by simp
  rwa [iUnion_of_singleton_coe] at this

end Arche.Lessons.Forcing.NullUnion
