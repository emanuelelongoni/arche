import Arche.Lessons.MeasureTheory.Crowded

/-!
# Socks made of real numbers

The classes `x + ℚ` of irrational `x` come in pairs of mirror images. A set that takes one class
from every pair is not Lebesgue measurable.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Arche.Lessons.Next.N8Choice.Socks

/-- The set `x + ℚ`. -/
def cls (x : ℝ) : Set ℝ := {y | ∃ q : ℚ, y = x + q}

/-- The classes `x + ℚ` of the irrational numbers `x`. -/
def classes : Set (Set ℝ) := {K | ∃ x, Irrational x ∧ K = cls x}

/-- The pairs `{x + ℚ, -x + ℚ}` with irrational `x`. -/
def pairs : Set (Set (Set ℝ)) := {p | ∃ x, Irrational x ∧ p = {cls x, cls (-x)}}

/-- `A` is a union of classes and contains exactly one class from each pair. -/
def Half (A : Set ℝ) : Prop :=
  (∃ 𝒞 ⊆ classes, A = ⋃₀ 𝒞) ∧ ∀ x, Irrational x →
    (cls x ⊆ A ∧ ¬ cls (-x) ⊆ A) ∨ (cls (-x) ⊆ A ∧ ¬ cls x ⊆ A)

lemma self_mem (x : ℝ) : x ∈ cls x := ⟨0, by simp⟩

lemma cls_eq {x y : ℝ} (h : y ∈ cls x) : cls y = cls x := by
  obtain ⟨q, rfl⟩ := h
  ext z
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨q + r, by push_cast; ring⟩
  · rintro ⟨r, rfl⟩; exact ⟨r - q, by push_cast; ring⟩

lemma cls_neg (x : ℝ) : cls (-x) = -cls x := by
  ext z
  rw [Set.mem_neg]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨-r, by push_cast; ring⟩
  · rintro ⟨r, h⟩; exact ⟨-r, by push_cast; linarith⟩

/-! ### Step 1 -/

/-- If `x + ℚ = -x + ℚ`, then `2x` is rational, and so is `x`. -/
lemma cls_ne {x : ℝ} (hx : Irrational x) : cls x ≠ cls (-x) := by
  intro h
  obtain ⟨q, hq⟩ : x ∈ cls (-x) := h ▸ self_mem x
  exact hx ⟨q / 2, by push_cast; linarith⟩

lemma irrational_of_mem {x y : ℝ} (hx : Irrational x) (h : y ∈ cls x) : Irrational y := by
  obtain ⟨q, rfl⟩ := h
  exact hx.add_ratCast q

/-- A choice of one class from every pair gives a set as in part (a). -/
lemma half_of_choice (c : Set (Set ℝ) → Set ℝ) (hc : ∀ p ∈ pairs, c p ∈ p) :
    Half (⋃₀ (c '' pairs)) := by
  have sub : c '' pairs ⊆ classes := by
    rintro _ ⟨p, hp, rfl⟩
    have := hc p hp
    obtain ⟨x, hx, rfl⟩ := hp
    rcases this with h | h
    · exact ⟨x, hx, h⟩
    · exact ⟨-x, hx.neg, h⟩
  -- a class inside the union is a chosen one
  have chosen : ∀ x, cls x ⊆ ⋃₀ (c '' pairs) → cls x = c {cls x, cls (-x)} := by
    intro x h
    obtain ⟨_, ⟨p, hp, rfl⟩, hxp⟩ := h (self_mem x)
    have h1 := hc p hp
    obtain ⟨y, hy, rfl⟩ := hp
    rcases h1 with h1 | h1
    · rw [h1] at hxp
      have e := cls_eq hxp
      rw [cls_neg, e, ← cls_neg, h1]
    · rw [h1] at hxp
      have e := cls_eq hxp
      have e' : cls (-x) = cls y := by rw [cls_neg, e, ← cls_neg, neg_neg]
      rw [e', e, pair_comm, h1]
  refine ⟨⟨_, sub, rfl⟩, fun x hx => ?_⟩
  have hp : ({cls x, cls (-x)} : Set (Set ℝ)) ∈ pairs := ⟨x, hx, rfl⟩
  have hin : c {cls x, cls (-x)} ⊆ ⋃₀ (c '' pairs) := subset_sUnion_of_mem ⟨_, hp, rfl⟩
  have key : cls (-x) ⊆ ⋃₀ (c '' pairs) → cls (-x) = c {cls x, cls (-x)} := by
    intro h
    have := chosen (-x) h
    rwa [neg_neg, pair_comm] at this
  rcases hc _ hp with h | h
  · refine .inl ⟨h ▸ hin, fun h' => cls_ne hx ?_⟩
    exact h.symm.trans (key h').symm
  · rw [mem_singleton_iff] at h
    refine .inr ⟨h ▸ hin, fun h' => cls_ne hx ?_⟩
    exact (chosen x h').trans h

/-! ### Step 2 -/

lemma mem_iff {A : Set ℝ} (h : Half A) (x : ℝ) : x ∈ A ↔ cls x ⊆ A := by
  refine ⟨fun hx => ?_, fun hx => hx (self_mem x)⟩
  obtain ⟨⟨𝒞, hC, rfl⟩, -⟩ := h
  obtain ⟨K, hK, hxK⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hC hK
  rw [cls_eq hxK]
  exact subset_sUnion_of_mem hK

lemma disjoint_mirror {A : Set ℝ} (h : Half A) : Disjoint A (-A) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  have irr : Irrational x := by
    obtain ⟨⟨𝒞, hC, rfl⟩, -⟩ := h
    obtain ⟨K, hK, hxK⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hC hK
    exact irrational_of_mem hy hxK
  have h1 := (mem_iff h x).1 hx
  have h2 := (mem_iff h (-x)).1 hx'
  rcases h.2 x irr with ⟨_, k⟩ | ⟨_, k⟩
  · exact k h2
  · exact k h1

lemma union_mirror {A : Set ℝ} (h : Half A) : A ∪ -A = {x | Irrational x} := by
  ext x
  constructor
  · have irr : ∀ y ∈ A, Irrational y := by
      obtain ⟨⟨𝒞, hC, rfl⟩, -⟩ := h
      rintro y ⟨K, hK, hyK⟩
      obtain ⟨z, hz, rfl⟩ := hC hK
      exact irrational_of_mem hz hyK
    rintro (hx | hx)
    · exact irr x hx
    · have := (irr _ hx).neg
      rwa [neg_neg] at this
  · intro hx
    rcases h.2 x hx with ⟨k, _⟩ | ⟨k, _⟩
    · exact .inl ((mem_iff h x).2 k)
    · exact .inr ((mem_iff h (-x)).2 k)

lemma shift {A : Set ℝ} (h : Half A) {x : ℝ} (hx : x ∈ A) (q : ℚ) : x + q ∈ A :=
  (mem_iff h x).1 hx ⟨q, rfl⟩

/-- `A + q = A` and `-A + q = -A`. -/
lemma shifts {A : Set ℝ} (h : Half A) (q : ℚ) :
    (fun x : ℝ => x + q) '' A = A ∧ (fun x : ℝ => x + q) '' (-A) = -A := by
  constructor
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact shift h hx q
    · intro hy
      exact ⟨y - q, by simpa [sub_eq_add_neg] using shift h hy (-q), by simp⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := shift h hx (-q)
      rw [Set.mem_neg]
      convert this using 1
      push_cast; ring
    · intro hy
      refine ⟨y - q, ?_, by simp⟩
      have := shift h hy q
      rw [Set.mem_neg]
      convert this using 1
      ring

/-! ### Step 3 -/

lemma pos_of_half {A : Set ℝ} (h : Half A) : 0 < volume A := by
  by_contra! h0
  have h0 : volume A = 0 := le_antisymm h0 bot_le
  have h1 : volume (-A) = 0 := by rw [Measure.measure_neg, h0]
  have irr : volume {x : ℝ | Irrational x} = 0 := by
    rw [← union_mirror h]; exact measure_union_null h0 h1
  have rat : volume (range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero _
  have all : (univ : Set ℝ) = {x : ℝ | Irrational x} ∪ range ((↑) : ℚ → ℝ) := by
    ext x; simp only [mem_univ, mem_union, mem_ofPred_eq, Irrational, true_iff]; exact (em _).symm
  have := measure_union_null irr rat
  rw [← all, Real.volume_univ] at this
  exact ENNReal.top_ne_zero this

/-- Part (b). -/
lemma not_measurable {A : Set ℝ} (h : Half A) : ¬ NullMeasurableSet A volume := by
  intro mA
  -- a Borel set inside `A` with the same length
  obtain ⟨B, hBA, mB, hB⟩ := mA.exists_measurable_subset_ae_eq
  have pB : 0 < volume B := by rw [measure_congr hB]; exact pos_of_half h
  obtain ⟨a, b, hab, -, hI⟩ := Arche.Lessons.MeasureTheory.Crowded.crowded mB pB (c := 3 / 4) (η := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have mN : NullMeasurableSet (-A) volume :=
    mA.preimage (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have fin : ∀ (S : Set ℝ) (u v : ℝ), volume (S ∩ Icc u v) ≠ ∞ := fun S u v =>
    measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_lt_top.ne
  have share : 3 / 4 * (b - a) < volume.real (A ∩ Icc a b) := by
    have h1 : ENNReal.ofReal (3 / 4) * volume (Icc a b) < volume (A ∩ Icc a b) :=
      hI.trans_le (measure_mono (inter_subset_inter_left _ hBA))
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)] at h1
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by nlinarith) (fin _ _ _)).1 h1
  -- the shift of the mirror image of the interval
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a + b < a + b + (b - a) / 8 by linarith)
  -- `J = -I + q`, and `-A` has in it the share that `A` has in `I`
  have mirror : volume.real (-A ∩ Icc (-b + q) (-a + q)) = volume.real (A ∩ Icc a b) := by
    have e : -A ∩ Icc (-b + q) (-a + q) =
        (fun x : ℝ => x + q) '' (-(A ∩ Icc a b)) := by
      rw [Set.inter_neg, image_inter (add_left_injective _), (shifts h q).2]
      congr 1
      ext y
      simp only [mem_Icc, mem_image, Set.mem_neg]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨y - q, ⟨by linarith, by linarith⟩, by ring⟩
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    rw [e, measureReal_def, measureReal_def, image_add_right, measure_preimage_add_right,
      Measure.measure_neg]
  -- the part of `J` outside `I` is short
  have share' : 5 / 8 * (b - a) < volume.real (-A ∩ Icc a b) := by
    have sub : -A ∩ Icc (-b + q) (-a + q) ⊆ (-A ∩ Icc a b) ∪ Icc b (-a + q) := by
      rintro x ⟨hx, h1, h2⟩
      rcases le_total x b with hb | hb
      · exact .inl ⟨hx, by linarith, hb⟩
      · exact .inr ⟨hb, h2⟩
    have h1 := (measureReal_mono sub (μ := volume)
      (measure_union_ne_top (fin _ _ _) isCompact_Icc.measure_lt_top.ne)).trans
      (measureReal_union_le _ _)
    rw [mirror, Real.volume_real_Icc_of_le (by linarith)] at h1
    linarith
  -- two disjoint sets in `I`
  have dis : Disjoint (A ∩ Icc a b) (-A ∩ Icc a b) :=
    (disjoint_mirror h).mono inter_subset_left inter_subset_left
  have sum := measureReal_union₀ (mN.inter measurableSet_Icc.nullMeasurableSet) dis.aedisjoint
    (fin A a b) (fin (-A) a b)
  have le : volume.real (A ∩ Icc a b ∪ -A ∩ Icc a b) ≤ volume.real (Icc a b) :=
    measureReal_mono (union_subset inter_subset_right inter_subset_right)
      isCompact_Icc.measure_lt_top.ne
  rw [sum, Real.volume_real_Icc_of_le hab.le] at le
  linarith

/-- Certifies `set.choice.socks-of-numbers.proof`: for irrational `x` the classes of `x` and `-x`
are different mirror images; each choice of one class from every pair gives a union of classes that
contains exactly one class from each pair, so there is such a set; and no such set is Lebesgue
measurable. -/
theorem socks :
    (∀ x, Irrational x → cls x ≠ cls (-x) ∧ cls (-x) = -cls x) ∧
    (∀ p ∈ pairs, p.ncard = 2) ∧
    (∀ c : Set (Set ℝ) → Set ℝ, (∀ p ∈ pairs, c p ∈ p) → Half (⋃₀ (c '' pairs))) ∧
    (∃ A, Half A) ∧
    ∀ A, Half A → ¬ NullMeasurableSet A volume := by
  refine ⟨fun x hx => ⟨cls_ne hx, cls_neg x⟩, ?_, half_of_choice, ?_, fun A => not_measurable⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ncard_pair (cls_ne hx)
  · have ne : ∀ p : Set (Set ℝ), ∃ K, p ∈ pairs → K ∈ p := by
      intro p
      by_cases hp : p ∈ pairs
      · obtain ⟨x, hx, rfl⟩ := hp
        exact ⟨cls x, fun _ => .inl rfl⟩
      · exact ⟨∅, fun h => (hp h).elim⟩
    choose c hc using ne
    exact ⟨_, half_of_choice c hc⟩

end Arche.Lessons.Next.N8Choice.Socks
