import Arche.Lessons.Next.N4Functions.NormalTests

/-! Open sets that are nested without their closures: the height can jump. -/

namespace Arche.Lessons.Next.N4Functions.FalseNested
open Set NormalTests

/-- The set of all `x < 0` for `r < 1`, and the whole line for `r = 1`. -/
def cliff (r : ℝ) : Set ℝ := {x | r < 1 → x < 0}

lemma cliff_lt {r : ℝ} (h : r < 1) : cliff r = Iio 0 := by ext x; simp [cliff, h]
lemma cliff_one : cliff 1 = univ := by ext x; simp [cliff]

lemma left {x : ℝ} (hx : x < 0) : height cliff x = 0 :=
  (height_le cliff zero_frac fun _ => hx).antisymm (height_nonneg cliff x)

lemma right {x : ℝ} (hx : 0 ≤ x) : height cliff x = 1 := by
  refine (height_le_one cliff x).antisymm (le_csInf ⟨1, .inl rfl⟩ ?_)
  rintro r (rfl | ⟨-, hr⟩)
  · exact le_rfl
  · by_contra h
    exact (hr (not_le.1 h)).not_ge hx

lemma upper : {x | 1 / 2 < height cliff x} = Ici 0 := by
  ext x
  rcases lt_or_ge x 0 with hx | hx
  · simp only [mem_ofPred_eq, left hx, mem_Ici, hx.not_ge, iff_false]; norm_num
  · simp only [mem_ofPred_eq, right hx, mem_Ici, hx, iff_true]; norm_num

lemma upper_not_open : ¬ IsOpen {x | 1 / 2 < height cliff x} := by
  rw [upper]
  intro h
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 h 0 (mem_Ici.2 le_rfl)
  have : -(e / 2) ∈ Ici (0 : ℝ) := hb (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  simp only [mem_Ici] at this
  linarith

lemma jump : ¬ ContinuousAt (height cliff) 0 := by
  intro h
  have h1 : {x | 1 / 2 < height cliff x} ∈ nhds (0 : ℝ) :=
    h.eventually (lt_mem_nhds (by rw [right le_rfl]; norm_num))
  rw [upper] at h1
  exact upper_not_open (by
    rw [upper]
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    rcases (mem_Ici.1 hx).eq_or_lt with rfl | hx
    · exact h1
    · exact Ici_mem_nhds hx)

/-- `top.functions.false-nested.witness`. The sets are open and nested, and their height is 0 to the
left of zero and 1 from there on, so it is not continuous at 0. The sets where the height is below
some number are open, the set where it is above `1/2` is not, and the closures are not nested. The
last part denies the claim. -/
theorem witness :
    ((∀ r ∈ Frac, r < 1 → cliff r = Iio 0) ∧ cliff 1 = univ) ∧
    (∀ r ∈ Frac, IsOpen (cliff r)) ∧ (∀ r ∈ Frac, ∀ s ∈ Frac, r < s → cliff r ⊆ cliff s) ∧
    (∀ x < 0, height cliff x = 0) ∧ (∀ x ≥ 0, height cliff x = 1) ∧
    ¬ ContinuousAt (height cliff) 0 ∧
    (∀ t, IsOpen {x | height cliff x < t}) ∧
    {x | 1 / 2 < height cliff x} = Ici 0 ∧ ¬ IsOpen {x | 1 / 2 < height cliff x} ∧
    (0 : ℝ) ∈ closure (cliff (1 / 4)) ∧ (0 : ℝ) ∉ cliff (1 / 2) ∧
    ¬ ∀ (X : Type) [TopologicalSpace X] (U : ℝ → Set X), (∀ r ∈ Frac, IsOpen (U r)) →
      (∀ r ∈ Frac, ∀ s ∈ Frac, r < s → U r ⊆ U s) → Continuous (height U) := by
  have op : ∀ r ∈ Frac, IsOpen (cliff r) := fun r hr => by
    rcases (frac_mem hr).2.eq_or_lt with rfl | h
    · rw [cliff_one]; exact isOpen_univ
    · rw [cliff_lt h]; exact isOpen_Iio
  have nest : ∀ r ∈ Frac, ∀ s ∈ Frac, r < s → cliff r ⊆ cliff s :=
    fun r _ s _ hrs x hx hs => hx (hrs.trans hs)
  refine ⟨⟨fun r _ => cliff_lt, cliff_one⟩, op, nest, fun x => left, fun x => right, jump,
    fun t => ?_, upper, upper_not_open, ?_, ?_, fun h => jump (h ℝ cliff op nest).continuousAt⟩
  · rcases le_or_gt t 1 with ht | ht
    · rw [below cliff ht]
      exact isOpen_biUnion fun r hr => op r hr.1
    · rw [show {x | height cliff x < t} = univ from
        eq_univ_of_forall fun x => (height_le_one cliff x).trans_lt ht]
      exact isOpen_univ
  · rw [cliff_lt (by norm_num), closure_Iio]; exact mem_Iic.2 le_rfl
  · rw [cliff_lt (by norm_num)]; exact fun h => lt_irrefl (0 : ℝ) h

end Arche.Lessons.Next.N4Functions.FalseNested
