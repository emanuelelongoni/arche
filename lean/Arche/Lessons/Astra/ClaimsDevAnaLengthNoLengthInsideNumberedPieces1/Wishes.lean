import Mathlib
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces1.Wishes
abbrev unit := Ico (0:ℝ) 1
def turn (q x : ℝ) := if x+q < 1 then x+q else x+(q-1)

theorem rotation (L : Set ℝ → ℝ≥0∞)
    (tr : ∀ A t, L ((fun x => x+t) '' A) = L A)
    (add : ∀ A B, Disjoint A B → L (A ∪ B) = L A + L B)
    {A : Set ℝ} (ha : A ⊆ unit) {q : ℝ} (_ : q ∈ unit) :
    L (turn q '' A) = L A := by
  let B := {x ∈ A | x+q < 1}
  let C := {x ∈ A | 1 ≤ x+q}
  have split : B ∪ C = A := by ext; simp [B,C]; grind
  have d : Disjoint B C := disjoint_left.mpr fun _ h k => h.2.not_ge k.2
  have e : turn q '' A = (fun x => x+q) '' B ∪ (fun x => x+(q-1)) '' C := by
    ext y
    simp only [mem_union,mem_image,B,C,mem_ofPred_eq,turn]
    grind
  have f : Disjoint ((fun x => x+q) '' B) ((fun x => x+(q-1)) '' C) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have l : 0 ≤ x := (ha hx.1).1
    have u : y < 1 := (ha hy.1).2
    linarith
  rw [e,add _ _ f,tr,tr,← add _ _ d,split]

def normalized (L : Set ℝ → ℝ≥0∞) := L unit = 1
def invariant (L : Set ℝ → ℝ≥0∞) := ∀ A t, L ((fun x => x+t) '' A) = L A
def adds (D : Set ℝ → Prop) (L : Set ℝ → ℝ≥0∞) :=
  ∀ A : ℕ → Set ℝ, (∀ i, D (A i)) → Pairwise (fun i j => Disjoint (A i) (A j)) →
    D (⋃ i, A i) ∧ L (⋃ i, A i) = ∑' i, L (A i)
open scoped Classical in
def point (A : Set ℝ) : ℝ≥0∞ := if 0 ∈ A then 1 else 0

theorem three :
    (NullMeasurableSet unit volume ∧ normalized volume ∧
      (∀ (A : Set ℝ) (t : ℝ), NullMeasurableSet A volume →
        NullMeasurableSet ((fun x => x+t) '' A) volume ∧ volume ((fun x => x+t) '' A) = volume A) ∧
      adds (fun A => NullMeasurableSet A volume) volume) ∧
    (invariant (fun _ => 0) ∧ adds (fun _ => True) (fun _ => 0)) ∧
    (normalized point ∧ adds (fun _ => True) point) ∧
    (normalized volume ∧ invariant volume) := by
  classical
  have n : normalized volume := by norm_num [normalized,unit,Real.volume_Ico]
  have i : invariant volume := by
    intro A t
    rw [image_add_right,measure_preimage_add_right]
  refine ⟨⟨measurableSet_Ico.nullMeasurableSet,n,?_,?_⟩,⟨fun _ _ => rfl,?_⟩,⟨?_,?_⟩,n,i⟩
  · intro A t h
    refine ⟨?_,i A t⟩
    rw [image_add_right]
    exact h.preimage (measurePreserving_add_right volume _).quasiMeasurePreserving
  · intro A h d
    exact ⟨NullMeasurableSet.iUnion h,measure_iUnion₀ (fun _ _ ne => (d ne).aedisjoint) h⟩
  · intro A _ _
    simp
  · simp [normalized,point,unit]
  · intro A _ d
    refine ⟨trivial,?_⟩
    by_cases h : (0:ℝ) ∈ ⋃ i, A i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rw [tsum_eq_single i]
      · simp [point,h,hi]
      · intro j ne
        simp [point,show (0:ℝ) ∉ A j from fun hj => disjoint_left.mp (d ne) hj hi]
    · have hn : ∀ i, (0:ℝ) ∉ A i := fun i hi => h (mem_iUnion.mpr ⟨i,hi⟩)
      simp [point,h,hn]

theorem dense : ∃ S : Set ℝ, S.Countable ∧ S ⊆ Icc 0 1 ∧ closure S = Icc 0 1 ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Irrational (x-y) := by
  let f : ℚ → ℝ := fun q => Real.sqrt 2 * q
  let S := range f ∩ Ioo 0 1
  have pos : 0 < Real.sqrt 2 := by positivity
  have sub : S ⊆ Icc 0 1 := inter_subset_right.trans Ioo_subset_Icc_self
  refine ⟨S,(countable_range f).mono inter_subset_left,sub,?_,?_⟩
  · refine le_antisymm (closure_minimal sub isClosed_Icc) ?_
    rw [← closure_Ioo zero_ne_one]
    apply closure_minimal _ isClosed_closure
    rintro x ⟨l,u⟩
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (div_lt_div_of_pos_right
      (show x < min 1 (x+ε) from lt_min u (by linarith)) pos)
    have a : x < f q := by simpa [f,mul_comm] using (div_lt_iff₀ pos).mp hq
    have b : f q < min 1 (x+ε) := by simpa [f,mul_comm] using (lt_div_iff₀ pos).mp hq'
    obtain ⟨b,c⟩ := lt_min_iff.mp b
    refine ⟨f q,⟨⟨q,rfl⟩,l.trans a,b⟩,?_⟩
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr a)]
    linarith
  · rintro _ ⟨⟨p,rfl⟩,_⟩ _ ⟨⟨q,rfl⟩,_⟩ h
    have ne : p - q ≠ 0 := sub_ne_zero.mpr (fun e => h (congrArg f e))
    simpa [f,mul_sub] using irrational_sqrt_two.mul_ratCast ne

end Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces1.Wishes
