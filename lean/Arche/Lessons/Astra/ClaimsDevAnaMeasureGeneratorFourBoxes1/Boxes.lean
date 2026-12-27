import Mathlib
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes1.Boxes

def value (w : Fin 4 → ℚ) (s : Finset (Fin 4)) := ∑ i ∈ s, w i

theorem four :
    let u : Fin 4 → ℚ := ![1/4,1/4,1/4,1/4]
    let v : Fin 4 → ℚ := ![0,1/2,0,1/2]
    value u Finset.univ = 1 ∧ value v Finset.univ = 1 ∧
    value u {0,1} = 1/2 ∧ value v {0,1} = 1/2 ∧
    value u {1,2} = 1/2 ∧ value v {1,2} = 1/2 ∧
    value u {1} = 1/4 ∧ value v {1} = 1/2 ∧ value u {1} ≠ value v {1} := by
  norm_num [value,Fin.sum_univ_succ]

variable {X : Type*} [m : MeasurableSpace X]
def agree (μ ν : Measure X) (s : Set X) := MeasurableSet s ∧ μ s = ν s

theorem closure (μ ν : Measure X) (h : μ univ = ν univ) (hf : μ univ < ∞) :
    agree μ ν univ ∧
    (∀ A B, agree μ ν A → agree μ ν B → A ⊆ B → agree μ ν (B \ A)) ∧
    (∀ A : ℕ → Set X, Monotone A → (∀ n, agree μ ν (A n)) → agree μ ν (⋃ n, A n)) := by
  refine ⟨⟨MeasurableSet.univ,h⟩,?_,?_⟩
  · rintro A B ⟨a,e⟩ ⟨b,d⟩ sub
    change MeasurableSet A at a
    change MeasurableSet B at b
    have fin := (lt_of_le_of_lt (measure_mono (subset_univ A)) hf).ne
    refine ⟨MeasurableSet.inter b (MeasurableSet.compl a),?_⟩
    rw [measure_sdiff sub (MeasurableSet.nullMeasurableSet a) fin,
      measure_sdiff sub (MeasurableSet.nullMeasurableSet a) (e ▸ fin),d,e]
  · intro A ha eq
    exact ⟨.iUnion (fun n => (eq n).1),by
      rw [ha.measure_iUnion,ha.measure_iUnion]
      exact iSup_congr fun n => (eq n).2⟩

def rationals : Measure ℝ := Measure.count.map ((↑) : ℚ → ℝ)

theorem twice :
    (∀ a b : ℝ, a < b → rationals (Ico a b) = ∞ ∧
      (2 • rationals) (Ico a b) = ∞) ∧
    (∀ q : ℚ, rationals {(q:ℝ)} = 1 ∧ (2 • rationals) {(q:ℝ)} = 2) := by
  have m : Measurable ((↑) : ℚ → ℝ) := measurable_of_countable _
  constructor
  · intro a b ab
    obtain ⟨u,l,h⟩ := exists_rat_btwn ab
    obtain ⟨v,i,j⟩ := exists_rat_btwn h
    have inf : (((↑) : ℚ → ℝ) ⁻¹' Ico a b).Infinite := by
      apply (Ioo_infinite (show u < v by exact_mod_cast i)).mono
      intro x hx
      exact ⟨(l.trans (by exact_mod_cast hx.1)).le,lt_trans (by exact_mod_cast hx.2) j⟩
    have e : rationals (Ico a b) = ∞ := by
      rw [rationals,Measure.map_apply m measurableSet_Ico,Measure.count_apply_infinite inf]
    exact ⟨e,by simp [e,two_smul]⟩
  · intro q
    have e : rationals {(q:ℝ)} = 1 := by
      rw [rationals,Measure.map_apply m (measurableSet_singleton _)]
      have p : (((↑) : ℚ → ℝ) ⁻¹' {(q:ℝ)}) = {q} := by ext; simp
      rw [p,Measure.count_singleton]
    exact ⟨e,by norm_num [e,two_smul]⟩

theorem unique :
    (∀ (E : Set (Set X)), m = MeasurableSpace.generateFrom E → univ ∈ E →
      (∀ A ∈ E, ∀ B ∈ E, A ∩ B ∈ E) →
      ∀ B : ℕ → Set X, Monotone B → (∀ n, B n ∈ E) → (⋃ n, B n) = univ →
      ∀ μ ν : Measure X, (∀ A ∈ E, μ A = ν A) → (∀ n, μ (B n) < ∞) → μ = ν) ∧
    (∀ μ ν : Measure ℝ, (∀ a b, a < b → μ (Ico a b) = ν (Ico a b) ∧ μ (Ico a b) < ∞) → μ = ν) := by
  constructor
  · intro E gen _ cl B _ hB u μ ν h fin
    exact Measure.ext_of_generateFrom_of_iUnion E B gen
      (fun _ ha _ hb _ => cl _ ha _ hb) u hB (fun n => (fin n).ne) h
  · intro μ ν h
    exact μ.ext_of_Ico' ν (fun a b ab => (h a b ab).2.ne) fun a b ab => (h a b ab).1

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def Good (μ : Measure Y) (A : Set Y) := MeasurableSet A ∧
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ F U, IsClosed F ∧ IsOpen U ∧ F ⊆ A ∧ A ⊆ U ∧ μ (U \ F) < ε

theorem regularity (μ : Measure Y) [IsFiniteMeasure μ] :
    (∀ A, IsClosed A → Good μ A) ∧ (∀ A, Good μ A → Good μ Aᶜ) ∧
    (∀ A : ℕ → Set Y, (∀ n, Good μ (A n)) → Good μ (⋃ n, A n)) := by
  have all (A : Set Y) (h : MeasurableSet A) : Good μ A := by
    refine ⟨h,?_⟩
    intro ε he
    have e : ε/2 ≠ 0 := (ENNReal.half_pos he.ne').ne'
    obtain ⟨F,s,c,l⟩ := h.exists_isClosed_sdiff_lt (measure_ne_top μ _) e
    obtain ⟨U,t,o,_,r⟩ := h.exists_isOpen_sdiff_lt (measure_ne_top μ _) e
    refine ⟨F,U,c,o,s,t,?_⟩
    have sub : U \ F ⊆ (U \ A) ∪ (A \ F) := by tauto_set
    exact (measure_mono sub).trans_lt ((measure_union_le _ _).trans_lt
      ((ENNReal.add_lt_add r l).trans_eq (ENNReal.add_halves ε)))
  exact ⟨fun A h => all A h.measurableSet,fun _ h => all _ h.1.compl,
    fun _ h => all _ (.iUnion fun n => (h n).1)⟩
end Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes1.Boxes
