import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.OuterMeasure

/-! The cover construction of ana.length.extension.proof. -/
namespace Arche.Lessons.Astra.AnaLengthAnalysis1.Extension

open MeasureTheory MeasurableSpace Set
open scoped ENNReal Function

variable {X : Type*} {C : Set (Set X)}

/-- Binary additivity follows by padding the pair with empty sets. -/
private lemma binary (hC : IsSetAlgebra C) (m : Set X → ℝ≥0∞) (m0 : m ∅ = 0)
    (add : ∀ f : ℕ → Set X, (∀ i, f i ∈ C) → (⋃ i, f i) ∈ C →
      Pairwise (Disjoint on f) → m (⋃ i, f i) = ∑' i, m (f i))
    {s t : Set X} (hs : s ∈ C) (ht : t ∈ C) (hd : Disjoint s t) :
    m (s ∪ t) = m s + m t := by
  let f : ℕ → Set X
    | 0 => s
    | 1 => t
    | _ + 2 => ∅
  have hf : ∀ i, f i ∈ C
    | 0 => hs
    | 1 => ht
    | _ + 2 => hC.empty_mem
  have hU : (⋃ i, f i) = s ∪ t := by
    rw [← union_iUnion_nat_succ, ← union_iUnion_nat_succ]
    simp [f]
  have hdis : Pairwise (Disjoint on f) := by
    rintro (_|_|i) (_|_|j) hij <;> simp [f, Function.onFun, hd, hd.symm] at *
  have h := add f hf (hU.symm ▸ hC.union_mem hs ht) hdis
  rw [hU, tsum_eq_zero_add' CompleteLattice.summable,
    tsum_eq_zero_add' CompleteLattice.summable] at h
  simpa [f, m0] using h

/-- The extension is obtained by restricting the infimum of countable cover
costs. Only uniqueness needs a cover of finite prices. -/
theorem extension (hC : IsSetAlgebra C)
    (m : ∀ s ∈ C, ℝ≥0∞) (m0 : m ∅ hC.empty_mem = 0)
    (add : ∀ (f : ℕ → Set X) (hf : ∀ i, f i ∈ C) (hU : (⋃ i, f i) ∈ C),
      Pairwise (Disjoint on f) → m (⋃ i, f i) hU = ∑' i, m (f i) (hf i)) :
    letI : MeasurableSpace X := generateFrom C
    ∃ (M : OuterMeasure X) (μ : Measure X),
      (∀ T, M T = ⨅ (f : ℕ → Set X) (hf : ∀ i, f i ∈ C) (_ : T ⊆ ⋃ i, f i),
        ∑' i, m (f i) (hf i)) ∧
      (∀ s (hs : s ∈ C), M s = m s hs) ∧
      (∀ s ∈ C, ∀ T, M T = M (T ∩ s) + M (T \ s)) ∧
      (∀ s, MeasurableSet s → μ s = M s) ∧
      (∀ s (hs : s ∈ C), μ s = m s hs) ∧
      (∀ (B : ℕ → Set X) (hB : ∀ i, B i ∈ C), (⋃ i, B i) = univ →
        (∀ i, m (B i) (hB i) < ∞) →
        ∀ ν : Measure X, (∀ s (hs : s ∈ C), ν s = m s hs) → μ = ν) := by
  let : MeasurableSpace X := generateFrom C
  have h0 := (MeasureTheory.extend_eq m hC.empty_mem).trans m0
  have hAdd (f : ℕ → Set X) (hf : ∀ i, f i ∈ C) (hU : (⋃ i, f i) ∈ C)
      (hd : Pairwise (Disjoint on f)) :
      MeasureTheory.extend m (⋃ i, f i) = ∑' i, MeasureTheory.extend m (f i) := by
    rw [MeasureTheory.extend_eq m hU, add f hf hU hd]
    exact tsum_congr fun i => (MeasureTheory.extend_eq m (hf i)).symm
  let a := hC.isSetRing.addContent_of_union _ h0 (binary hC _ h0 hAdd)
  have ha (s : Set X) (hs : s ∈ C) : a s = m s hs := MeasureTheory.extend_eq m hs
  have htop (s : Set X) (hs : s ∉ C) : a s = ∞ := MeasureTheory.extend_eq_top m hs
  let M := OuterMeasure.ofFunction a addContent_empty
  have hsub : a.IsSigmaSubadditive := isSigmaSubadditive_of_addContent_iUnion_eq_tsum
    hC.isSetRing hAdd
  have hM (s : Set X) (hs : s ∈ C) : M s = m s hs :=
    (a.ofFunction_eq hC.isSetRing.isSetSemiring hsub htop hs).trans (ha s hs)
  have hcut : generateFrom C ≤ M.caratheodory := generateFrom_le fun _ hs =>
    a.isCaratheodory_ofFunction_of_mem hC.isSetRing.isSetSemiring htop hs
  let μ := M.toMeasure hcut
  have hμ (s : Set X) (hs : s ∈ C) : μ s = m s hs :=
    (toMeasure_apply M hcut (measurableSet_generateFrom hs)).trans (hM s hs)
  refine ⟨M, μ, ?_, hM, fun s hs => hcut s (measurableSet_generateFrom hs),
    fun _ hs => toMeasure_apply M hcut hs, hμ, ?_⟩
  · intro T
    refine (OuterMeasure.ofFunction_eq_iInf_mem a addContent_empty htop T).trans ?_
    exact iInf_congr fun f => iInf_congr fun hf =>
      iInf_congr fun _ => tsum_congr fun i => ha (f i) (hf i)
  · intro B hB hU hfin ν hν
    exact Measure.ext_of_generateFrom_of_iUnion C B rfl hC.isSetRing.isSetSemiring.isPiSystem
      hU hB (fun i => (hμ _ (hB i)).trans_lt (hfin i) |>.ne)
      fun s hs => (hμ s hs).trans (hν s hs).symm

end Arche.Lessons.Astra.AnaLengthAnalysis1.Extension
