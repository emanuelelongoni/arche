import Mathlib

open Set MeasureTheory
open scoped ENNReal

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes1.Coin

abbrev Ω := ℕ → Fin 2
abbrev Word (k : ℕ) := (Finset.range k) → Fin 2

def take (k : ℕ) (x : Ω) : Word k := fun i => x i.val

def Simple (A : Set Ω) := ∃ k, ∃ B : Finset (Word k), A = take k ⁻¹' (B : Set (Word k))

lemma clopen {A : Set Ω} (h : Simple A) : IsClopen A := by
  obtain ⟨k,B,rfl⟩ := h
  have c : Continuous (take k) := continuous_pi fun i => continuous_apply i.val
  exact ⟨(isClosed_discrete _).preimage c,(isOpen_discrete _).preimage c⟩

theorem finite (A : ℕ → Set Ω) (hs : ∀ n, Simple (A n))
    (hd : Pairwise (Function.onFun Disjoint A)) (hu : Simple (⋃ n, A n)) :
    {n | (A n).Nonempty}.Finite := by
  obtain ⟨s,h⟩ := (clopen hu).1.isCompact.elim_finite_subcover A
    (fun n => (clopen (hs n)).2) (Subset.refl _)
  refine s.finite_toSet.subset ?_
  rintro i ⟨x,hx⟩
  obtain ⟨j,hj'⟩ := mem_iUnion.mp (h (mem_iUnion_of_mem i hx))
  obtain ⟨hj,hjx⟩ := mem_iUnion.mp hj'
  have e : i = j := by
    by_contra ne
    exact disjoint_left.mp (hd ne) hx hjx
  exact e.symm ▸ hj

def ν : Measure (Fin 2) := (2:ℝ≥0∞)⁻¹ • Measure.count
instance : IsProbabilityMeasure ν := by
  constructor
  simp [ν,Measure.count_univ,ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

def law : Measure Ω := Measure.infinitePi fun _ : ℕ => ν

lemma generated : MeasurableSpace.generateFrom {A | Simple A} =
    (inferInstance : MeasurableSpace Ω) := by
  classical
  refine le_antisymm (MeasurableSpace.generateFrom_le
    (fun A h => (clopen h).1.measurableSet)) ?_
  unfold Ω MeasurableSpace.pi
  apply iSup_le
  intro n A h
  obtain ⟨B,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp h
  apply MeasurableSpace.measurableSet_generateFrom
  let i : Finset.range (n+1) := ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  refine ⟨n+1, Finset.univ.filter (fun w => w i ∈ B),?_⟩
  ext x
  simp [take,i]

lemma price (k : ℕ) (B : Finset (Word k)) :
    law (take k ⁻¹' (B : Set (Word k))) = (B.card:ℝ≥0∞) / 2^k := by
  have m : Measurable (take k) := Measurable.of_eval fun i => measurable_pi_apply i.val
  have e : law.map (take k) = Measure.pi (fun _ : Finset.range k => ν) :=
    Measure.infinitePi_map_restrict (fun _ : ℕ => ν)
  rw [← Measure.map_apply m B.measurableSet,e]
  have hd : (B : Set (Word k)).PairwiseDisjoint (fun w => ({w} : Set (Word k))) :=
    fun _ _ _ _ h => disjoint_singleton.mpr h
  have a := measure_biUnion_finset (μ := Measure.pi (fun _ : Finset.range k => ν))
    hd (fun _ _ => measurableSet_singleton _)
  have eq : (⋃ w ∈ B, ({w} : Set (Word k))) = (B : Set (Word k)) := by ext; simp
  rw [eq] at a
  rw [a]
  simp only [Measure.pi_singleton]
  simp [ν,div_eq_mul_inv,ENNReal.inv_pow]

theorem certificate : (type_of% finite) ∧
    MeasurableSpace.generateFrom {A | Simple A} = (inferInstance : MeasurableSpace Ω) ∧
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ ∀ (k : ℕ) (B : Finset (Word k)),
      μ (take k ⁻¹' (B : Set (Word k))) = (B.card:ℝ≥0∞) / 2^k :=
  ⟨finite,generated,law,by unfold law; infer_instance,price⟩

end Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes1.Coin
end
