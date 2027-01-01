import Mathlib

open Set MeasureTheory

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove2.Covers

noncomputable section

def time (k j : ℤ) : Set ℝ := Ico ((j : ℝ) * (2 : ℝ) ^ k) (((j : ℝ) + 1) * (2 : ℝ) ^ k)

structure Tile where
  level : ℤ
  spaceIndex : ℤ
  frequencyIndex : ℤ

def timeSet (t : Tile) : Set ℝ := time t.level t.spaceIndex
def frequency (t : Tile) : Set ℝ := time (-t.level) t.frequencyIndex
def region (t : Tile) : Set (ℝ × ℝ) := timeSet t ×ˢ frequency t

def target : Tile := ⟨2, 0, 4⟩
def first : Tile := ⟨0, 0, 1⟩
def second : Tile := ⟨0, 0, 0⟩
def third : Tile := ⟨0, 4, 1⟩
def fourth : Tile := ⟨1, 0, 1⟩

theorem three_tiles :
    (region first ∩ region target).Nonempty ∧ Disjoint (region second) (region target) ∧
    Disjoint (region third) (region target) ∧ Disjoint (region fourth) (region target) := by
  refine ⟨⟨(0,1), ?_⟩, ?_, ?_, ?_⟩
  · norm_num [region, timeSet, frequency, time, first, target, zpow_neg]
  · apply Set.disjoint_left.mpr
    rintro ⟨x, y⟩ ha hb
    norm_num [region, timeSet, frequency, time, second, target, zpow_neg] at ha hb
    linarith [ha.2.2, hb.2.1]
  · apply Set.disjoint_left.mpr
    rintro ⟨x, y⟩ ha hb
    norm_num [region, timeSet, frequency, time, third, target, zpow_neg] at ha hb
    linarith [ha.1.1, hb.1.2]
  · apply Set.disjoint_left.mpr
    rintro ⟨x, y⟩ ha hb
    norm_num [region, timeSet, frequency, time, fourth, target, zpow_neg] at ha hb
    linarith [ha.2.2, hb.2.1]

def width (t : Tile) : ℝ := (2 : ℝ) ^ t.level
def hits (E : Set ℝ) (ξ : ℝ → ℝ) (t : Tile) : Set ℝ :=
  E ∩ timeSet t ∩ ξ ⁻¹' frequency t

def QuarterCover {ι : Type*} (E : Set ℝ) (ξ : ℝ → ℝ) (t : ι → Tile) : Prop :=
  volume E = 3 ∧ (∀ i, MeasurableSet (hits E ξ (t i))) ∧
  (Pairwise fun i j => Disjoint (region (t i)) (region (t j))) ∧
  ∀ i, (1 / 4 : ℝ) * width (t i) ≤ volume.real (hits E ξ (t i))

theorem bound {ι : Type*} (E : Set ℝ) (ξ : ℝ → ℝ) (t : ι → Tile) (h : QuarterCover E ξ t) :
    Summable (fun i => width (t i)) ∧ (∑' i, width (t i)) ≤ 12 := by
  classical
  obtain ⟨hvol, hmeas, hpair, hmass⟩ := h
  have E_fin : volume E ≠ ⊤ := by simp [hvol]
  have hs (i : ι) : hits E ξ (t i) ⊆ E := fun _ hx => hx.1.1
  have hf (i : ι) : volume (hits E ξ (t i)) ≠ ⊤ := measure_ne_top_of_subset (hs i) E_fin
  have pd (i j : ι) (hne : i ≠ j) : Disjoint (hits E ξ (t i)) (hits E ξ (t j)) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have a : (x, ξ x) ∈ region (t i) := ⟨hx.1.2, hx.2⟩
    have b : (x, ξ x) ∈ region (t j) := ⟨hy.1.2, hy.2⟩
    exact Set.disjoint_left.mp (hpair hne) a b
  have finBound (s : Finset ι) : ∑ i ∈ s, width (t i) ≤ 12 := by
    have el : (1 / 4 : ℝ) * (∑ i ∈ s, width (t i)) ≤ volume.real E := by
      rw [Finset.mul_sum]
      apply (Finset.sum_le_sum fun i _ => hmass i).trans
      rw [← measureReal_biUnion_finset (μ := volume) (f := fun i => hits E ξ (t i))
        (fun i _ j _ hn => pd i j hn) (fun i _ => hmeas i) (fun i _ => hf i)]
      exact measureReal_mono (iUnion₂_subset fun i _ => hs i) E_fin
    rw [Measure.real, hvol] at el
    norm_num at el
    linarith
  have nn (i : ι) : 0 ≤ width (t i) := by unfold width; positivity
  exact ⟨summable_of_sum_le nn finBound, Real.tsum_le_of_sum_le nn finBound⟩

def sampleSet : Set ℝ := Ico 0 3
def sampleCut (x : ℝ) : ℝ := if x < 1 then 0 else if x < 2 then 1 else 2
def sampleTile (i : Fin 3) : Tile := ⟨2, 0, 4 * (i.val : ℤ)⟩

private theorem sample_time (i : Fin 3) : timeSet (sampleTile i) = Ico 0 4 := by
  norm_num [sampleTile, timeSet, time]

private theorem sample_freq (i : Fin 3) :
    frequency (sampleTile i) = Ico (i.val : ℝ) ((i.val : ℝ) + 1 / 4) := by
  fin_cases i <;> norm_num [sampleTile, frequency, time, zpow_neg]

private theorem sample_hits (i : Fin 3) :
    hits sampleSet sampleCut (sampleTile i) = Ico (i.val : ℝ) ((i.val : ℝ) + 1) := by
  ext x
  rw [hits, sample_time, sample_freq]
  fin_cases i <;> simp only [sampleSet, mem_inter_iff, mem_Ico, mem_preimage] <;> unfold sampleCut <;>
    split_ifs <;> norm_num at * <;> grind

private theorem example_attains : QuarterCover sampleSet sampleCut sampleTile ∧
    (∑' i : Fin 3, width (sampleTile i)) = 12 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [sampleSet, Real.volume_Ico]
  · intro i
    rw [sample_hits]
    exact measurableSet_Ico
  · intro i j hne
    refine Set.disjoint_left.mpr ?_
    rintro ⟨x,y⟩ ⟨_, hi⟩ ⟨_, hj⟩
    change y ∈ frequency (sampleTile i) at hi
    change y ∈ frequency (sampleTile j) at hj
    rw [sample_freq] at hi hj
    have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne hne' with h | h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      linarith [hi.2, hj.1]
    · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      linarith [hj.2, hi.1]
  · intro i
    rw [sample_hits, Real.volume_real_Ico]
    norm_num [width, sampleTile]
  · norm_num [width, sampleTile, tsum_fintype]

theorem how_long_together :
    (∀ {ι : Type u} (E : Set ℝ) (ξ : ℝ → ℝ) (t : ι → Tile), QuarterCover E ξ t →
      Summable (fun i => width (t i)) ∧ (∑' i, width (t i)) ≤ 12) ∧
    QuarterCover sampleSet sampleCut sampleTile ∧ (∑' i : Fin 3, width (sampleTile i)) = 12 :=
  ⟨bound, example_attains⟩

end

end Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove2.Covers
