import Mathlib

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.Staircase

open Real
noncomputable section

abbrev Bits := ℕ → Fin 2
def tern (u : Bits) (i : ℕ) : Fin 3 := if u i = 0 then 0 else 2
def posn (u : Bits) := ofDigits (tern u)

private lemma spanDigits {b : ℕ} [NeZero b] (u v : ℕ → Fin b) (k : ℕ)
    (h : ∀ i < k, u i = v i) :
    ofDigits u - ofDigits v ≤ ((u k : ℝ) - v k + 1) * ((b : ℝ)^(k+1))⁻¹ := by
  have eq : ∑ i ∈ Finset.range k, ofDigitsTerm u i =
      ∑ i ∈ Finset.range k, ofDigitsTerm v i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [ofDigitsTerm,h i (Finset.mem_range.mp hi)]
  rw [ofDigits_eq_sum_add_ofDigits u (k+1), ofDigits_eq_sum_add_ofDigits v (k+1),
    Finset.sum_range_succ, Finset.sum_range_succ, eq]
  have aux := sub_le_sub (ofDigits_le_one (fun i => u (i + (k+1))))
    (ofDigits_nonneg (fun i => v (i + (k+1))))
  have m := mul_le_mul_of_nonneg_left aux (show 0 ≤ ((b : ℝ)^(k+1))⁻¹ by positivity)
  unfold ofDigitsTerm
  linarith

private lemma ordered {u v : Bits} (h : posn u ≤ posn v) : ofDigits u ≤ ofDigits v := by
  classical
  by_cases eq : u = v
  · exact eq ▸ le_rfl
  have ne := Function.ne_iff.mp eq
  let k := Nat.find ne
  have same : ∀ i < k, u i = v i := fun i hi => not_not.mp (Nat.find_min ne hi)
  have diff : u k ≠ v k := Nat.find_spec ne
  have uk : u k = 0 := by
    by_contra hn
    have vk : v k = 0 := by omega
    have e := spanDigits (tern v) (tern u) k (fun i hi => by simp [tern,same i hi])
    norm_num [tern,hn,vk] at e
    unfold posn at h
    have p : 0 < ((3:ℝ)^(k+1))⁻¹ := by positivity
    linarith
  have vk : v k = 1 := by omega
  have e := spanDigits u v k same
  norm_num [uk,vk] at e
  linarith

def vals (x : ℝ) := ofDigits '' {u : Bits | posn u ≤ x}
def stair (x : ℝ) := sSup (vals x)

private lemma upper (x : ℝ) : 1 ∈ upperBounds (vals x) := by
  rintro _ ⟨u,_,rfl⟩
  exact ofDigits_le_one u

private lemma maximum {x : ℝ} (hx : 0 ≤ x) : stair x ∈ vals x := by
  have hc : Continuous posn := continuous_ofDigits.comp (continuous_pi fun i =>
    (show Continuous (fun j : Fin 2 => if j = 0 then (0 : Fin 3) else 2) from
      continuous_of_discreteTopology).comp (continuous_apply i))
  have cp : IsCompact (vals x) :=
    (isClosed_le hc continuous_const).isCompact.image continuous_ofDigits
  apply cp.sSup_mem
  refine ⟨_,fun _ => 0,?_,rfl⟩
  change posn (fun _ => 0) ≤ x
  simpa [posn,tern,ofDigits,ofDigitsTerm] using hx

private lemma atDigit (u : Bits) : stair (posn u) = ofDigits u := by
  apply le_antisymm
  · obtain ⟨v,hv,he⟩ := maximum (show 0 ≤ posn u from ofDigits_nonneg _)
    exact he ▸ ordered hv
  · exact le_csSup ⟨1,upper _⟩ (show ofDigits u ∈ vals (posn u) from ⟨u,le_refl (posn u),rfl⟩)

private lemma nullCantor : volume cantorSet = 0 := by
  let part (c : ℝ) := (fun x : ℝ => 3*x) ⁻¹' ((fun y => y + c) ⁻¹' cantorSet)
  have scale (c : ℝ) : volume.real (part c) = volume.real cantorSet / 3 := by
    unfold part
    rw [measureReal_def, Real.volume_preimage_mul_left (by norm_num),
      measure_preimage_add_right, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    norm_num [measureReal_def]
    ring
  have sub : cantorSet ⊆ part 0 ∪ part (-2) := by
    intro x hx
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · left
      change 3*(y/3)+0 ∈ cantorSet
      convert hy using 1
      ring
    · right
      change 3*((2+y)/3)+ -2 ∈ cantorSet
      convert hy using 1
      ring
  have h := measure_union_le (μ := volume) (part 0) (part (-2))
  have fin (c : ℝ) : volume (part c) ≠ ⊤ := by
    unfold part
    rw [Real.volume_preimage_mul_left (by norm_num),measure_preimage_add_right]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_cantorSet.measure_lt_top.ne
  have m := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin 0,fin (-2)⟩)
    ((measure_mono sub).trans h)
  rw [ENNReal.toReal_add (fin _) (fin _)] at m
  change volume.real cantorSet ≤ volume.real (part 0) + volume.real (part (-2)) at m
  rw [scale,scale] at m
  exact ((ENNReal.toReal_eq_zero_iff _).mp (show volume.real cantorSet = 0 by
    linarith [measureReal_nonneg (μ := volume) (s := cantorSet)])).resolve_right
      isCompact_cantorSet.measure_lt_top.ne

private lemma flat {x : ℝ} (hx : x ∉ cantorSet) : HasDerivAt stair 0 x := by
  obtain ⟨l,r,hx',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isClosed_cantorSet.isOpen_compl.mem_nhds hx)
  apply (hasDerivAt_const x (stair x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
  suffices vals y = vals x by simp [stair,this]
  unfold vals
  congr 1
  ext u
  have mem : posn u ∈ cantorSet := ofDigits_zero_two_sequence_mem_cantorSet
    (by intro i; unfold tern; split <;> decide)
  have out : posn u ∉ Ioo l r := fun h => hs h mem
  simp only [mem_ofPred_eq,mem_Ioo] at *
  grind

/-- ana.lebesgue.false-staircase.witness. The maximum over ternary codes. -/
theorem witness :
    ContinuousOn stair (Icc 0 1) ∧ MonotoneOn stair (Icc 0 1) ∧
    stair '' Icc 0 1 = Icc 0 1 ∧ stair 0 = 0 ∧ stair 1 = 1 ∧
    (∀ x ∉ cantorSet, HasDerivAt stair 0 x) ∧ (∀ᵐ x, HasDerivAt stair 0 x) ∧
    (∫ x in (0:ℝ)..1, deriv stair x) = 0 := by
  have mono : MonotoneOn stair (Icc 0 1) := by
    intro x hx y _ h
    obtain ⟨u,hu,he⟩ := maximum hx.1
    exact le_csSup ⟨1,upper y⟩ (show stair x ∈ vals y from
      ⟨u,le_trans (show posn u ≤ x from hu) h,he⟩)
  have maps : MapsTo stair (Icc 0 1) (Icc 0 1) := by
    intro x hx
    obtain ⟨u,_,he⟩ := maximum hx.1
    rw [← he]
    exact ⟨ofDigits_nonneg _,ofDigits_le_one _⟩
  have onto : SurjOn stair (Icc 0 1) (Icc 0 1) := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := ofDigits_SurjOn (b := 2) (by decide) hy
    exact ⟨posn u,⟨ofDigits_nonneg _,ofDigits_le_one _⟩,atDigit u⟩
  have cont : ContinuousOn stair (Icc 0 1) := by
    let F : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 := fun x => ⟨_,maps x.property⟩
    have mf : Monotone F := fun x y h => mono x.property y.property h
    have sf : Function.Surjective F := by
      intro y
      obtain ⟨x,hx,e⟩ := onto y.property
      exact ⟨⟨x,hx⟩,Subtype.ext e⟩
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_subtypeVal.comp (mf.continuous_of_surjective sf))
  have z := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have o := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨x,hx,ex⟩ := onto z
  obtain ⟨y,hy,ey⟩ := onto o
  have ae : ∀ᵐ x, HasDerivAt stair 0 x :=
    (show ∀ᵐ x, x ∉ cantorSet from ae_iff.mpr (by simpa using nullCantor)).mono
      fun _ h => flat h
  refine ⟨cont,mono,Subset.antisymm maps.image_subset onto,
    le_antisymm ((mono z hx hx.1).trans_eq ex) (maps z).1,
    le_antisymm (maps o).2 (ey.symm.trans_le (mono hy o hy.2)),fun _ => flat,ae,?_⟩
  have eq : deriv stair =ᵐ[volume] fun _ => 0 := ae.mono fun _ h => h.deriv
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_congr_ae (ae_restrict_of_ae eq)]
  simp

end
end Arche.Lessons.LebesgueMeasure.Staircase
