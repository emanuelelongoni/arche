import Mathlib
import Arche.Lessons.LebesgueMeasure.Existence
import Arche.Lessons.LebesgueMeasure.Unique

open MeasureTheory Set Function
open scoped ENNReal
namespace Arche.Lessons.LebesgueMeasure.LowDimension

open Metric
open scoped NNReal
variable {m : ℕ}
local notation "V" => Fin m → ℝ

private lemma cubes {W : Set V} (ho : IsOpen W) :
    ∃ C : Set (Set V), C.Countable ∧ W = ⋃₀ C ∧
      ∀ K ∈ C, K ⊆ W ∧ Convex ℝ K ∧ IsCompact K := by
  choose r hr sub using fun x : W => nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds x.property)
  obtain ⟨t,ct,cover⟩ := (HereditarilyLindelofSpace.isLindelof W).elim_countable_subcover
    (fun x : W => ball x.val (r x)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  refine ⟨(fun x : W => closedBall x.val (r x)) '' t,ct.image _,?_,?_⟩
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cover hx)
      exact mem_sUnion.mpr ⟨_,⟨y,hy,rfl⟩,ball_subset_closedBall hxy⟩
    · apply sUnion_subset
      rintro _ ⟨x,_,rfl⟩
      exact sub x
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨sub x,convex_closedBall _ _,isCompact_closedBall _ _⟩

-- Identify null sets for Mathlib volume with null sets for the box infimum.
private lemma cheapBoxes {s : Set V} (hs : volume s = 0) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ t : ℕ → Set V, (∀ i, Existence.Box (t i)) ∧ s ⊆ ⋃ i, t i ∧
      (∑' i, volume (t i)) < ε := by
  obtain ⟨inf,boxes,_,⟨μ,val,tr⟩,_⟩ := Existence.existence (n := m)
  have inv : μ.IsAddLeftInvariant := by
    constructor
    intro v
    ext E hE
    rw [Measure.map_apply (by fun_prop) hE,tr]
  have unit : μ (Unique.Q (Fin m)) = 1 := by
    rw [val _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      boxes _ (fun i => ⟨ordConnected_Ico,bddBelow_Ico,bddAbove_Ico⟩)]
    simp
  have eq := Unique.unique μ (by simp [unit])
  rw [unit,one_smul] at eq
  have z : Existence.outer s = 0 := by
    apply measure_mono_null (subset_toMeasurable volume s)
    rw [← val _ (measurableSet_toMeasurable _ _),eq,measure_toMeasurable,hs]
  have lt : Existence.outer s < ε := z.trans_lt (pos_iff_ne_zero.mpr he)
  rw [inf] at lt
  simpa only [iInf_lt_iff,exists_prop] using lt

private lemma cover {s : Set V} {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ (t : Set V) (r : V → ℝ), t.Countable ∧ t ⊆ s ∧ (∀ x ∈ t, 0 < r x) ∧
      s ⊆ ⋃ x ∈ t, closedBall x (r x) ∧
      (∑' x : t, volume (closedBall x.val (r x))) ≤ volume s + ε := by
  apply Besicovitch.exists_closedBall_covering_tsum_measure_le volume he (fun _ => Ioi 0) s
  intro _ _ δ hδ
  exact ⟨δ/2,half_pos hδ,half_pos hδ,half_lt_self hδ⟩

private lemma localNull {F : V → V} {K N : Set V} (hN : volume N = 0)
    {L : ℝ≥0} (hL : LipschitzOnWith L F K) : volume (F '' (N ∩ K)) = 0 := by
  let C := ENNReal.ofReal ((2 * (L:ℝ)) ^ Fintype.card (Fin m))
  have bound (s : Set V) (hs : s ⊆ K) {ε : ℝ≥0∞} (he : ε ≠ 0) :
      volume (F '' s) ≤ C * (volume s + ε) := by
    obtain ⟨t,r,ct,sub,pos,cov,cost⟩ := cover (s := s) he
    have := ct.to_subtype
    let B (x : t) := closedBall (F x) (L * (2 * r x))
    have incl : F '' s ⊆ ⋃ x : t, B x := by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (cov hy)
      refine mem_iUnion.mpr ⟨⟨x,hx⟩,(hL.dist_le_mul y (hs hy) x (hs (sub hx))).trans ?_⟩
      exact mul_le_mul_of_nonneg_left ((mem_closedBall.mp hxy).trans (by linarith [pos x hx])) L.coe_nonneg
    have size (x : t) : volume (B x) = C * volume (closedBall x.val (r x)) := by
      have hp := pos x x.property
      unfold B C
      rw [Real.volume_pi_closedBall _ (by positivity),Real.volume_pi_closedBall _ hp.le,
        ← ENNReal.ofReal_mul (by positivity),← mul_pow]
      ring_nf
    refine (measure_mono incl).trans ((measure_iUnion_le B).trans ?_)
    simp_rw [size,ENNReal.tsum_mul_left]
    exact mul_le_mul_right cost _
  have small (ε : ℝ≥0∞) (he : ε ≠ 0) : volume (F '' (N ∩ K)) ≤ C * (ε + ε) := by
    obtain ⟨t,_,cov,cost⟩ := cheapBoxes (s := N ∩ K)
      (measure_mono_null inter_subset_left hN) he
    obtain ⟨δ,pos,sum⟩ := ENNReal.exists_pos_sum_of_countable he ℕ
    let S (x : ℕ) := (N ∩ K) ∩ t x
    have incl : F '' (N ∩ K) ⊆ ⋃ x, F '' S x := by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hxy⟩ := mem_iUnion.mp (cov hy)
      exact mem_iUnion.mpr ⟨x,y,⟨hy,hxy⟩,rfl⟩
    refine (measure_mono incl).trans ((measure_iUnion_le _).trans ?_)
    refine (tsum_le_tsum (fun x => bound (S x) (fun _ h => h.1.2)
      (ENNReal.coe_ne_zero.mpr (pos x).ne'))).trans ?_
    rw [ENNReal.tsum_mul_left,tsum_add]
    exact mul_le_mul_right (add_le_add ((tsum_le_tsum fun _ =>
      measure_mono inter_subset_right).trans cost.le) sum.le) _
  rw [← nonpos_iff_eq_zero]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hp _
  let D := C + C + 1
  have hd : D ≠ 0 := by unfold D; positivity
  have ht : D ≠ ∞ := by unfold D C; finiteness
  refine (small (ε / D) (ENNReal.div_pos (by positivity) ht).ne').trans ?_
  rw [zero_add,mul_add,← add_mul]
  exact (mul_le_mul_left (show C + C ≤ D from le_self_add) _).trans
    (ENNReal.mul_div_cancel hd ht).le

private lemma nullImage {W N : Set V} (ho : IsOpen W) {F : V → V}
    (hf : ContDiffOn ℝ 1 F W) (sub : N ⊆ W) (hn : volume N = 0) : volume (F '' N) = 0 := by
  obtain ⟨C,ct,e,h⟩ := cubes ho
  have incl : F '' N ⊆ ⋃ K ∈ C, F '' (N ∩ K) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨K,hK,hxK⟩ := mem_sUnion.mp (e ▸ sub hx : x ∈ ⋃₀ C)
    exact mem_iUnion₂.mpr ⟨K,hK,x,⟨hx,hxK⟩,rfl⟩
  apply measure_mono_null incl
  apply (measure_biUnion_null_iff ct).mpr
  intro K hK
  obtain ⟨s,v,k⟩ := h K hK
  obtain ⟨_,hl⟩ := (hf.mono s).exists_lipschitzOnWith one_ne_zero v k
  exact localNull hn hl
private lemma plane (i : Fin m) : volume {x : V | x i = 0} = 0 := by
  let box (k : ℕ) := Set.univ.pi fun j : Fin m =>
    if j = i then {(0:ℝ)} else Icc (-(k:ℝ)) k
  have null (k : ℕ) : volume (box k) = 0 := by
    unfold box
    rw [volume_pi,Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  apply measure_mono_null _ (measure_iUnion_null null)
  intro x hx
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  refine mem_iUnion.mpr ⟨k,fun j _ => ?_⟩
  dsimp only
  split
  · next e => subst j; exact hx
  · exact abs_le.mp ((norm_le_pi_norm x j).trans hk.le)


/-- x.ana.lebesgue.low-dimension.solution. Extend constantly in the extra
coordinates and apply the cube estimate to the zero slice. -/
theorem low {n : ℕ} (_hn : 1 ≤ n) (hm : n < m) {U : Set (Fin n → ℝ)}
    (ho : IsOpen U) {f : (Fin n → ℝ) → V} (hf : ContDiffOn ℝ 1 f U) :
    MeasurableSet (f '' U) ∧ volume (f '' U) = 0 := by
  let p : (V) → Fin n → ℝ := fun y i => y (i.castLE hm.le)
  let z : (Fin n → ℝ) → V := fun x j => if h : j.val < n then x ⟨j,h⟩ else 0
  have pz (x) : p (z x) = x := by ext i; simp [p,z,i.isLt]
  let W := p ⁻¹' U
  have op : IsOpen W := ho.preimage (by unfold p; fun_prop)
  have extF : ContDiffOn ℝ 1 (f ∘ p) W :=
    hf.comp (by unfold p; fun_prop) (fun _ hx => hx)
  have sub : z '' U ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    simpa [W,pz] using hx
  have hn : volume (z '' U) = 0 := by
    apply measure_mono_null _ (plane (m := m) ⟨n,hm⟩)
    rintro _ ⟨x,_,rfl⟩
    simp [z]
  have eq : (f ∘ p) '' (z '' U) = f '' U := by
    rw [image_image]
    simp [pz]
  have null := nullImage op extF sub hn
  rw [eq] at null
  refine ⟨?_,null⟩
  obtain ⟨C,ct,e,h⟩ := cubes ho
  rw [e,image_sUnion,sUnion_image]
  exact MeasurableSet.biUnion ct fun K hK =>
    ((h K hK).2.2.image_of_continuousOn (hf.continuousOn.mono (h K hK).1)).measurableSet

end Arche.Lessons.LebesgueMeasure.LowDimension
