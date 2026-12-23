import Mathlib
import Arche.Lessons.LebesgueMeasure.Unique

open MeasureTheory Set Function
open scoped ENNReal
namespace Arche.Lessons.LebesgueMeasure.LinearElementary

open Matrix Arche.Lessons.LebesgueMeasure.Unique
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "V" => ι → ℝ

def c (A : M) := volume (A.mulVec '' Q ι)

lemma factor (A : M) (h : A.det ≠ 0) (s : Set V) :
    volume (A.mulVec '' s) = c A * volume s := by
  let e := (LinearEquiv.ofBijective A.toLin'
    (by
      suffices hi : Injective A.toLin' from ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
      exact
      (mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h))))).toContinuousLinearEquiv
  let ν := Measure.map e.symm volume
  have val (t : Set V) : ν t = volume (A.mulVec '' t) := by
    change (Measure.map e.symm.toHomeomorph volume) t = _
    rw [e.symm.toHomeomorph.measurableEmbedding.map_apply]
    congr 1
    exact e.image_eq_preimage_symm t |>.symm
  have : ν.IsAddLeftInvariant := by
    constructor
    intro x
    unfold ν
    rw [Measure.map_map (by fun_prop) e.symm.continuous.measurable]
    have eq : (x + ·) ∘ e.symm = e.symm ∘ (e x + ·) := by ext; simp
    rw [eq, ← Measure.map_map e.symm.continuous.measurable (by fun_prop), map_add_left_eq_self]
  have fin : ν (Q ι) < ∞ := by
    rw [val]
    have sub : Q ι ⊆ Icc (0 : V) 1 := by
      intro x hx
      exact ⟨fun i => (hx i trivial).1,fun i => (hx i trivial).2.le⟩
    exact lt_of_le_of_lt (measure_mono (image_mono sub)) (isCompact_Icc.image e.continuous).measure_lt_top
  rw [← val, show c A = ν (Q ι) from (val _).symm]
  exact congrArg (fun m : Measure (V) => m s) (unique ν fin)

lemma cmul (A B : M) (h : A.det ≠ 0) : c (A * B) = c A * c B := by
  have eq : (A * B).mulVec = A.mulVec ∘ B.mulVec := by ext; simp [mulVec_mulVec]
  unfold c
  rw [eq, image_comp, factor A h]
  rfl

lemma diag (d : V) (h : (diagonal d).det ≠ 0) :
    c (diagonal d) = ENNReal.ofReal |(diagonal d).det| := by
  rw [det_diagonal] at *
  have nz : ∀ i, d i ≠ 0 := fun i hi => h (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have eq : (diagonal d).mulVec = Pi.map fun i => (d i * ·) := by
    ext x i
    simp [Pi.map, mulVec_diagonal]
  unfold c Q
  rw [eq, piMap_image_univ_pi, volume_pi, Measure.pi_pi, Finset.abs_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
  apply Finset.prod_congr rfl
  intro i _
  rcases (nz i).lt_or_gt with neg|pos
  · have e : (d i * ·) '' Ico (0:ℝ) 1 = Ioc (d i) 0 := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨by nlinarith [hx.2],mul_nonpos_of_nonpos_of_nonneg neg.le hx.1⟩
      · intro hy
        refine ⟨y / d i,⟨div_nonneg_of_nonpos hy.2 neg.le,?_⟩,mul_div_cancel₀ _ (nz i)⟩
        exact (div_lt_iff_of_neg neg).mpr (by simpa using hy.1)
    rw [e,Real.volume_Ioc,zero_sub,abs_of_neg neg]
  · have e : (d i * ·) '' Ico (0:ℝ) 1 = Ico 0 (d i) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨mul_nonneg pos.le hx.1,mul_lt_of_lt_one_right pos hx.2⟩
      · intro hy
        exact ⟨y / d i,⟨div_nonneg hy.1 pos.le,(div_lt_one pos).mpr hy.2⟩,
          mul_div_cancel₀ _ (nz i)⟩
    rw [e,Real.volume_Ico,sub_zero,abs_of_pos pos]

open scoped Pointwise Topology
lemma singular (A : M) (h : A.det = 0) : volume (range A.mulVec) = 0 := by
  let W := LinearMap.range A.toLin'
  have ne : W ≠ ⊤ := (LinearMap.range_lt_top_of_det_eq_zero
    (by simpa using h : LinearMap.det A.toLin' = 0)).ne
  obtain ⟨e,he⟩ : ∃ e, e ∉ W := by simpa [Submodule.eq_top_iff'] using ne
  let a := fun n : ℕ => 1 / ((n:ℝ)+1)
  have bd := Metric.isBounded_range_of_tendsto _
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e)
  change volume (W : Set V) = 0
  apply Measure.addHaar_eq_zero_of_disjoint_translates volume (fun n => a n • e) bd _
    W.isClosed_of_finiteDimensional.measurableSet
  intro m n hmn
  simp only [Function.onFun, singleton_add, image_add_left, disjoint_left, mem_preimage,
    SetLike.mem_coe]
  intro y hm hn
  have diff : (a n - a m) • e ∈ W := by
    convert W.sub_mem hm hn using 1
    rw [sub_smul]; abel
  have nz : a n - a m ≠ 0 := by simp [a, one_div, Ne, sub_eq_zero, hmn.symm]
  exact he (by simpa [smul_smul,nz] using W.smul_mem (a n - a m)⁻¹ diff)
-- Swaps are redundant for diagonal-transvection induction, but the
-- elementary-matrix argument also computes this generator directly.
lemma permutation (σ : Equiv.Perm ι) : c (σ.permMatrix ℝ) = 1 := by
  have inv : (σ.permMatrix ℝ).mulVec '' Q ι = Q ι := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [permMatrix_mulVec]
      exact fun i _ => hx (σ i) trivial
    · intro y hy
      refine ⟨y ∘ σ.symm,fun i _ => hy (σ.symm i) trivial,?_⟩
      rw [permMatrix_mulVec]
      ext; simp
  rw [c,inv]
  simp [Q,Real.volume_pi_Ico]

private lemma shear (i j : ι) (hij : i ≠ j) :
    c (transvection i j (1:ℝ)) = 1 := by
  let S := transvection i j (1:ℝ)
  let v : V := Pi.single i 1
  let L := {y ∈ Q ι | y i < y j}
  let H := {y ∈ Q ι | y j ≤ y i}
  have mq : MeasurableSet (Q ι) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have mh : MeasurableSet H := mq.inter (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))
  have part : L ∪ H = Q ι := by unfold L H; ext; simp; grind
  have dis : Disjoint L H := disjoint_left.2 fun _ a b => (not_lt.mpr b.2) a.2
  have cut : S.mulVec '' Q ι = (v + ·) '' L ∪ H := by
    ext y
    have eq : y ∈ S.mulVec '' Q ι ↔
        (∀ k, k ≠ i → y k ∈ Ico (0:ℝ) 1) ∧ y j ≤ y i ∧ y i < y j + 1 := by
      constructor
      · rintro ⟨x,hx,rfl⟩
        have hi := hx i trivial
        simp only [mem_Ico] at hi
        refine ⟨fun k hk => ?_, ?_⟩
        · simpa [S,transvection,add_mulVec,single_mulVec,hk] using hx k trivial
        · simp [S,transvection,add_mulVec,single_mulVec,hij.symm]; constructor <;> linarith
      · rintro ⟨hy,a,b⟩
        refine ⟨update y i (y i - y j), ?_, ?_⟩
        · intro k _
          by_cases hk : k = i
          · subst k; simp only [update_self,mem_Ico]; constructor <;> linarith
          · simpa [hk] using hy k hk
        · ext k
          by_cases hk : k = i <;> simp [S,transvection,add_mulVec,single_mulVec,hk,hij.symm]
    rw [eq, image_add_left]
    have vi : (-v + y) i = y i - 1 := by simp [v,sub_eq_add_neg,add_comm]
    have vk (k : ι) (hk : k ≠ i) : (-v + y) k = y k := by simp [v,hk]
    constructor
    · rintro ⟨hy,a,b⟩
      have hj := hy j hij.symm
      simp only [mem_Ico] at hj
      by_cases h : y i < 1
      · right
        refine ⟨fun k _ => ?_,a⟩
        by_cases hk : k = i
        · subst k; exact ⟨hj.1.trans a,h⟩
        exact hy k hk
      · left
        change -v + y ∈ L
        refine ⟨fun k _ => ?_, by rw [vi,vk j hij.symm]; linarith⟩
        by_cases hk : k = i
        · subst k; rw [vi,mem_Ico]; constructor <;> linarith
        rw [vk k hk]; exact hy k hk
    · rintro (hl|hh)
      · change -v + y ∈ L at hl
        have a := hl.1 i trivial
        have b := hl.2
        have d := hl.1 j trivial
        rw [vi,mem_Ico] at a
        rw [vi,vk j hij.symm] at b
        rw [vk j hij.symm,mem_Ico] at d
        exact ⟨fun k hk => vk k hk ▸ hl.1 k trivial,by linarith,by linarith⟩
      · exact ⟨fun k _ => hh.1 k trivial,hh.2,
          (hh.1 i trivial).2.trans_le (le_add_of_nonneg_left (hh.1 j trivial).1)
          ⟩
  have dj : Disjoint ((v + ·) '' L) H := by
    apply disjoint_left.2
    rintro _ ⟨x,hx,rfl⟩ hy
    have a := (hy.1 i trivial).2
    simp [v] at a
    exact (not_lt.mpr (hx.1 i trivial).1) a
  change volume (S.mulVec '' Q ι) = 1
  rw [cut,measure_union dj mh,image_add_left,measure_preimage_add,← measure_union dis mh,part]
  simp [Q,Real.volume_pi_Ico]
private lemma trans (i j : ι) (hij : i ≠ j) (a : ℝ) :
    c (transvection i j a) = 1 := by
  by_cases z : a = 0
  · subst a
    simp [c,transvection,Q,Real.volume_pi_Ico]
  let d : V := fun k => if k = i then a else 1
  have hd : (diagonal d).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by unfold d; split <;> simp [z]
  have eq : transvection i j a * diagonal d = diagonal d * transvection i j 1 := by
    simp only [transvection,add_mul,mul_add,one_mul,mul_one]
    congr 1
    ext k l
    by_cases hk : k = i <;> by_cases hl : l = j <;>
      simp [mul_diagonal,single_apply,hk,hl,d,hij.symm] <;> grind
  have e := congrArg c eq
  rw [cmul _ _ (by simp [det_transvection_of_ne i j hij]),cmul _ _ hd,shear i j hij,
    diag d hd,mul_one] at e
  apply (ENNReal.mul_left_inj (c := ENNReal.ofReal |(diagonal d).det|)
    (by positivity) ENNReal.ofReal_ne_top).mp
  simpa using e

/-- ana.lebesgue.linear.proof-by-elementary-matrices. Compute the multiplier
on diagonal matrices and shears, and use disjoint translates for singular maps. -/
theorem elementary (A : M) :
    (A.det ≠ 0 → ∀ E : Set V, MeasurableSet E →
      volume (A.mulVec '' E) = ENNReal.ofReal |A.det| * volume E) ∧
    (A.det = 0 → volume (range A.mulVec) = 0) := by
  refine ⟨fun h E _ => ?_, singular A⟩
  rw [factor A h]
  suffices H : c A = ENNReal.ofReal |A.det| by rw [H]
  apply diagonal_transvection_induction_of_det_ne_zero _ A h
  · exact diag
  · rintro ⟨i,j,hij,a⟩
    change c (transvection i j a) = ENNReal.ofReal |(transvection i j a).det|
    simp [trans i j hij,det_transvection_of_ne i j hij]
  · intro B C hb _ hB hC
    rw [cmul B C hb,hB,hC,det_mul,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]

end
end Arche.Lessons.LebesgueMeasure.LinearElementary
