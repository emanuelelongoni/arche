import Arche.Lessons.Fractals.Projections
import Arche.Lessons.Fractals.Triangle
import Arche.Lessons.Fractals.Cantor

open MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal NNReal
open Arche.Lessons.Fractals Projections SelfSimilar
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Shadow

theorem large :
    IsCompact Triangle.square ∧
    dimH Triangle.square = ENNReal.ofReal (Real.log 4 / Real.log 3) ∧
    1 < dimH Triangle.square ∧ p 0 '' Triangle.square = cantorSet ∧
    dimH (p 0 '' Triangle.square) = ENNReal.ofReal (Real.log 2 / Real.log 3) ∧
    dimH (p 0 '' Triangle.square) < 1 := by
  have image : p 0 '' Triangle.square = cantorSet := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [p] using hx 0
    · intro h
      exact ⟨WithLp.toLp 2 (fun _ => t),fun _ => h,by simp [p]⟩
  refine ⟨?_,Triangle.square_dim,?_,image,by rw [image]; exact Cantor.cantor.2.2,?_⟩
  · have cc : IsCompact (Set.pi (univ : Set (Fin 2)) (fun _ => cantorSet)) :=
      isCompact_univ_pi fun _ => Metric.isCompact_of_isClosed_isBounded isClosed_cantorSet
        (isCompact_Icc.isBounded.subset cantorSet_subset_unitInterval)
    convert cc.image (show Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) from
      PiLp.continuous_toLp 2 _) using 1
    ext x
    simp [Triangle.square, Set.mem_pi, Set.mem_image]
    exact ⟨fun h => ⟨x.ofLp,h,rfl⟩,by rintro ⟨y,h,rfl⟩; exact h⟩
  · rw [Triangle.square_dim, ENNReal.one_lt_ofReal, lt_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [image,Cantor.cantor.2.2, ENNReal.ofReal_lt_one, div_lt_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)

lemma halfSet : ∃ K : Set ℝ, IsCompact K ∧ K.Nonempty ∧ dimH K = 1/2 := by
  let S : Bool → ℝ → ℝ := fun i x => (x + if i then 3 else 0) / 4
  have sim : ∀ i x y, dist (S i x) (S i y) = (1/4:ℝ) * dist x y := by
    intro i x y
    rw [Real.dist_eq, Real.dist_eq, ← abs_of_pos (by norm_num : 0 < (1:ℝ)/4), ← abs_mul]
    congr 1
    unfold S
    ring
  have incl : ∀ i, MapsTo (S i) (Ioo 0 1) (Ioo 0 1) := by
    rintro i x ⟨a,b⟩
    cases i <;> simp [S] <;> constructor <;> linarith
  have dis : ∀ i j, i ≠ j → Disjoint (S i '' Ioo 0 1) (S j '' Ioo 0 1) := by
    intro i j h
    rw [disjoint_left]
    rintro _ ⟨x,⟨a,b⟩,rfl⟩ ⟨y,⟨c,d⟩,e⟩
    cases i <;> cases j <;> simp [S] at h e <;> linarith
  have H := selfSimilar (r := fun _ => 1/4) (fun _ => by norm_num)
    (fun _ => by norm_num) sim _ isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
      (isBounded_Ioo _ _) incl dis
  obtain ⟨K,⟨c,n,e⟩,_⟩ := H.1
  have eq : ∑ _j : Bool, (1/4 : ℝ) ^ (1/2 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, ← Real.sqrt_eq_rpow]
    norm_num [Real.sqrt_div]
  refine ⟨K,c,n,?_⟩
  rw [(H.2.2 K c n e _ eq).2.2, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem sure :
    (∀ E : Set Plane, IsClosed E → Bornology.IsBounded E → dimH E = 1/2 →
      (∀ᵐ θ ∂volume.restrict (Ico 0 Real.pi), dimH (p θ '' E) = 1/2) ∧
      (∀ θ, dimH (p θ '' E) ≤ 1/2) ∧ (∀ θ, volume (p θ '' E) = 0)) ∧
    ∃ E : Set Plane, IsClosed E ∧ Bornology.IsBounded E ∧ dimH E = 1/2 ∧
      p 0 '' E = {0} ∧ dimH (p 0 '' E) ≠ 1/2 := by
  constructor
  · intro E c b d
    have lt : (1:ℝ≥0∞)/2 < 1 := by norm_num
    have ub (θ : ℝ) := ((p_lipschitz θ).dimH_image_le E).trans_eq d
    refine ⟨?_,ub,fun θ => ?_⟩
    · simpa [d,min_eq_left lt.le] using marstrand (Metric.isCompact_of_isClosed_isBounded c b)
    · have h := hausdorffMeasure_of_dimH_lt (d := (1:ℝ≥0))
        (show dimH (p θ '' E) < ↑(1:ℝ≥0) by simpa using (ub θ).trans_lt lt)
      simpa [hausdorffMeasure_real] using h
  · obtain ⟨K,c,⟨x,hx⟩,d⟩ := halfSet
    let f : ℝ → Plane := PiLp.single (β := fun _ : Fin 2 => ℝ) 2 1
    have iso : Isometry f := fun a b => PiLp.edist_single_same 2 (fun _ : Fin 2 => ℝ) 1 a b
    have im : p 0 '' (f '' K) = {0} := by
      ext y
      constructor
      · rintro ⟨_,⟨t,_,rfl⟩,rfl⟩
        simp [p,f]
      · rintro rfl
        exact ⟨f x,⟨x,hx,rfl⟩, by simp [p,f]⟩
    have cp := c.image iso.continuous
    refine ⟨_,cp.isClosed,cp.isBounded,(iso.dimH_image K).trans d,im,?_⟩
    rw [im,dimH_singleton]
    exact (ENNReal.div_pos one_ne_zero (by finiteness)).ne

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Shadow
