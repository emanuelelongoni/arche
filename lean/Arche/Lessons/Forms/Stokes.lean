import Mathlib
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Arche.Lessons.Forms.Stokes

abbrev X (n : ℕ) := Fin n → ℝ
abbrev J := Icc (0:ℝ) 1
def box (n : ℕ) : Set (X n) := univ.pi (fun _ => J)
abbrev μ (n : ℕ) : Measure (X n) := Measure.pi (fun _ => volume.restrict J)
variable {n : ℕ}
def basis (i : Fin n) : X n := Pi.single i 1
def ins (i : Fin (n+1)) (t : ℝ) (y : X n) : X (n+1) :=
  i.insertNth (α := fun _ => ℝ) t y

lemma restr : μ n = (Measure.pi (fun _ => (volume : Measure ℝ))).restrict (box n) :=
  (Measure.restrict_pi_pi _ _).symm

lemma integrable {g : X n → ℝ} (h : ContinuousOn g (box n)) : Integrable g (μ n) := by
  rw [restr]
  exact h.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

lemma inside (i : Fin (n+1)) {t : ℝ} {y : X n} (ht : t ∈ J) (hy : y ∈ box n) :
    ins i t y ∈ box (n+1) := by
  intro j _
  cases j using i.succAboveCases with
  | x => simpa [ins] using ht
  | p k => simpa [ins] using hy k (mem_univ k)

lemma tangent (i : Fin (n+1)) (y : X n) (t : ℝ) :
    HasDerivAt (fun u => ins i u y) (basis i) t := by
  apply hasDerivAt_pi.mpr
  intro j
  cases j using i.succAboveCases with
  | x => simpa [ins,basis] using hasDerivAt_id' t
  | p k => simpa [ins,basis,Pi.single_apply,Fin.succAbove_ne] using hasDerivAt_const t (y k)

def part (i : Fin (n+1)) (g : X (n+1) → ℝ) (x : X (n+1)) :=
  fderiv ℝ g x (basis i)

lemma pc (i : Fin (n+1)) (g : X (n+1) → ℝ)
    (hg : ∀ x ∈ box (n+1), ContDiffAt ℝ ∞ g x) :
    ContinuousOn (part i g) (box (n+1)) := fun x hx =>
  (((hg x hx).fderiv_right (m := 1) (by simp)).continuousAt.clm_apply
    continuousAt_const).continuousWithinAt

lemma integrate (i : Fin (n+1)) (g : X (n+1) → ℝ)
    (hg : ∀ x ∈ box (n+1), ContDiffAt ℝ ∞ g x) :
    (∫ x, part i g x ∂μ _) =
      (∫ y, g (ins i 1 y) ∂μ n) - ∫ y, g (ins i 0 y) ∂μ n := by
  have mp := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ)
    (fun _ => volume.restrict J) i).symm
  have hc := pc i g hg
  have hi := (mp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurableEmbedding (g := part i g)).mpr (integrable hc)
  have face (t : ℝ) (ht : t ∈ J) : Integrable (fun y => g (ins i t y)) (μ n) := by
    apply integrable
    have c : Continuous (ins i t) :=
      Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id
    exact fun y hy => ((hg _ (inside i ht hy)).continuousAt.comp c.continuousAt).continuousWithinAt
  unfold Function.comp at hi
  unfold μ at face ⊢
  rw [← mp.integral_comp' (part i g), integral_prod_symm _ hi,
    ← integral_sub (face 1 (right_mem_Icc.mpr zero_le_one)) (face 0 (left_mem_Icc.mpr zero_le_one))]
  have hμ := restr (n := n)
  unfold μ at hμ
  rw [hμ]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  intro y hy
  change (∫ t in J, part i g (ins i t y)) = g (ins i 1 y) - g (ins i 0 y)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (ins i t y))
  · rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((hg _ (inside i ht hy)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (tangent i y t)
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact hc.comp (fun t _ => (tangent i y t).continuousAt.continuousWithinAt)
      (fun _ ht => inside i ht hy)


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E → E [⋀^Fin k]→L[ℝ] ℝ

def coeff (W : Form E n) (c : X (n+1) → E) (i : Fin (n+1)) (x : X (n+1)) :=
  W (c x) (fun j => fderiv ℝ c x (basis (i.succAbove j)))

lemma smooth (W : Form E n) (c : X (n+1) → E) (i : Fin (n+1)) (x : X (n+1))
    (hw : ContDiffAt ℝ ∞ W (c x)) (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (coeff W c i) x := by
  let L : (E [⋀^Fin n]→L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have v : ContDiffAt ℝ ∞ (fun x j => fderiv ℝ c x (basis (i.succAbove j))) x :=
    contDiffAt_pi.mpr fun j =>
      (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (L.flipMultilinear.contDiff.contDiffAt.comp x v).clm_apply (hw.comp x hc)

def density (W : Form E n) (c : X n → E) (x : X n) :=
  W (c x) (fun j => fderiv ℝ c x (basis j))

lemma expand (W : Form E n) (c : X (n+1) → E) (x : X (n+1))
    (hw : ContDiffAt ℝ ∞ W (c x)) (hc : ContDiffAt ℝ ∞ c x) :
    density (extDeriv W) c x = ∑ i : Fin (n+1), (-1:ℝ)^i.val * part i (coeff W c i) x := by
  have hp := extDeriv_pullback (hw.differentiableAt (by simp)) hc (by simp)
  have hd := ((hw.comp x hc).differentiableAt (by simp)).continuousAlternatingMapCompContinuousLinearMap
    ((hc.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
  change ((extDeriv W (c x)).compContinuousLinearMap (fderiv ℝ c x)) basis = _
  simp only [Function.comp_apply] at hd
  rw [← hp, extDeriv_apply hd]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl


def linearFace (i : Fin (n+1)) : X n →L[ℝ] X (n+1) :=
  ContinuousLinearMap.pi (i.insertNth (α := fun _ => X n →L[ℝ] ℝ) 0
    (fun j => ContinuousLinearMap.proj j))

lemma faceDeriv (i : Fin (n+1)) (t : ℝ) (y : X n) :
    HasFDerivAt (ins i t) (linearFace i) y := by
  apply hasFDerivAt_pi.mpr
  intro j
  cases j using i.succAboveCases with
  | x => simpa [ins,linearFace] using (hasFDerivAt_const (𝕜 := ℝ) t y)
  | p k =>
    simp [ins]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt (x := y)

lemma keep (i : Fin (n+1)) (k : Fin n) : linearFace i (basis k) = basis (i.succAbove k) := by
  ext j
  cases j using i.succAboveCases with
  | x => simp [linearFace,basis,Ne.symm (i.succAbove_ne k)]
  | p j => simp [linearFace,basis,Pi.single_apply,i.succAbove_right_injective.eq_iff]

def cube (W : Form E n) (c : X n → E) := ∫ x, density W c x ∂μ n

lemma faceValue (W : Form E n) (c : X (n+1) → E)
    (hc : ∀ x ∈ box (n+1), ContDiffAt ℝ ∞ c x) (i : Fin (n+1)) (t : ℝ) (ht : t ∈ J) :
    (∫ y, coeff W c i (ins i t y) ∂μ n) = cube W (c ∘ ins i t) := by
  unfold cube
  rw [restr]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  intro y hy
  have h := ((hc _ (inside i ht hy)).differentiableAt (by simp)).hasFDerivAt.comp y (faceDeriv i t y)
  simp only [density,coeff,h.fderiv,ContinuousLinearMap.comp_apply,keep,Function.comp_apply]

/-- ana.forms.stokes.proof. Integrate the signed coordinate derivatives, then identify the faces. -/
theorem stokes (W : Form E n) (c : X (n+1) → E)
    (hw : ∀ x ∈ box (n+1), ContDiffAt ℝ ∞ W (c x))
    (hc : ∀ x ∈ box (n+1), ContDiffAt ℝ ∞ c x) :
    cube (extDeriv W) c = ∑ i : Fin (n+1), (-1:ℝ)^i.val *
      (cube W (c ∘ ins i 1) - cube W (c ∘ ins i 0)) := by
  have sm (i : Fin (n+1)) (x) (hx : x ∈ box (n+1)) := smooth W c i x (hw x hx) (hc x hx)
  have ex : cube (extDeriv W) c =
      ∫ x, ∑ i : Fin (n+1), (-1:ℝ)^i.val * part i (coeff W c i) x ∂μ (n+1) := by
    unfold cube
    rw [restr]
    exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      fun x hx => expand W c x (hw x hx) (hc x hx)
  rw [ex, integral_finsetSum _ (fun i _ => (integrable (pc i _ (sm i))).const_mul ((-1:ℝ)^i.val))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, integrate i _ (sm i), faceValue W c hc i 1 (right_mem_Icc.mpr zero_le_one),
    faceValue W c hc i 0 (left_mem_Icc.mpr zero_le_one)]

end Arche.Lessons.Forms.Stokes
