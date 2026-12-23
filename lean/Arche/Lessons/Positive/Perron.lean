import Mathlib
import Arche.Lessons.Positive.Powers

open Matrix Finset Filter Topology Module
namespace Arche.Lessons.Positive.Perron

variable {ι : Type} [Fintype ι]
variable (A : Matrix ι ι ℝ) (ha : ∀ i j, 0 < A i j)

include ha in
private lemma spread {x : ι → ℝ} (hx : 0 ≤ x) (hn : x ≠ 0) :
    ∀ i, 0 < (A *ᵥ x) i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  intro i
  exact sum_pos' (fun k _ => mul_nonneg (ha i k).le (hx k))
    ⟨j,mem_univ _,mul_pos (ha i j) (lt_of_le_of_ne (hx j) (Ne.symm hj))⟩

include ha in
private lemma monoA {x y : ι → ℝ} (h : x ≤ y) : A *ᵥ x ≤ A *ᵥ y :=
  fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (ha i j).le

variable [Nonempty ι]

private noncomputable def ratio (v : ι → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i => (A *ᵥ v) i / v i

include ha in
private lemma improve {x : ι → ℝ} {r : ℝ} (hle : r • x ≤ A *ᵥ x)
    (hne : A *ᵥ x ≠ r • x) (hw : ∀ i, 0 < (A *ᵥ x) i) :
    r < ratio A (A *ᵥ x) := by
  have hs := spread A ha (sub_nonneg.mpr hle) (sub_ne_zero.mpr hne)
  rw [mulVec_sub, mulVec_smul] at hs
  exact (lt_inf'_iff _).mpr fun i _ => (lt_div_iff₀ (hw i)).mpr (sub_pos.mp (hs i))

private lemma feasible {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    ratio A x • x ≤ A *ᵥ x :=
  fun i => (le_div_iff₀ (hx i)).mp (inf'_le (fun j => (A *ᵥ x) j / x j) (mem_univ i))

variable [DecidableEq ι]

include ha in
/-- lin.positive.perron.proof-by-a-best-ratio -/
theorem bestRatio : ∃ r : ℝ, 0 < r ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v := by
  -- Step 1. Maximize on the positive image of the simplex.
  let S := {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  let C := (A *ᵥ ·) '' S
  have compact : IsCompact S := by
    have closed : IsClosed S := (isClosed_Ici (a := (0 : ι → ℝ))).inter
      (isClosed_eq (show Continuous (fun x : ι → ℝ => ∑ j, x j) by fun_prop)
        continuous_const)
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) closed
    intro x hx
    exact ⟨hx.1, fun j => (single_le_sum (f := x) (fun k _ => hx.1 k)
      (mem_univ j)).trans_eq hx.2⟩
  have hc : IsCompact C := compact.image
    (show Continuous (A *ᵥ ·) by unfold mulVec dotProduct; fun_prop)
  let i := Classical.arbitrary ι
  have hn : S.Nonempty := ⟨Pi.single i 1, by simp [S, Pi.single_apply]; intro; split <;> simp⟩
  have pos : ∀ v ∈ C, ∀ j, 0 < v j := by
    rintro _ ⟨x,hx,rfl⟩
    exact spread A ha hx.1 (fun e => by simpa [e] using hx.2)
  have cont : ContinuousOn (ratio A) C := by
    have h := ContinuousOn.finset_inf' (f := fun j (x : ι → ℝ) => (A *ᵥ x) j / x j)
      (t := C) univ_nonempty (fun j _ => ContinuousOn.div
        (show ContinuousOn (fun x => (A *ᵥ x) j) C by unfold mulVec dotProduct; fun_prop) (by fun_prop) (fun x hx => (pos x hx j).ne'))
    convert h using 1
    ext x
    simp [ratio, Finset.inf'_apply]
  obtain ⟨v,hv,hm⟩ := hc.exists_isMaxOn (hn.image _) cont
  have best (x : ι → ℝ) (hx : 0 ≤ x) (hnx : x ≠ 0) (t : ℝ)
      (ht : t • x ≤ A *ᵥ x) : t ≤ ratio A v := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hnx
    have hs : 0 < ∑ k, x k := sum_pos' (fun k _ => hx k)
      ⟨j,mem_univ _,lt_of_le_of_ne (hx j) (Ne.symm hj)⟩
    let y := (∑ k, x k)⁻¹ • x
    have hy : y ∈ S := ⟨fun k => mul_nonneg (inv_pos.mpr hs).le (hx k),
      by simp [y, ← mul_sum, hs.ne']⟩
    have hcy : A *ᵥ y ∈ C := ⟨y,hy,rfl⟩
    have hty : t • y ≤ A *ᵥ y := by
      unfold y
      rw [smul_comm, mulVec_smul]
      exact fun k => mul_le_mul_of_nonneg_left (ht k) (inv_pos.mpr hs).le
    have h := monoA A ha hty
    rw [mulVec_smul] at h
    apply le_trans _ (hm hcy)
    exact (le_inf'_iff _ _).mpr fun k _ => (le_div_iff₀ (pos _ hcy k)).mpr (h k)
  -- Step 2. A nonzero residual would improve the ratio.
  have hp := pos v hv
  have hw := spread A ha (x := v) (fun j => (hp j).le)
    (fun e => (hp i).ne' (congrFun e i))
  have eq : A *ᵥ v = ratio A v • v := by
    by_contra he
    exact (improve A ha (feasible A hp) he hw).not_ge
      (best _ (fun j => (hw j).le) (fun e => (hw i).ne' (congrFun e i)) _
        (feasible A hw))
  refine ⟨_, ?_, v,hp,eq⟩
  exact pos_of_mul_pos_left (show 0 < ratio A v * v i from
    (hw i).trans_eq (congrFun eq i)) (hp i).le

open scoped Matrix.Norms.Operator
open Module.End

variable {n : ℕ} [NeZero n]
local notation "I" => Fin n

/-- lin.positive.perron.proof-by-the-spectral-radius -/
theorem byRadius (M : Matrix I I ℝ) (hp : ∀ i j, 0 < M i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ x : I → ℝ, (∀ i, 0 < x i) ∧ M *ᵥ x = r • x := by
  let C := M.map Complex.ofReal
  obtain ⟨μ,hμ,hmax⟩ := (spectrum.isCompact ℂ C).exists_isMaxOn
    (spectrum.nonempty C) continuous_norm.continuousOn
  rw [← Matrix.spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨z,hz⟩ := hμ.exists_hasEigenvector
  let r := ‖μ‖
  let x := fun i => ‖z i‖
  have xn : x ≠ 0 := by
    intro h
    exact hz.2 (funext fun i => norm_eq_zero.mp (congrFun h i))
  have xp : 0 ≤ x := fun _ => norm_nonneg _
  -- Step 1. Take absolute values in each row.
  have lower : r • x ≤ M *ᵥ x := by
    intro i
    change ‖μ‖ * ‖z i‖ ≤ ∑ j, M i j * ‖z j‖
    rw [← norm_mul, show μ * z i = ∑ j, (M i j : ℂ) * z j from
      (congrFun hz.apply_eq_smul i).symm]
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun j _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i j).le]
  -- Step 2. A strict improvement would persist under all normalized powers.
  let w := M *ᵥ x
  have hw := spread M hp xp xn
  have eq : w = r • x := by
    by_contra ne
    let t := ratio M w
    have ht : r < t := improve M hp lower ne hw
    have tp : 0 < t := (norm_nonneg μ).trans_lt ht
    have tw : t • w ≤ M *ᵥ w := feasible M hw
    have grow (k : ℕ) : t ^ k • w ≤ (M ^ k) *ᵥ w := by
      induction k with
      | zero => simp
      | succ k ih =>
        have a := monoA M hp ih
        rw [mulVec_smul, mulVec_mulVec w M (M ^ k), ← pow_succ'] at a
        rw [pow_succ, mul_smul]
        exact le_trans (fun j => mul_le_mul_of_nonneg_left (tw j) (pow_pos tp k).le) a
    let B := (t : ℂ)⁻¹ • C
    let W := fun i => (w i : ℂ)
    have formula (k : ℕ) (i : I) :
        ((B ^ k) *ᵥ W) i = (↑(((M ^ k) *ᵥ w) i) : ℂ) / (t : ℂ) ^ k := by
      unfold B C W
      rw [smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul, inv_pow, div_eq_mul_inv,
        mul_comm]
      have cast : (M.map Complex.ofReal) ^ k = (M ^ k).map Complex.ofReal := by
        induction k with
        | zero => ext; simp [Matrix.one_apply, apply_ite Complex.ofReal]
        | succ k ih =>
          rw [pow_succ, ih, pow_succ]
          ext
          simp [Matrix.mul_apply]
      rw [cast]
      simp [mulVec,dotProduct]
    have persist (k : ℕ) : w 0 ≤ (((B ^ k) *ᵥ W) 0).re := by
      rw [formula, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [le_div_iff₀ (pow_pos tp k), mul_comm]
      exact grow k 0
    have vanish := (Powers.nilpotentParts B).mpr (by
      intro a ha'
      rw [← Matrix.spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum] at ha'
      obtain ⟨y,hy⟩ := ha'.exists_hasEigenvector
      have cy : C.toLin' y = ((t : ℂ) * a) • y := by
        have h := hy.apply_eq_smul
        rw [Matrix.toLin'_apply, show B = _ from rfl, smul_mulVec] at h
        rw [mul_smul, ← h, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr tp.ne')]
        rfl
      have mem : (t : ℂ) * a ∈ spectrum ℂ C := by
        rw [← Matrix.spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum]
        exact hasEigenvalue_of_hasEigenvector (x := y) ⟨mem_eigenspace_iff.mpr cy, hy.2⟩
      have small : ‖(t : ℂ) * a‖ < t := lt_of_le_of_lt (hmax mem) ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg tp.le] at small
      exact lt_of_mul_lt_mul_left (small.trans_eq (mul_one t).symm) tp.le)
    have cont : Continuous (fun D : Matrix I I ℂ => ((D *ᵥ W) 0).re) := by
      unfold mulVec dotProduct
      fun_prop
    have lim := (cont.tendsto 0).comp vanish
    have bad := ge_of_tendsto lim (Eventually.of_forall persist)
    exact (hw 0).not_ge (by simpa [w] using bad)
  have pr : 0 < r := pos_of_mul_pos_left
    (show 0 < r * x 0 from (hw 0).trans_eq (congrFun eq 0)) (xp 0)
  exact ⟨r,pr,x,fun i => pos_of_mul_pos_right
    (show 0 < r * x i from (hw i).trans_eq (congrFun eq i)) pr.le,eq⟩

end Arche.Lessons.Positive.Perron
