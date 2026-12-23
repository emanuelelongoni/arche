import Mathlib
import Arche.Lessons.Inequalities.HoffmanWielandt
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
namespace Arche.Lessons.Inequalities.NumericalRange
open Module ComplexConjugate
open scoped InnerProductSpace
abbrev P := ℂ × ℝ
def sq (p : P) := ‖p.1‖^2 + p.2^2
def point (a b : ℂ) : P := (2 * conj a * b, ‖a‖^2 - ‖b‖^2)

private lemma sphere (a b : ℂ) (h : ‖a‖^2 + ‖b‖^2 = 1) : sq (point a b) = 1 := by
  simp [sq,point]
  nlinarith [congrArg (fun x : ℝ => x^2) h]

private lemma liftPoint (p : P) (h : sq p = 1) :
    ∃ a b : ℂ, ‖a‖^2 + ‖b‖^2 = 1 ∧ point a b = p := by
  obtain ⟨q,z⟩ := p
  change ‖q‖^2 + z^2 = 1 at h
  by_cases e : z = -1
  · have hq : q = 0 := norm_eq_zero.mp (by nlinarith)
    exact ⟨0,1,by simp,by simp [point,hq,e]⟩
  let r := Real.sqrt ((1+z)/2)
  have hr : r ^ 2 = (1+z)/2 := Real.sq_sqrt (by nlinarith [sq_nonneg ‖q‖])
  have rn : r ≠ 0 := by intro he; apply e; nlinarith
  let b := q / (2 * (r : ℂ))
  have a2 : ‖(r : ℂ)‖^2 = (1+z)/2 := by simpa using hr
  have b2 : ‖b‖^2 = (1-z)/2 := by
    unfold b
    rw [norm_div,div_pow,norm_mul,mul_pow,a2]
    norm_num
    apply (div_eq_iff (by nlinarith [sq_pos_of_ne_zero rn])).mpr
    nlinarith
  refine ⟨r,b,by linarith, Prod.ext ?_ ?_⟩
  · simp [point,b,mul_div_cancel₀ _ (show (2:ℂ)*r ≠ 0 by exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr rn))]
  · change ‖(r : ℂ)‖^2 - ‖b‖^2 = z
    linarith
set_option maxHeartbeats 600000 in
private lemma shadow (L : P →ₗ[ℝ] ℂ) (p : P) (h : sq p ≤ 1) :
    ∃ q, sq q = 1 ∧ L q = L p := by
  have rank := L.finrank_range_add_finrank_ker
  have small := (LinearMap.range L).finrank_le
  norm_num [P,Module.finrank_prod,Complex.finrank_real_complex] at rank small
  have : Nontrivial (LinearMap.ker L) := finrank_pos_iff.mp (by omega : 0 < finrank ℝ (LinearMap.ker L))
  obtain ⟨k,hk⟩ := exists_ne (0 : LinearMap.ker L)
  have pos : 0 < ‖(k : P)‖ := norm_pos_iff.mpr (fun e => hk (Subtype.ext e))
  let t := (2+‖p‖)/‖(k : P)‖
  have ht : 0 ≤ t := by unfold t; positivity
  let f := fun r : ℝ => sq (p + r • (k : P))
  have big : 1 ≤ f t := by
    by_contra! e
    let y := p + t • (k : P)
    have ey : ‖y.1‖^2 + y.2^2 < 1 := e
    have low : ‖y‖ ≤ 1 := by
      rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
      exact ⟨by nlinarith [sq_nonneg y.2],by constructor <;> nlinarith [sq_nonneg ‖y.1‖]⟩
    have tri := norm_sub_le y p
    rw [show y-p = t • (k : P) by unfold y; abel,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht,show t * ‖(k : P)‖ = 2+‖p‖ from div_mul_cancel₀ _ pos.ne'] at tri
    linarith
  have cont : Continuous (fun r : ℝ => p + r • (k : P)) := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc ht (show ContinuousOn f _ by
    exact ((cont.fst.norm.pow 2).add (cont.snd.pow 2)).continuousOn) (show (1:ℝ) ∈ Set.Icc (f 0) (f t) from
      ⟨by simpa [f] using h,big⟩)
  exact ⟨_,hr,by simp [show L (k : P) = 0 from k.property]⟩

private lemma ball (p q : P) (hp : sq p = 1) (hq : sq q = 1)
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s = 1) : sq (r • p + s • q) ≤ 1 := by
  have eq : sq (r • p + s • q) = r * sq p + s * sq q - r*s*sq (p-q) := by
    change ‖r • p.1 + s • q.1‖^2 + (r*p.2 + s*q.2)^2 = _
    simp only [sq,Prod.fst_sub,Prod.snd_sub,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.real_smul,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    rw [show s = 1-r by linarith]
    ring
  rw [eq,hp,hq,mul_one,mul_one,h]
  exact sub_le_self _ (mul_nonneg (mul_nonneg hr hs) (by unfold sq; positivity))

def picture (a b c d : ℂ) : P →ₗ[ℝ] ℂ where
  toFun p := (p.2 * (a-d) + p.1*b + conj p.1*c)/2
  map_add' x y := by simp; ring
  map_smul' r x := by simp [Complex.real_smul]; ring

private lemma formula (a b c d x y : ℂ) (h : ‖x‖^2+‖y‖^2 = 1) :
    conj x*(x*a+y*b)+conj y*(x*c+y*d) =
      (a+d)/2 + picture a b c d (point x y) := by
  have e : (‖x‖:ℂ)^2+(‖y‖:ℂ)^2 = 1 := by exact_mod_cast h
  simp only [picture,LinearMap.coe_mk,AddHom.coe_mk,point,Complex.ofReal_sub,
    Complex.ofReal_pow,map_mul, map_ofNat,starRingEnd_self_apply]
  have id (z : ℂ) : (‖z‖:ℂ)^2 = z*conj z := by rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.mul_conj]
  rw [id,id] at e ⊢
  linear_combination (a+d)/2 * e

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def W (A : End ℂ H) := {z : ℂ | ∃ v, ‖v‖ = 1 ∧ ⟪v,A v⟫_ℂ = z}

private lemma compressed (A : End ℂ H) (v w : H) :
    Convex ℝ {z : ℂ | ∃ x y : ℂ, ‖x‖^2+‖y‖^2 = 1 ∧
      ⟪x • v + y • w,A (x • v + y • w)⟫_ℂ = z} := by
  let L := picture ⟪v,A v⟫_ℂ ⟪v,A w⟫_ℂ ⟪w,A v⟫_ℂ ⟪w,A w⟫_ℂ
  let t := (⟪v,A v⟫_ℂ+⟪w,A w⟫_ℂ)/2
  have repr (x y : ℂ) (h : ‖x‖^2+‖y‖^2 = 1) :
      ⟪x • v + y • w,A (x • v + y • w)⟫_ℂ = t + L (point x y) := by
    rw [inner_add_left,inner_smul_left,inner_smul_left,map_add,map_smul,map_smul]
    simp only [inner_add_right,inner_smul_right]
    exact formula ⟪v,A v⟫_ℂ ⟪v,A w⟫_ℂ ⟪w,A v⟫_ℂ ⟪w,A w⟫_ℂ x y h
  rintro _ ⟨x,y,h,rfl⟩ _ ⟨u,b,g,rfl⟩ r s hr hs hrs
  obtain ⟨p,hp,he⟩ := shadow L _ (ball _ _ (sphere x y h) (sphere u b g) r s hr hs hrs)
  obtain ⟨a,c,ac,rfl⟩ := liftPoint p hp
  refine ⟨a,c,ac,?_⟩
  rw [repr _ _ ac,repr _ _ h,repr _ _ g,he,map_add,map_smul,map_smul,smul_add,smul_add]
  have e : r • t + s • t = t := by rw [← add_smul,hrs,one_smul]
  conv_lhs => lhs; rw [← e]
  abel

private lemma unit (v w : H) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (orth : ⟪v,w⟫_ℂ = 0) (x y : ℂ) :
    ‖x • v + y • w‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ)]
  simp [inner_smul_left,inner_smul_right,orth,norm_smul,hv,hw]

open NormedSpace
/-- lin.inequalities.numerical-range.proof, steps 1 and 2. -/
theorem convex (A : End ℂ H) : Convex ℝ (W A) := by
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ r s hr hs hrs
  let x := ⟪v,w⟫_ℂ
  let d := w - x • v
  by_cases hd : d = 0
  · have eq : w = x • v := sub_eq_zero.mp hd
    have hx : ‖x‖ = 1 := by simpa [eq,norm_smul,hv] using hw
    have same : ⟪w,A w⟫_ℂ = ⟪v,A v⟫_ℂ := by
      rw [eq,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,mul_comm (conj x) x,Complex.mul_conj,
        ← Complex.sq_norm,hx]
      simp
    rw [same,← add_smul,hrs,one_smul]
    exact ⟨v,hv,rfl⟩
  let := InnerProductSpace.rclikeToReal ℂ H
  let u := normalize d
  have hu : ‖u‖ = 1 := norm_normalize hd
  have orth : ⟪v,u⟫_ℂ = 0 := by
    have h : ⟪v,d⟫_ℂ = 0 := by
      simp [d, inner_sub_right, inner_smul_right,inner_self_eq_norm_sq_to_K,hv,x]
    unfold u NormedSpace.normalize
    rw [← Complex.coe_smul, inner_smul_right, h,mul_zero]
  have eq : x • v + (‖d‖ : ℂ) • u = w := by
    rw [Complex.coe_smul,norm_smul_normalize]
    unfold d
    abel
  have hxy := unit v u hv hu orth x (‖d‖ : ℂ)
  rw [eq,hw,one_pow] at hxy
  obtain ⟨a,b,hab,he⟩ := compressed A v u
    (show ∃ a b : ℂ, ‖a‖^2+‖b‖^2 = 1 ∧
      ⟪a • v + b • u,A (a • v + b • u)⟫_ℂ = ⟪v,A v⟫_ℂ from ⟨1,0,by simp,by simp⟩)
    (show ∃ a b : ℂ, ‖a‖^2+‖b‖^2 = 1 ∧
      ⟪a • v + b • u,A (a • v + b • u)⟫_ℂ = ⟪w,A w⟫_ℂ from ⟨x,‖d‖,hxy.symm,by rw [eq]⟩)
    hr hs hrs
  refine ⟨_,?_,he⟩
  nlinarith [unit v u hv hu orth a b,norm_nonneg (a • v + b • u)]

variable [FiniteDimensional ℂ H]
def eig (A : End ℂ H) := {z : ℂ | A.HasEigenvalue z}

/-- lin.inequalities.numerical-range.proof, compactness and eigenvalue inclusion. -/
theorem basic (A : End ℂ H) : IsCompact (W A) ∧ eig A ⊆ W A := by
  constructor
  · have c := continuous_id.inner (𝕜 := ℂ) A.continuous_of_finiteDimensional
    have e : W A = (fun x => ⟪x,A x⟫_ℂ) '' Metric.sphere (0:H) 1 := by
      ext z
      simp [W,Set.mem_image]
    rw [e]
    exact (isCompact_sphere _ _).image c
  · intro z hz
    obtain ⟨v,hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hz
    let u := (‖v‖:ℂ)⁻¹ • v
    have hu : ‖u‖ = 1 := by
      simp [u,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv.2)]
    have act : A u = z • u := by
      unfold u
      rw [map_smul,hv.apply_eq_smul,smul_comm]
    exact ⟨u,hu,by simp [act, inner_smul_right,inner_self_eq_norm_sq_to_K,hu]⟩

-- Every probability vector occurs as the squared coordinates in the eigenbasis.
omit [FiniteDimensional ℂ H] in
private lemma weights {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ v, ‖v‖ = 1 ∧ ∀ i, ‖⟪e i,v⟫_ℂ‖^2 = w i := by
  let c : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => (Real.sqrt (w i) : ℂ))
  let v := e.repr.symm c
  have act (i) : ‖⟪e i,v⟫_ℂ‖^2 = w i := by
    rw [← e.repr_apply_apply]
    simp [v,c,Real.sq_sqrt (hw i)]
  have norm := e.sum_sq_norm_inner_right v
  simp_rw [act,hs] at norm
  exact ⟨v,by nlinarith [norm_nonneg v],act⟩

/-- lin.inequalities.numerical-range.proof, the normal case. -/
theorem normal (A : End ℂ H) [IsStarNormal A] : W A = convexHull ℝ (eig A) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min (basic A).2 (convex A))
  obtain ⟨e,a,ha⟩ := HoffmanWielandt.spectral (stdOrthonormalBasis ℂ H) A
  rintro _ ⟨v,hv,rfl⟩
  let w := fun i => ‖⟪e i,v⟫_ℂ‖^2
  have mass : ∑ i, w i = 1 := by simp [w,e.sum_sq_norm_inner_right,hv]
  have repr : ⟪v,A v⟫_ℂ = ∑ i, w i • a i := by
    have ex : A v = ∑ i, A ((e.repr v i) • e i) := by rw [← map_sum,e.sum_repr]
    rw [ex,inner_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,ha,inner_smul_right,inner_smul_right,e.repr_apply_apply,
      ← inner_conj_symm (v) (e i)]
    simp [w,Complex.real_smul,Complex.sq_norm,← Complex.mul_conj,mul_assoc,mul_comm]
  rw [repr]
  apply (convex_convexHull ℝ _).sum_mem (fun i _ => sq_nonneg _) mass
  intro i _
  apply subset_convexHull ℝ _
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (show A.HasEigenvector (a i) (e i) from
      ⟨Module.End.mem_eigenspace_iff.mpr (ha i),e.orthonormal.ne_zero i⟩)

abbrev E := EuclideanSpace ℂ (Fin 2)
def J : Matrix (Fin 2) (Fin 2) ℂ := !![0,2;0,0]

/-- lin.inequalities.numerical-range.proof, the disc example. -/
theorem disk : W J.toEuclideanLin = Metric.closedBall (0:ℂ) 1 := by
  have val (v : E) : ⟪v,J.toEuclideanLin v⟫_ℂ = 2 * conj (v 0) * v 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct,J,
      dotProduct,Matrix.mulVec,Fin.sum_univ_two]
    ring
  ext q
  rw [Metric.mem_closedBall,dist_zero_right]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [val,norm_mul,norm_mul,Complex.norm_conj,show ‖(2:ℂ)‖ = 2 by norm_num]
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv,Fin.sum_univ_two] at h
    nlinarith [sq_nonneg (‖v 0‖-‖v 1‖)]
  · intro h
    have hp : sq (q,Real.sqrt (1-‖q‖^2)) = 1 := by
      simp only [sq, Real.sq_sqrt (by nlinarith [norm_nonneg q] : 0 ≤ 1-‖q‖^2)]
      ring
    obtain ⟨a,b,hab,e⟩ := liftPoint _ hp
    let v : E := WithLp.toLp 2 ![a,b]
    refine ⟨v,?_,?_⟩
    · have h2 : ‖v‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; exact hab
      nlinarith [norm_nonneg v]
    · rw [val]
      exact congrArg Prod.fst e

/-- lin.inequalities.numerical-range.proof, all conclusions including the two-dimensional example. -/
theorem numericalRange (A : End ℂ H) :
    Convex ℝ (W A) ∧ IsCompact (W A) ∧ eig A ⊆ W A ∧
    (IsStarNormal A → W A = convexHull ℝ (eig A)) ∧
    W J.toEuclideanLin = Metric.closedBall (0:ℂ) 1 :=
  ⟨convex A,(basic A).1,(basic A).2,fun _ => normal A,disk⟩
end Arche.Lessons.Inequalities.NumericalRange

