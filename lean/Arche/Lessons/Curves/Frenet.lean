import Mathlib
import Arche.Lessons.Curves.Curvature

namespace Arche.Lessons.Curves.Frenet
open Set Matrix Metric
open scoped Matrix.Norms.Operator NNReal Topology
noncomputable section

abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def A (k τ : ℝ) : M := !![0,k,0; -k,0,τ; 0,-τ,0]
def Oriented (X : M) := X * Xᵀ = 1 ∧ X.det = 1
def trp : M →L[ℝ] M := (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap.toContinuousLinearMap

variable {a b L : ℝ} {F D : ℝ → M}
lemma transD {x : ℝ} {s : Set ℝ} {X : M} (h : HasDerivWithinAt F X s x) :
    HasDerivWithinAt (fun t => (F t)ᵀ) Xᵀ s x :=
  trp.hasFDerivAt.comp_hasDerivWithinAt x h

/-- geo.curves.frenet.proof, step 1. Differentiate the row Gram matrix, then
read the equations from the first row and the normal-binormal coefficient. -/
theorem equations (hL : 0 < L) (k : ℝ → ℝ)
    (hf : ∀ t ∈ Icc 0 L, Oriented (F t))
    (hd : ∀ t ∈ Icc 0 L, HasDerivWithinAt F (D t) (Icc 0 L) t)
    (cd : ContinuousOn D (Icc 0 L))
    (ht : ∀ t ∈ Icc 0 L, D t 0 = k t • F t 1) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 L) ∧ ∀ t ∈ Icc 0 L,
      τ t = D t 1 ⬝ᵥ F t 2 ∧ D t = A (k t) (τ t) * F t := by
  let B := fun t => D t * (F t)ᵀ
  have cf : ContinuousOn F (Icc 0 L) := fun t h => (hd t h).continuousWithinAt
  have cb : ContinuousOn B (Icc 0 L) := cd.mul (trp.continuous.comp_continuousOn cf)
  refine ⟨fun t => B t 1 2,?_,fun t h => ⟨rfl,?_⟩⟩
  · exact (show Continuous (fun X : M => X 1 2) by fun_prop).comp_continuousOn cb
  have hg := (hd t h).mul (transD (hd t h))
  have hz : HasDerivWithinAt (F * fun u => (F u)ᵀ) 0 (Icc 0 L) t :=
    (hasDerivWithinAt_const _ _ (1:M)).congr (fun u hu => (hf u hu).1) (hf t h).1
  have skew : B t + (B t)ᵀ = 0 := by
    unfold B
    rw [transpose_mul,transpose_transpose]
    exact (hg.derivWithin (uniqueDiffOn_Icc hL t h)).symm.trans (hz.derivWithin (uniqueDiffOn_Icc hL t h))
  have s (i j : Fin 3) : B t i j + B t j i = 0 := congrArg (fun X : M => X i j) skew
  have row (j : Fin 3) : B t 0 j = k t * (1:M) 1 j := by
    unfold B
    rw [← (hf t h).1,Matrix.mul_apply,Matrix.mul_apply]
    simp only [show ∀ i, D t 0 i = k t * F t 1 i from fun i => congrFun (ht t h) i,
      Finset.mul_sum,mul_assoc]
  have e : B t = A (k t) (B t 1 2) := by
    have r0 := row 0
    have r1 := row 1
    have r2 := row 2
    norm_num [one_apply] at r0 r1 r2
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A] <;>
      linarith [s 1 0,s 2 0,s 2 1,s 1 1,s 2 2]
  rw [← e]
  unfold B
  rw [Matrix.mul_assoc,mul_eq_one_comm.mp (hf t h).1,Matrix.mul_one]

def Sol (D F : ℝ → M) (a b : ℝ) := ∀ t ∈ Icc a b,
  HasDerivWithinAt F (D t * F t) (Icc a b) t

lemma preserve (hL : 0 < L) (sk : ∀ t ∈ Icc 0 L, (D t)ᵀ = -D t)
    (hf : Sol D F 0 L) (h0 : Oriented (F 0)) :
    ∀ t ∈ Icc 0 L, Oriented (F t) := by
  let G := fun t => (F t)ᵀ * F t
  have dg (t) (ht : t ∈ Icc 0 L) : HasDerivWithinAt G 0 (Icc 0 L) t := by
    have d := (transD (hf t ht)).mul (hf t ht)
    rw [transpose_mul,sk t ht,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,neg_add_cancel] at d
    exact d
  have gram (t) (ht : t ∈ Icc 0 L) : (F t)ᵀ * F t = 1 := by
    have e := (convex_Icc (0:ℝ) L).is_const_of_fderivWithin_eq_zero
      (fun x hx => (dg x hx).differentiableWithinAt)
      (fun x hx => ((dg x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hL x hx)).trans (by ext; simp; rfl))
      ht (left_mem_Icc.mpr hL.le)
    exact e.trans (mul_eq_one_comm.mp h0.1)
  have sq (t) (ht : t ∈ Icc 0 L) : (F t).det * (F t).det = 1 := by
    simpa [det_mul] using congrArg Matrix.det (gram t ht)
  have cf : ContinuousOn F (Icc 0 L) := fun x hx => (hf x hx).continuousWithinAt
  have cdet : ContinuousOn (fun t => (F t).det) (Icc 0 L) :=
    (show Continuous (fun X : M => X.det) by simp only [det_fin_three]; fun_prop).comp_continuousOn cf
  intro t ht
  refine ⟨mul_eq_one_comm.mp (gram t ht),?_⟩
  by_contra hn
  have neg : (F t).det < 0 := by rcases lt_or_gt_of_ne hn with h|h <;> nlinarith [sq t ht]
  obtain ⟨u,hu,he⟩ := isPreconnected_Icc.intermediate_value ht (left_mem_Icc.mpr hL.le)
    cdet (show (0:ℝ) ∈ Icc (F t).det (F 0).det from ⟨neg.le,by rw [h0.2]; norm_num⟩)
  nlinarith [sq u hu]

variable {K : ℝ≥0}

lemma lip (X : M) (hx : ‖X‖ ≤ K) : LipschitzWith K (fun Y : M => X * Y) := by
  apply LipschitzWith.of_dist_le_mul
  intro Y Z
  rw [dist_eq_norm,dist_eq_norm,← Matrix.mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

lemma localFrame (hab : a ≤ b) (cd : ContinuousOn D (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖D t‖ ≤ K) (small : 2*(K:ℝ)*(b-a) ≤ 1) (X : M) :
    ∃ F, F a = X ∧ Sol D F a b := by
  let R : ℝ≥0 := ‖X‖₊ + 1
  have pic : IsPicardLindelof (fun t Y => D t * Y) (⟨a,left_mem_Icc.mpr hab⟩ : Icc a b)
      X R 0 (2*K*R) K := by
    constructor
    · exact fun t ht => (lip _ (hK t ht)).lipschitzOnWith
    · exact fun Y _ => cd.mul continuousOn_const
    · intro t ht Y hy
      have h := dist_triangle Y X 0; rw [dist_zero_right,dist_zero_right] at h
      have hR : ‖X‖ ≤ (R:ℝ) := by simp [R]
      have hY : ‖Y‖ ≤ 2*(R:ℝ) := by linarith [mem_closedBall.mp hy]
      push_cast
      apply (norm_mul_le _ _).trans
      nlinarith [mul_le_mul (hK t ht) hY (norm_nonneg _) K.coe_nonneg]
    · simp only [sub_self,max_eq_left (sub_nonneg.mpr hab),NNReal.coe_zero,sub_zero]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right small R.coe_nonneg]
  exact pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma paste {m : ℝ} (l : a ≤ m) (r : m ≤ b) {G : ℝ → M}
    (fl : Sol D F a m) (fr : Sol D G m b) (e : G m = F m) :
    ∃ H, H a = F a ∧ Sol D H a b := by
  let H := fun t => if t ≤ m then F t else G t
  have el (x) (hx : x ∈ Icc a m) : H x = F x := ite_eq_left hx.2
  have er (x) (hx : x ∈ Icc m b) : H x = G x := by
    rcases hx.1.eq_or_lt with rfl|h
    · simp [H,e]
    exact ite_eq_right h.not_ge
  have dl : Sol D H a m := fun x hx => by
    rw [el x hx]
    exact (fl x hx).congr el (el x hx)
  have dr : Sol D H m b := fun x hx => by
    rw [er x hx]
    exact (fr x hx).congr er (er x hx)
  refine ⟨H,el a ⟨le_rfl,l⟩,fun x hx => ?_⟩
  rcases lt_trichotomy x m with h|rfl|h
  · apply (dl x ⟨hx.1,h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy hy'
    exact ⟨hy.1,le_of_lt hy'⟩
  · rw [← Icc_union_Icc_eq_Icc l r]
    exact (dl _ ⟨l,le_rfl⟩).union (dr _ ⟨le_rfl,r⟩)
  apply (dr x ⟨h.le,hx.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy hy'
  exact ⟨le_of_lt hy',hy.2⟩

lemma advance (n : ℕ) (hab : a ≤ b) (cd : ContinuousOn D (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖D t‖ ≤ K) (small : 2*(K:ℝ)*(b-a) ≤ 2^n) (X : M) :
    ∃ F, F a = X ∧ Sol D F a b := by
  induction n generalizing a b X with
  | zero => exact localFrame hab cd hK (by simpa using small) X
  | succ n ih =>
    let m := (a+b)/2
    have l : a ≤ m := by unfold m; linarith
    have r : m ≤ b := by unfold m; linarith
    have sl : Icc a m ⊆ Icc a b := Icc_subset_Icc le_rfl r
    have sr : Icc m b ⊆ Icc a b := Icc_subset_Icc l le_rfl
    rw [pow_succ] at small
    obtain ⟨F,hF,fl⟩ := ih l (cd.mono sl) (fun t h => hK t (sl h)) (by unfold m; linarith) X
    obtain ⟨G,hG,fr⟩ := ih r (cd.mono sr) (fun t h => hK t (sr h)) (by unfold m; linarith) (F m)
    obtain ⟨H,he,dh⟩ := paste l r fl fr hG
    exact ⟨H,he.trans hF,dh⟩

/-- geo.curves.frenet.proof, step 2. Bounded coefficients permit finitely many
Picard steps of equal length. The resulting frame remains positively oriented. -/
theorem frame (hL : 0 < L) (k τ : ℝ → ℝ) (ck : ContinuousOn k (Icc 0 L))
    (ct : ContinuousOn τ (Icc 0 L)) (X : M) (hx : Oriented X) :
    ∃ F, F 0 = X ∧ Sol (fun t => A (k t) (τ t)) F 0 L ∧
      (∀ t ∈ Icc 0 L, Oriented (F t)) ∧ ∀ G, G 0 = X →
      Sol (fun t => A (k t) (τ t)) G 0 L → EqOn G F (Icc 0 L) := by
  let B := fun t => A (k t) (τ t)
  have cb : ContinuousOn B (Icc 0 L) := by
    have e : B = fun t => k t • A 1 0 + τ t • A 0 1 := by
      funext t; ext i j; fin_cases i <;> fin_cases j <;> simp [B,A]
    rw [e]; exact (ck.smul continuousOn_const).add (ct.smul continuousOn_const)
  have sk (t) (_ : t ∈ Icc 0 L) : (B t)ᵀ = -B t := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B,A]
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn cb
  let C := R.toNNReal
  have bound (t) (ht : t ∈ Icc 0 L) : ‖B t‖ ≤ C := (hR t ht).trans (Real.le_coe_toNNReal R)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*(C:ℝ)*(L-0)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨F,hf,df⟩ := advance n hL.le cb bound hn.le X
  refine ⟨F,hf,df,preserve hL sk df (hf.symm ▸ hx),fun G hg dg => ?_⟩
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t Y => B t * Y) (s := fun _ => univ)
    (fun t ht => (lip _ (bound t (Ico_subset_Icc_self ht))).lipschitzOnWith)
    (fun t ht => (dg t ht).continuousWithinAt)
    (fun t ht => (dg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _) (fun t ht => (df t ht).continuousWithinAt)
    (fun t ht => (df t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _) (hg.trans hf.symm)


abbrev V := Fin 3 → ℝ
def row (i : Fin 3) : M →L[ℝ] V :=
  (show M →ₗ[ℝ] V from ⟨⟨fun X => X i,fun _ _ => rfl⟩,fun _ _ => rfl⟩).toContinuousLinearMap

lemma rows {X : M} (h : Oriented X) (i j : Fin 3) :
    X i ⬝ᵥ X j = (1:M) i j := congrArg (fun Y : M => Y i j) h.1

lemma crossRow {X : M} (h : Oriented X) : X 2 = crossProduct (X 0) (X 1) := by
  have he : Matrix.of ![X 0,X 1,X 2] = X := by ext i j; fin_cases i <;> rfl
  have det : X 2 ⬝ᵥ crossProduct (X 0) (X 1) = 1 := by
    rw [triple_product_permutation,triple_product_eq_det]
    exact (congrArg Matrix.det he).trans h.2
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,cross_dot_cross,
    dotProduct_comm (crossProduct _ _) (X 2),det]
  norm_num [rows h,one_apply]

def basis (T N : V) : M := Matrix.of ![T,N,crossProduct T N]

lemma orientedBasis {T N : V} (ht : T ⬝ᵥ T = 1) (hn : N ⬝ᵥ N = 1)
    (he : T ⬝ᵥ N = 0) : Oriented (basis T N) := by
  have hnt : N ⬝ᵥ T = 0 := (dotProduct_comm _ _).trans he
  have hb : crossProduct T N ⬝ᵥ crossProduct T N = 1 := by rw [cross_dot_cross,ht,hn,he]; ring
  have hbt := (dotProduct_comm (crossProduct T N) T).trans (dot_self_cross _ _)
  have hbn := (dotProduct_comm (crossProduct T N) N).trans (dot_cross_self _ _)
  constructor
  · ext i j
    change basis T N i ⬝ᵥ basis T N j = _
    fin_cases i <;> fin_cases j <;> norm_num [one_apply]
    · exact ht
    · exact he
    · exact dot_self_cross T N
    · exact hnt
    · exact hn
    · exact dot_cross_self T N
    · exact hbt
    · exact hbn
    exact hb
  exact (triple_product_eq_det T N (crossProduct T N)).symm.trans
    ((triple_product_permutation (crossProduct T N) T N).symm.trans hb)

def len (v : V) := Real.sqrt (v ⬝ᵥ v)

lemma perp {T : ℝ → V} {v : V} {t : ℝ} (hL : 0 < L) (ht : t ∈ Icc 0 L)
    (d : HasDerivWithinAt T v (Icc 0 L) t) (u : ∀ t ∈ Icc 0 L, T t ⬝ᵥ T t = 1) :
    T t ⬝ᵥ v = 0 := by
  have di := hasDerivWithinAt_pi.mp d
  have dd : HasDerivWithinAt (fun x => T x ⬝ᵥ T x) (2 * (T t ⬝ᵥ v)) (Icc 0 L) t := by
    convert (((di 0).mul (di 0)).add ((di 1).mul (di 1))).add ((di 2).mul (di 2)) using 1
    · funext x; simp [dotProduct,Fin.sum_univ_succ]; ring
    simp [dotProduct,Fin.sum_univ_succ]; ring
  have dz : HasDerivWithinAt (fun x => T x ⬝ᵥ T x) 0 (Icc 0 L) t :=
    (hasDerivWithinAt_const _ _ (1:ℝ)).congr u (u _ ht)
  linarith [(dd.derivWithin (uniqueDiffOn_Icc hL t ht)).symm.trans
    (dz.derivWithin (uniqueDiffOn_Icc hL t ht))]

def natural (T W : ℝ → V) (x : ℝ) := basis (T x) ((len (W x))⁻¹ • W x)

/-- geo.curves.frenet.proof, step 1 applied to the velocity T and acceleration W
of a unit speed curve. -/
theorem forward (hL : 0 < L) (T W : ℝ → V)
    (dt : ∀ x ∈ Icc 0 L, HasDerivWithinAt T (W x) (Icc 0 L) x)
    (cw : ContDiffOn ℝ 1 W (Icc 0 L)) (hu : ∀ x ∈ Icc 0 L, T x ⬝ᵥ T x = 1)
    (hw : ∀ x ∈ Icc 0 L, W x ≠ 0) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 L) ∧
      Sol (fun x => A (len (W x)) (τ x)) (natural T W) 0 L ∧
      ∀ x ∈ Icc 0 L, Oriented (natural T W x) ∧
        τ x = derivWithin (natural T W) (Icc 0 L) x 1 ⬝ᵥ natural T W x 2 := by
  let k := fun x => len (W x)
  let N := fun x => (k x)⁻¹ • W x
  have pos (x) (hx : x ∈ Icc 0 L) : 0 < W x ⬝ᵥ W x :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)) (Ne.symm (mt dotProduct_self_eq_zero.mp (hw x hx)))
  have kp (x) (hx : x ∈ Icc 0 L) : 0 < k x := Real.sqrt_pos_of_pos (pos x hx)
  have orient (x) (hx : x ∈ Icc 0 L) : Oriented (natural T W x) := by
    apply orientedBasis (hu x hx)
    · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      change (k x)⁻¹ * ((k x)⁻¹ * _) = _
      have e : k x ^ 2 = W x ⬝ᵥ W x := Real.sq_sqrt (pos x hx).le
      have := kp x hx
      field_simp
      nlinarith
    rw [dotProduct_smul,perp hL hx (dt x hx) hu,smul_zero]
  have ud := uniqueDiffOn_Icc hL
  have ct : ContDiffOn ℝ 1 T (Icc 0 L) :=
    (contDiffOn_one_iff_derivWithin ud).mpr ⟨fun x hx => (dt x hx).differentiableWithinAt,
      cw.continuousOn.congr (fun x hx => (dt x hx).derivWithin (ud x hx))⟩
  have ck : ContDiffOn ℝ 1 k (Icc 0 L) := by
    apply ContDiffOn.sqrt _ (fun x hx => (pos x hx).ne')
    simp only [dotProduct, Fin.sum_univ_three]
    have w := contDiffOn_pi.mp cw
    exact (((w 0).mul (w 0)).add ((w 1).mul (w 1))).add ((w 2).mul (w 2))
  have cn : ContDiffOn ℝ 1 N (Icc 0 L) := (ck.inv (fun x hx => (kp x hx).ne')).smul cw
  have cb : ContDiffOn ℝ 1 (fun t => crossProduct (T t) (N t)) (Icc 0 L) := by
    have t := contDiffOn_pi.mp ct
    have n := contDiffOn_pi.mp cn
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact ((t 1).mul (n 2)).sub ((t 2).mul (n 1))
    · exact ((t 2).mul (n 0)).sub ((t 0).mul (n 2))
    exact ((t 0).mul (n 1)).sub ((t 1).mul (n 0))
  have cf : ContDiffOn ℝ 1 (natural T W) (Icc 0 L) := by
    have h : ContDiffOn ℝ 1 (fun t => ![T t,N t,crossProduct (T t) (N t)]) (Icc 0 L) := by
      apply contDiffOn_pi.mpr
      intro i
      fin_cases i
      · exact ct
      · exact cn
      exact cb
    exact (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn h
  let D := derivWithin (natural T W) (Icc 0 L)
  have df (x) (hx : x ∈ Icc 0 L) : HasDerivWithinAt (natural T W) (D x) (Icc 0 L) x :=
    (cf.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have first (x) (hx : x ∈ Icc 0 L) : D x 0 = k x • natural T W x 1 := by
    have d : HasDerivWithinAt T (D x 0) (Icc 0 L) x :=
      (row 0).hasFDerivAt.comp_hasDerivWithinAt x (df x hx)
    rw [← d.derivWithin (ud x hx),(dt x hx).derivWithin (ud x hx)]
    exact (smul_inv_smul₀ (kp x hx).ne' (W x)).symm
  obtain ⟨τ,hτ,he⟩ := equations hL k orient df (cf.continuousOn_derivWithin ud le_rfl) first
  refine ⟨τ,hτ,fun x hx => ?_,fun x hx => ⟨orient x hx,(he x hx).1⟩⟩
  exact (he x hx).2 ▸ df x hx


-- The two displayed derivatives and C¹ acceleration encode C³ on the interval.
def Realizes (L : ℝ) (k τ : ℝ → ℝ) (p : V) (X : M) (γ : ℝ → V) :=
  γ 0 = p ∧ ∃ T W : ℝ → V, natural T W 0 = X ∧ ContDiffOn ℝ 1 W (Icc 0 L) ∧
  ∀ x ∈ Icc 0 L, HasDerivWithinAt γ (T x) (Icc 0 L) x ∧
    HasDerivWithinAt T (W x) (Icc 0 L) x ∧ T x ⬝ᵥ T x = 1 ∧ W x ≠ 0 ∧
    len (W x) = k x ∧ derivWithin (natural T W) (Icc 0 L) x 1 ⬝ᵥ natural T W x 2 = τ x

lemma firstRow (k τ : ℝ) (X : M) : (A k τ * X) 0 = k • X 1 := by
  funext i
  simp [Matrix.mul_apply,Fin.sum_univ_three,A]

lemma torsion (k τ : ℝ) {X : M} (h : Oriented X) :
    (A k τ * X) 1 ⬝ᵥ X 2 = τ := by
  have e : (A k τ * X) 1 = (-k) • X 0 + τ • X 2 := by
    funext i
    simp [Matrix.mul_apply,Fin.sum_univ_three,A]
  rw [e,add_dotProduct,smul_dotProduct,smul_dotProduct,rows h,rows h]
  norm_num [one_apply]

/-- geo.curves.frenet.proof, step 3. Integrating the first row gives the unique
curve with the prescribed curvature, torsion, initial frame and initial position. -/
theorem reconstruct (hL : 0 < L) (k τ : ℝ → ℝ) (ck : ContDiffOn ℝ 1 k (Icc 0 L))
    (kp : ∀ t ∈ Icc 0 L, 0 < k t) (ct : ContinuousOn τ (Icc 0 L))
    (p : V) (X : M) (hx : Oriented X) :
    ∃ γ, Realizes L k τ p X γ ∧ ∀ δ, Realizes L k τ p X δ → EqOn δ γ (Icc 0 L) := by
  obtain ⟨F,h0,df,hf,uniq⟩ := frame hL k τ ck.continuousOn ct X hx
  let T := fun x => F x 0
  let N := fun x => F x 1
  let W := k • N
  have cf : ContinuousOn F (Icc 0 L) := fun x h => (df x h).continuousWithinAt
  have cT : ContinuousOn T (Icc 0 L) := (row 0).continuous.comp_continuousOn cf
  obtain ⟨γ,hg,dg⟩ := Curvature.primitive hL.le cT p
  have dT (x) (h : x ∈ Icc 0 L) : HasDerivWithinAt T (W x) (Icc 0 L) x := by
    change HasDerivWithinAt T (k x • F x 1) _ _
    rw [← firstRow (k x) (τ x)]
    exact (row 0).hasFDerivAt.comp_hasDerivWithinAt x (df x h)
  have length (x) (h : x ∈ Icc 0 L) : len (W x) = k x := by
    change Real.sqrt ((k x • F x 1) ⬝ᵥ (k x • F x 1)) = k x
    rw [smul_dotProduct,dotProduct_smul,rows (hf x h)]
    simp only [Matrix.one_apply_eq,smul_eq_mul,mul_one,← sq]
    exact Real.sqrt_sq (kp x h).le
  have e (x) (h : x ∈ Icc 0 L) : natural T W x = F x := by
    unfold natural
    rw [length x h,show W x = k x • N x from rfl,inv_smul_smul₀ (kp x h).ne']
    ext i j
    fin_cases i
    · rfl
    · rfl
    exact congrFun (crossRow (hf x h)).symm j
  have ca : ContinuousOn (fun t => A (k t) (τ t)) (Icc 0 L) := by
    have ea : (fun t => A (k t) (τ t)) = fun t => k t • A 1 0 + τ t • A 0 1 := by
      funext t; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [ea]
    exact (ck.continuousOn.smul continuousOn_const).add (ct.smul continuousOn_const)
  have cN : ContDiffOn ℝ 1 N (Icc 0 L) := by
    have d (x) (h : x ∈ Icc 0 L) := (row 1).hasFDerivAt.comp_hasDerivWithinAt x (df x h)
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hL)).mpr
    exact ⟨fun x h => (d x h).differentiableWithinAt,
      ((row 1).continuous.comp_continuousOn (ca.mul cf)).congr
        (fun x h => (d x h).derivWithin (uniqueDiffOn_Icc hL x h))⟩
  refine ⟨γ,⟨hg,T,W,(e 0 (left_mem_Icc.mpr hL.le)).trans h0,ck.smul cN,?_⟩,?_⟩
  · intro x h
    refine ⟨dg x h,dT x h,by simpa [T] using rows (hf x h) 0 0,?_,length x h,?_⟩
    · intro hz
      have hh := length x h
      simp [hz,len] at hh
      exact (kp x h).ne hh
    have de := ((df x h).congr e (e x h)).derivWithin (uniqueDiffOn_Icc hL x h)
    exact (congrArg₂ (fun Y Z : M => Y 1 ⬝ᵥ Z 2) de (e x h)).trans (torsion _ _ (hf x h))
  rintro δ ⟨hδ,U,Z,hu,cz,hd⟩ x h
  obtain ⟨σ,_,ds,es⟩ := forward hL U Z (fun t ht => (hd t ht).2.1) cz
    (fun t ht => (hd t ht).2.2.1) (fun t ht => (hd t ht).2.2.2.1)
  have sol : Sol (fun t => A (k t) (τ t)) (natural U Z) 0 L := by
    intro t ht
    have d := ds t ht
    dsimp only at d
    rw [(es t ht).2,(hd t ht).2.2.2.2.2,(hd t ht).2.2.2.2.1] at d
    exact d
  have du (t) (ht : t ∈ Icc 0 L) : HasDerivWithinAt δ (T t) (Icc 0 L) t := by
    unfold T
    rw [← uniq _ hu sol ht]
    exact (hd t ht).1
  rw [Curvature.formula cT du x h,Curvature.formula cT dg x h,hδ,hg]

end
end Arche.Lessons.Curves.Frenet
