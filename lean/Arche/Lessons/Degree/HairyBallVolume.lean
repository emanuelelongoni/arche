import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic
import Arche.Lessons.Degree.HairyBallDegree

open Polynomial Set Metric Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise
namespace Arche.Lessons.Degree.HairyBallVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- top.degree.hairy-ball.proof-by-a-volume, step 1. Tangential projection preserves
nonvanishing under a perturbation smaller than the original length. -/
theorem projection {x v q : E} (hx : ‖x‖ = 1) (hv : ⟪v,x⟫ = 0)
    (hq : ‖q-v‖ < ‖v‖) :
    ⟪q - ⟪q,x⟫ • x,x⟫ = 0 ∧ q - ⟪q,x⟫ • x ≠ 0 := by
  constructor
  · simp [inner_sub_left, real_inner_smul_left,hx]
  intro hz
  have he := sub_eq_zero.mp hz
  have ort : ⟪q,v⟫ = 0 := by
    conv_lhs => lhs; rw [he]
    rw [real_inner_smul_left,real_inner_comm v x,hv,mul_zero]
  have lt := pow_lt_pow_left₀ hq (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [norm_sub_sq_real,ort] at lt
  nlinarith [sq_nonneg ‖q‖]

/-- top.degree.hairy-ball.proof-by-a-volume, step 2. Radial change and injectivity. -/
theorem move (A : Set E) (w : E → E) (L t : ℝ)
    (hw : ∀ x ∈ A, ⟪x,w x⟫ = 0 ∧ ‖w x‖ = ‖x‖)
    (hl : ∀ x ∈ A, ∀ y ∈ A, ‖w x - w y‖ ≤ L * ‖x-y‖)
    (ht : 0 ≤ t) (hs : t*L < 1) :
    InjOn (fun x => x + t • w x) A ∧
    ∀ x ∈ A, ‖x + t • w x‖ = Real.sqrt (1+t^2) * ‖x‖ := by
  constructor
  · intro x hx y hy he
    change x + t • w x = y + t • w y at he
    have eq : x-y = t • (w y - w x) := by
      rw [smul_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (t • w y)]; exact he)
    by_contra hn
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have h := congrArg norm eq
    rw [norm_smul,Real.norm_of_nonneg ht,norm_sub_rev (w y)] at h
    nlinarith [mul_le_mul_of_nonneg_left (hl x hx y hy) ht,
      mul_lt_mul_of_pos_right hs hp]
  · intro x hx
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_add_sq_real,
      real_inner_smul_right,(hw x hx).1,norm_smul,Real.norm_of_nonneg ht,
      (hw x hx).2,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring

private lemma order (p : ℂ[X]) (hp : p ≠ 0) (n : ℕ) :
    rootMultiplicity Complex.I (p^n) = n * rootMultiplicity Complex.I p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),ih,Nat.succ_mul]

/-- top.degree.hairy-ball.proof-by-a-volume, step 3. No polynomial can have the
required squared volume on any positive interval. -/
theorem impossibleVolume {m : ℕ} (hm : Even m) {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) :
    ¬ ∃ P : ℝ[X], ∀ t ∈ Ioo (0:ℝ) δ, (P.eval t)^2 = c^2 * (1+t^2)^(m+1) := by
  rintro ⟨P,hP⟩
  have eq : P^2 = C (c^2) * (1+X^2)^(m+1) := by
    apply eq_of_infinite_eval_eq
    exact (Set.Ioo_infinite hd).mono fun t ht => by simp [hP t ht]
  let i := Complex.I
  let Q : ℂ[X] := 1+X^2
  have fac : Q = (X-C i)*(X-C (-i)) := by
    rw [map_neg,sub_neg_eq_add,mul_comm,← sq_sub_sq,← map_pow]
    simp [Q,i,Complex.I_sq,add_comm]
  have nz : Q ≠ 0 := by
    rw [fac]; exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hi : i ≠ -i := by
    intro he
    have := congrArg Complex.im he
    norm_num [i] at this
  have one : rootMultiplicity i Q = 1 := by
    classical
    rw [fac,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
    rw [rootMultiplicity_X_sub_C_self,rootMultiplicity_X_sub_C,ite_eq_right hi,add_zero]
  have e : (P.map Complex.ofRealHom)^2 = C ((c:ℂ)^2) * Q^(m+1) := by
    simpa [Q] using congrArg (Polynomial.map Complex.ofRealHom) eq
  have cn : (c:ℂ)^2 ≠ 0 := by exact pow_ne_zero _ (by exact_mod_cast hc.ne')
  have pn : P.map Complex.ofRealHom ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide)] at e
    exact mul_ne_zero (C_ne_zero.mpr cn) (pow_ne_zero _ nz) e.symm
  have mult := congrArg (rootMultiplicity Complex.I) e
  rw [order _ pn,rootMultiplicity_C_mul cn,order _ nz,one,mul_one] at mult
  obtain ⟨k,hk⟩ := hm
  omega

/-- top.degree.hairy-ball.proof-by-a-volume, step 1. A smooth homogeneous field. -/
theorem smoothField [FiniteDimensional ℝ E] (v : sphere (0:E) 1 → E) (cv : Continuous v)
    (hv : ∀ x, ⟪v x, x.val⟫ = 0 ∧ v x ≠ 0) :
    ∃ w : E → E, ContDiffOn ℝ ∞ w {0}ᶜ ∧ ∀ x ≠ 0, ⟪x, w x⟫ = 0 ∧ ‖w x‖ = ‖x‖ := by
  classical
  let F : E → E := fun x => if h : x ∈ sphere (0:E) 1 then v ⟨x,h⟩ else 0
  have eF (x : sphere (0:E) 1) : F x = v x := dite_eq_left x.2
  have cF : ContinuousOn F (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact cv.congr fun x => (eF x).symm
  obtain ⟨μ,hμ,low⟩ : ∃ μ > 0, ∀ x ∈ sphere (0:E) 1, μ ≤ ‖F x‖ :=
    (isCompact_sphere (0:E) 1).exists_forall_le' cF.norm
      fun x hx => norm_pos_iff.mpr (by rw [eF ⟨x,hx⟩]; exact (hv _).2)
  obtain ⟨q,sq,cq⟩ := Degree.approx (isCompact_sphere (0:E) 1) cF hμ
  let u := fun x => q x - ⟪q x,x⟫ • x
  have su : ContDiff ℝ ∞ u := sq.sub ((sq.inner ℝ contDiff_id).smul contDiff_id)
  have hu (x : E) (hx : x ≠ 0) : ⟪u (‖x‖⁻¹ • x), x⟫ = 0 ∧ u (‖x‖⁻¹ • x) ≠ 0 := by
    have m : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by simp [norm_smul, hx]
    have p := projection (x := ‖x‖⁻¹ • x) (v := F (‖x‖⁻¹ • x)) (q := q (‖x‖⁻¹ • x)) (by simpa using m)
      (by rw [eF ⟨_,m⟩]; exact (hv _).1) ((cq _ m).trans_le (low _ m))
    refine ⟨?_,p.2⟩
    have := p.1
    rw [inner_smul_right] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  refine ⟨fun x => ‖x‖ • (‖u (‖x‖⁻¹ • x)‖⁻¹ • u (‖x‖⁻¹ • x)), ?_, fun x hx => ⟨?_,?_⟩⟩
  · intro x hx
    have n : ContDiffAt ℝ ∞ (fun x : E => ‖x‖) x := contDiffAt_norm ℝ hx
    have a : ContDiffAt ℝ ∞ (fun x : E => u (‖x‖⁻¹ • x)) x :=
      su.contDiffAt.comp x ((n.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)
    exact (n.smul (((a.norm ℝ (hu x hx).2).inv
      (norm_ne_zero_iff.mpr (hu x hx).2)).smul a)).contDiffWithinAt
  · rw [real_inner_comm, real_inner_smul_left, real_inner_smul_left, (hu x hx).1, mul_zero, mul_zero]
  · rw [norm_smul, norm_smul, norm_norm, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu x hx).2), mul_one]

/-- The open shell. -/
def shell (E : Type*) [NormedAddCommGroup E] (a b : ℝ) : Set E := {x | a < ‖x‖ ∧ ‖x‖ < b}

omit [InnerProductSpace ℝ E] in
lemma shell_open (a b : ℝ) : IsOpen (shell E a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma shell_connected (h : 1 < Module.rank ℝ E) {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected (shell E a b) := by
  have e : shell E a b = (fun p : ℝ × E => p.1 • p.2) '' (Ioo a b ×ˢ sphere (0:E) 1) := by
    ext x
    constructor
    · intro hx
      have n : ‖x‖ ≠ 0 := (ha.trans_lt hx.1).ne'
      exact ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, by simp [norm_smul, n]⟩, by simp [smul_smul, n]⟩
    · rintro ⟨⟨r,y⟩,⟨hr,hy⟩,rfl⟩
      have : ‖r • y‖ = r := by
        rw [norm_smul, mem_sphere_zero_iff_norm.mp hy, mul_one,
          Real.norm_of_nonneg (ha.trans hr.1.le)]
      change a < ‖r • y‖ ∧ ‖r • y‖ < b
      rw [this]; exact hr
  rw [e]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere h _ _)).image _
    (continuous_fst.smul continuous_snd).continuousOn

/-- top.degree.hairy-ball.proof-by-a-volume, step 2. For small times the shell `A` is moved
injectively onto the shell stretched by the factor `√(1+t²)`, with positive determinants. -/
theorem image [FiniteDimensional ℝ E] (hr : 1 < Module.rank ℝ E) {w : E → E}
    (sw : ContDiffOn ℝ ∞ w {0}ᶜ) (hw : ∀ x ≠ 0, ⟪x, w x⟫ = 0 ∧ ‖w x‖ = ‖x‖) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, InjOn (fun x => x + t • w x) (shell E 1 2) ∧
      (∀ x ∈ shell E 1 2, 0 < (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x).det) ∧
      (fun x => x + t • w x) '' shell E 1 2 = shell E (√(1+t^2)) (√(1+t^2) * 2) := by
  let K := closedBall (0:E) 2 \ ball 0 1
  have cK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have mK (x : E) : x ∈ K ↔ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
    simp only [K, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact and_comm
  have nK (x) (hx : x ∈ K) : x ≠ 0 := by
    rintro rfl
    have := ((mK 0).mp hx).1
    rw [norm_zero] at this; linarith
  have sK : shell E 1 2 ⊆ K := fun x hx => (mK x).mpr ⟨hx.1.le,hx.2.le⟩
  have dw (x : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ w x := (sw x hx).contDiffAt (isOpen_ne.mem_nhds hx)
  -- the Lipschitz bound on the closed shell
  obtain ⟨L,hL⟩ : ∃ L, LipschitzOnWith L w K := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cK
    intro x hx
    obtain ⟨C,U,hU,hC⟩ := ((dw x (nK x hx)).of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,hC⟩
  -- the determinants are positive for small times
  have pos : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, 0 < (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x).det := by
    apply cK.eventually_forall_of_forall_eventually
      (P := fun (t:ℝ) x => 0 < (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x).det)
    intro x hx
    have c : ContinuousAt (fun z : ℝ × E => (ContinuousLinearMap.id ℝ E + z.1 • fderiv ℝ w z.2).det)
        (0,x) := by
      apply ContinuousLinearMap.continuous_det.continuousAt.comp
      apply continuousAt_const.add
      apply continuousAt_fst.smul
      exact ((dw x (nK x hx)).fderiv_right (m := 0) (by norm_cast)).continuousAt.comp continuousAt_snd
    apply c.eventually (lt_mem_nhds _)
    simp [ContinuousLinearMap.det]
  obtain ⟨ε,hε,small⟩ := Metric.eventually_nhds_iff.mp pos
  refine ⟨min ε (L+1)⁻¹, by positivity, fun t ht => ?_⟩
  have t0 : 0 ≤ t := ht.1.le
  have tL : t * L < 1 := by
    have h := ht.2.trans_le (min_le_right _ _)
    rw [lt_inv_comm₀ ht.1 (by positivity), ← one_div, lt_div_iff₀ ht.1] at h
    nlinarith [ht.1]
  have dp := small (y := t) (by simpa [abs_of_nonneg t0] using ht.2.trans_le (min_le_left _ _))
  obtain ⟨inj,len⟩ := move K w L t (fun x hx => hw x (nK x hx))
    (fun x hx y hy => by simpa [dist_eq_norm] using hL.dist_le_mul x hx y hy) t0 tL
  refine ⟨inj.mono sK, fun x hx => dp x (sK hx), ?_⟩
  let f := fun x => x + t • w x
  let s := √(1+t^2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have mem (x) (hx : x ∈ K) : f x ∈ shell E s (s*2) ↔ x ∈ shell E 1 2 := by
    change s < ‖x + t • w x‖ ∧ ‖x + t • w x‖ < s*2 ↔ 1 < ‖x‖ ∧ ‖x‖ < 2
    rw [len x hx]
    change s < s * ‖x‖ ∧ s * ‖x‖ < s * 2 ↔ _
    rw [mul_lt_mul_iff_right₀ hs]
    exact and_congr_left fun _ => by
      constructor <;> intro h <;> nlinarith
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (mem x (sK hx)).mpr hx
  -- the image is open
  have op : IsOpen (f '' shell E 1 2) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    have d : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x) x :=
      (hasStrictFDerivAt_id x).add
        (HasStrictFDerivAt.const_smul ((dw x (nK x (sK hx))).hasStrictFDerivAt_fderiv
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)) t)
    have sj : (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x).range = ⊤ := by
      let B := (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x).toLinearMap
      have e := (B.equivOfDetNeZero (dp x (sK hx)).ne').surjective
      exact LinearMap.range_eq_top.mpr e
    rw [← d.map_nhds_eq_of_surj sj]
    exact image_mem_map ((shell_open 1 2).mem_nhds hx)
  -- the image of the closed shell is compact, and the borders go to the borders
  have ck : IsClosed (f '' K) := by
    refine (cK.image_of_continuousOn ?_).isClosed
    have cw : ContinuousOn w K := fun x hx =>
      (dw x (nK x hx)).continuousAt.continuousWithinAt
    exact continuousOn_id.add (cw.const_smul t)
  apply (shell_connected hr hs.le).subset_left_of_subset_union op ck.isOpen_compl
  · exact disjoint_compl_right.mono_left (image_mono sK)
  · intro y hy
    by_cases k : y ∈ f '' K
    · obtain ⟨x,hx,rfl⟩ := k
      exact Or.inl ⟨x,(mem x hx).mp hy,rfl⟩
    · exact Or.inr k
  · have : Nontrivial E := by
      rw [← rank_pos_iff_nontrivial (R := ℝ)]; exact zero_lt_one.trans hr
    obtain ⟨x,hx⟩ := exists_norm_eq E (c := 3/2) (by norm_num)
    have m : x ∈ shell E 1 2 := by
      change 1 < ‖x‖ ∧ ‖x‖ < 2
      rw [hx]; norm_num
    exact ⟨f x,(mem x (sK m)).mpr m,mem_image_of_mem f m⟩

/-- The determinant is a polynomial in the time. -/
lemma detPoly [FiniteDimensional ℝ E] (A : E →L[ℝ] E) : ∃ P : ℝ[X], P.natDegree ≤ finrank ℝ E ∧
    ∀ t : ℝ, P.eval t = (ContinuousLinearMap.id ℝ E + t • A).det := by
  let b := finBasis ℝ E
  let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  refine ⟨((X : ℝ[X]) • M.map C + (1 : Matrix _ _ ℝ).map C).det, ?_, fun t => ?_⟩
  · simpa using natDegree_det_X_add_C_le M 1
  · rw [← coe_evalRingHom, RingHom.map_det]
    have e : (ContinuousLinearMap.id ℝ E + t • A : E →L[ℝ] E).det =
        (LinearMap.toMatrix b b (LinearMap.id + t • (A : E →ₗ[ℝ] E))).det :=
      (LinearMap.det_toMatrix b _).symm
    rw [e]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      coe_evalRingHom, smul_eq_mul, eval_mul, eval_X, eval_C, map_add, map_smul,
      LinearMap.toMatrix_id, M]
    ring

/-- top.degree.hairy-ball.proof-by-a-volume, step 3. The volume of the moved shell is a
polynomial in the time. -/
theorem volumePoly [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {w : E → E}
    (sw : ContDiffOn ℝ ∞ w {0}ᶜ) : ∃ P : ℝ[X], ∀ t : ℝ,
    P.eval t = ∫ x in shell E 1 2, (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x).det := by
  choose p dp ep using fun x => detPoly (fderiv ℝ w x)
  let n := finrank ℝ E
  let τ : ℕ → ℝ := fun j => j
  let S := Finset.range (n+1)
  have inj : InjOn τ S := fun a _ b _ h => Nat.cast_injective h
  -- interpolation at the times `0, …, n`
  have ip (x) (t : ℝ) : (p x).eval t = ∑ j ∈ S, (p x).eval (τ j) * (Lagrange.basis S τ j).eval t := by
    have := Lagrange.eq_interpolate (f := p x) inj (by
      rw [Finset.card_range]
      exact (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (dp x))))
    conv_lhs => rw [this]
    simp [Lagrange.interpolate_apply, eval_finsetSum]
  have int (t : ℝ) : IntegrableOn (fun x => (p x).eval t) (shell E 1 2) := by
    simp only [ep]
    have c : ContinuousOn (fun x => (ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x).det)
        (closedBall (0:E) 2 \ ball 0 1) := by
      apply ContinuousLinearMap.continuous_det.comp_continuousOn
      apply continuousOn_const.add
      refine ((sw.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).mono ?_).const_smul t
      rintro x hx rfl
      exact hx.2 (by simp)
    exact (c.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
      fun x hx => ⟨by simpa using hx.2.le, by simpa using hx.1.le⟩
  refine ⟨∑ j ∈ S, C (∫ x in shell E 1 2, (p x).eval (τ j)) * Lagrange.basis S τ j, fun t => ?_⟩
  simp only [← ep, eval_finsetSum, eval_mul, eval_C]
  simp only [ip _ t]
  rw [integral_finsetSum _ fun j _ => (int (τ j)).mul_const _]
  exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm

/-- top.degree.hairy-ball.proof-by-a-volume, steps 1 to 3 together: in a space of an odd
dimension larger than one the unit sphere has no field. -/
theorem noField [FiniteDimensional ℝ E] {m : ℕ} (hm : Even m) (h1 : 1 ≤ m)
    (hd : finrank ℝ E = m+1) (v : sphere (0:E) 1 → E) (cv : Continuous v)
    (hv : ∀ x, ⟪v x, x.val⟫ = 0 ∧ v x ≠ 0) : False := by
  borelize E
  obtain ⟨w,sw,hw⟩ := smoothField v cv hv
  have hr : 1 < Module.rank ℝ E := by
    rw [← finrank_eq_rank, hd]; exact_mod_cast Nat.lt_succ_of_le h1
  have : Nontrivial E := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]; exact zero_lt_one.trans hr
  obtain ⟨δ,hδ,im⟩ := image hr sw hw
  obtain ⟨P,hP⟩ := volumePoly sw
  let A := shell E 1 2
  let c := (volume : Measure E).real A
  have fin : (volume : Measure E) A ≠ ⊤ :=
    ((measure_mono fun x hx => by simpa using hx.2.le).trans_lt
      (isCompact_closedBall (0:E) 2).measure_lt_top).ne
  have hc : 0 < c := by
    apply ENNReal.toReal_pos _ fin
    apply ((shell_open 1 2).measure_pos volume _).ne'
    obtain ⟨x,hx⟩ := exists_norm_eq E (c := 3/2) (by norm_num)
    exact ⟨x, by change 1 < ‖x‖ ∧ ‖x‖ < 2; rw [hx]; norm_num⟩
  refine impossibleVolume hm hc hδ ⟨P, fun t ht => ?_⟩
  obtain ⟨inj,dp,eq⟩ := im t ht
  let s := √(1+t^2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  -- the volume of the image by the change of variables
  have cv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure E)
    (shell_open 1 2).measurableSet (f := fun x => x + t • w x)
    (f' := fun x => ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x) (fun x hx => by
      have n : x ≠ 0 := by
        rintro rfl
        have := hx.1
        rw [norm_zero] at this; linarith
      exact ((hasFDerivAt_id x).add ((((sw x n).contDiffAt (isOpen_ne.mem_nhds n)).differentiableAt
        (by simp)).hasFDerivAt.const_smul t)).hasFDerivWithinAt) inj (fun _ => (1:ℝ))
  -- and by scaling
  have sc : shell E s (s*2) = s • A := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne']
    change s < ‖x‖ ∧ ‖x‖ < s*2 ↔ 1 < ‖s⁻¹ • x‖ ∧ ‖s⁻¹ • x‖ < 2
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs, lt_inv_mul_iff₀ hs, mul_one]
  have val : P.eval t = s^(m+1) * c := by
    rw [hP]
    calc
      _ = ∫ x in A, |(ContinuousLinearMap.id ℝ E + t • fderiv ℝ w x).det| • (1:ℝ) := by
        apply setIntegral_congr_fun (shell_open 1 2).measurableSet
        intro x hx
        simp only [smul_eq_mul, mul_one, abs_of_pos (dp x hx)]
      _ = ∫ _ in s • A, (1:ℝ) := by rw [← cv, eq, ← sc]
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.addHaar_smul, hd,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hs _)]
        rfl
  rw [val, mul_pow, ← pow_mul, mul_comm (m+1) 2, pow_mul, Real.sq_sqrt (by positivity)]
  ring

/-- top.degree.hairy-ball.proof-by-a-volume. A sphere with a field has an odd dimension, by the
volume; for odd `m` there is the field of the other proof. -/
theorem hairy_ball (m : ℕ) (hm : 1 ≤ m) :
    (∃ v : sphere (0 : EuclideanSpace ℝ (Fin (m+1))) 1 → EuclideanSpace ℝ (Fin (m+1)),
      Continuous v ∧ ∀ x, ⟪v x, x.val⟫ = 0 ∧ v x ≠ 0) ↔ Odd m := by
  constructor
  · rintro ⟨v,cv,hv⟩
    by_contra n
    exact noField (Nat.not_odd_iff_even.mp n) hm (by simp) v cv hv
  · exact fun h => ⟨_,HairyBallDegree.turn_field h⟩

end Arche.Lessons.Degree.HairyBallVolume
