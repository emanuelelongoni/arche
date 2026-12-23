import Arche.Lessons.Degree.Degree
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Data.ZMod.Basic

/-! The theorem of Borsuk and Ulam in all dimensions, as an input for the other files of this
folder: an odd map without zeros on a sphere has an odd degree. This is not the route of the atom
`geo.discrete.borsuk-ulam.proof`, which uses Tucker's lemma, and it certifies no atom. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology Module
open scoped ContDiff RealInnerProductSpace
namespace Arche.Lessons.Degree.BorsukUlam

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A small multiple of the identity makes a linear map invertible. -/
lemma shiftDet (A : E →L[ℝ] E) {η : ℝ} (hη : 0 < η) :
    ∃ e ∈ Ioo 0 η, (A + e • ContinuousLinearMap.id ℝ E).det ≠ 0 := by
  let B : End ℝ E := (A : E →ₗ[ℝ] E)
  have fin : ((fun e : ℝ => -e) ⁻¹' spectrum ℝ B).Finite :=
    (End.finite_spectrum B).preimage neg_injective.injOn
  obtain ⟨e,he,ne⟩ := ((Ioo_infinite hη).sdiff fin).nonempty
  refine ⟨e,he,?_⟩
  have u : IsUnit (algebraMap ℝ (End ℝ E) (-e) - B) := by
    by_contra n
    exact ne n
  have eq : (A + e • ContinuousLinearMap.id ℝ E : E →L[ℝ] E).toLinearMap =
      -(algebraMap ℝ (End ℝ E) (-e) - B) := by
    ext x
    simp [B, Module.algebraMap_end_apply, add_comm]
  change LinearMap.det (A + e • ContinuousLinearMap.id ℝ E : E →L[ℝ] E).toLinearMap ≠ 0
  rw [eq]
  exact (u.neg.map LinearMap.det).ne_zero

/-- An odd smooth map is close to an odd smooth map all of whose zeros are regular. The points
with a nonzero coordinate are treated one coordinate after the other, with Sard's theorem for
`g x / xₖ³`. -/
lemma generic {g : E → E} (sg : ContDiff ℝ ∞ g) (og : ∀ x, g (-x) = -g x) {r : ℝ} (hr : 0 < r)
    {η : ℝ} (hη : 0 < η) : ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ x, f (-x) = -f x) ∧
      (∀ x, ‖x‖ ≤ r → ‖f x - g x‖ < η) ∧ ∀ x, f x = 0 → (fderiv ℝ f x).det ≠ 0 := by
  borelize E
  let b := stdOrthonormalBasis ℝ E
  suffices h : ∀ k ≤ finrank ℝ E, ∀ η > 0, ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ x, f (-x) = -f x) ∧
      (∀ x, ‖x‖ ≤ r → ‖f x - g x‖ < η) ∧ (fderiv ℝ f 0).det ≠ 0 ∧
      ∀ x, f x = 0 → (∃ i, i.val < k ∧ ⟪b i, x⟫ ≠ 0) → (fderiv ℝ f x).det ≠ 0 by
    obtain ⟨f,s,o,c,z,d⟩ := h _ le_rfl η hη
    refine ⟨f,s,o,c,fun x hx => ?_⟩
    by_cases h0 : x = 0
    · rw [h0]; exact z
    apply d x hx
    by_contra! n
    apply h0
    rw [← b.sum_repr' x]
    exact Finset.sum_eq_zero fun i _ => by rw [n i i.2, zero_smul]
  intro k
  induction k with
  | zero =>
    intro _ η hη
    obtain ⟨e,he,de⟩ := shiftDet (fderiv ℝ g 0) (div_pos hη hr)
    refine ⟨fun x => g x + e • x, sg.add (contDiff_const.smul contDiff_id), ?_, ?_, ?_, ?_⟩
    · intro x; simp only [og, smul_neg, neg_add]
    · intro x hx
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg he.1.le]
      calc e * ‖x‖ ≤ e * r := mul_le_mul_of_nonneg_left hx he.1.le
        _ < η := (lt_div_iff₀ hr).mp he.2
    · have : HasFDerivAt (fun x => g x + e • x) (fderiv ℝ g 0 + e • ContinuousLinearMap.id ℝ E) 0 :=
        ((sg.differentiable (by simp) 0).hasFDerivAt).add ((hasFDerivAt_id 0).const_smul e)
      rw [this.fderiv]
      exact de
    · rintro x _ ⟨i,hi,_⟩
      omega
  | succ k ih =>
    intro hk η hη
    obtain ⟨f,sf,of,cf,zf,rf⟩ := ih (by omega) (η/2) (half_pos hη)
    let j : Fin (finrank ℝ E) := ⟨k,hk⟩
    let c := fun x : E => ⟪b j, x⟫
    have sc : ContDiff ℝ ∞ c := contDiff_const.inner ℝ contDiff_id
    let U := {x : E | c x ≠ 0}
    have oU : IsOpen U := isOpen_ne_fun sc.continuous continuous_const
    let φ := fun x => (c x ^ 3)⁻¹ • f x
    have sφ : ContDiffOn ℝ 1 φ U := by
      intro x hx
      exact ((((sc.pow 3).contDiffAt.inv (pow_ne_zero 3 hx)).smul sf.contDiffAt).of_le
        (by norm_cast)).contDiffWithinAt
    obtain ⟨y,hy,reg⟩ := Degree.regularShift sφ oU (m := η/2/r^3) (by positivity)
    let F := fun x => f x - c x ^ 3 • y
    have dc (x : E) : HasFDerivAt c (fderiv ℝ c x) x :=
      (sc.differentiable (by simp) x).hasFDerivAt
    -- where the coordinate vanishes, the derivative does not change
    have same (x : E) (hx : c x = 0) : fderiv ℝ F x = fderiv ℝ f x := by
      have := ((sf.differentiable (by simp) x).hasFDerivAt).sub (((dc x).pow 3).smul_const y)
      rw [show F = f - fun x => c x ^ 3 • y from rfl, this.fderiv]
      ext v
      simp [hx]
    refine ⟨F, sf.sub ((sc.pow 3).smul contDiff_const), ?_, ?_, ?_, ?_⟩
    · intro x
      have : c (-x) = - c x := inner_neg_right _ _
      simp only [F, of, this]
      module
    · intro x hx
      have a : ‖c x ^ 3 • y‖ ≤ r^3 * ‖y‖ := by
        rw [norm_smul, norm_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 3) (norm_nonneg _)
        calc ‖c x‖ ≤ ‖b j‖ * ‖x‖ := norm_inner_le_norm _ _
          _ ≤ r := by rw [b.norm_eq_one, one_mul]; exact hx
      have a' : r^3 * ‖y‖ < η/2 := by
        rw [lt_div_iff₀ (by positivity)] at hy; linarith
      calc ‖F x - g x‖ = ‖(f x - g x) - c x ^ 3 • y‖ := by congr 1; simp only [F]; abel
        _ ≤ ‖f x - g x‖ + ‖c x ^ 3 • y‖ := norm_sub_le _ _
        _ < η := by linarith [cf x hx]
    · rw [same 0 (inner_zero_right _)]
      exact zf
    · rintro x hx ⟨i,hi,ni⟩
      by_cases h : c x = 0
      · rw [same x h]
        refine rf x (by simpa [F,h] using hx) ⟨i,?_,ni⟩
        refine lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun e => ni ?_
        rw [show i = j from Fin.ext e]; exact h
      · have p : c x ^ 3 ≠ 0 := pow_ne_zero 3 h
        have val : φ x = y := by
          simp only [φ]
          rw [sub_eq_zero.mp (show f x - c x ^ 3 • y = 0 from hx), inv_smul_smul₀ p]
        have near : F =ᶠ[𝓝 x] fun z => c z ^ 3 • (φ z - y) := by
          filter_upwards [oU.mem_nhds h] with z hz
          simp only [F, φ, smul_sub, smul_inv_smul₀ (pow_ne_zero 3 hz)]
        have dφ : HasFDerivAt φ (fderiv ℝ φ x) x :=
          ((sφ.differentiableOn one_ne_zero).differentiableAt (oU.mem_nhds h)).hasFDerivAt
        have d := ((dc x).pow 3).smul (dφ.sub_const y)
        have eq : fderiv ℝ F x = c x ^ 3 • fderiv ℝ φ x := by
          rw [near.fderiv_eq]
          refine d.fderiv.trans ?_
          ext v
          simp [val]
        rw [eq]
        change LinearMap.det (c x ^ 3 • (fderiv ℝ φ x : E →ₗ[ℝ] E)) ≠ 0
        rw [LinearMap.det_smul]
        exact mul_ne_zero (pow_ne_zero _ p) (reg x h val)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma zeroOfNeg [NormedSpace ℝ E] {x : E} (h : x = -x) : x = 0 := by
  have : (2:ℝ) • x = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel x
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

omit [FiniteDimensional ℝ E] in
/-- A finite signed count of the zeros of an odd map is odd: they come in pairs and `0`. -/
lemma parity {f : E → E} (sf : ContDiff ℝ ∞ f) (of : ∀ x, f (-x) = -f x) {r : ℝ} (hr : 0 < r)
    (rf : ∀ x, f x = 0 → (fderiv ℝ f x).det ≠ 0)
    (fin : {x ∈ ball (0:E) r | f x = 0}.Finite) :
    Odd (∑ᶠ x ∈ {x ∈ ball (0:E) r | f x = 0}, (SignType.sign (fderiv ℝ f x).det : ℤ)) := by
  classical
  let s := fun x => (SignType.sign (fderiv ℝ f x).det : ℤ)
  have d (x) : fderiv ℝ f (-x) = fderiv ℝ f x := by
    have a := ((sf.differentiable (by simp) (-x)).hasFDerivAt).comp x (hasFDerivAt_id x).neg
    have b := ((sf.differentiable (by simp) x).hasFDerivAt).neg
    rw [show f ∘ Neg.neg = -f from funext of] at a
    ext v
    have := congrArg (fun A : E →L[ℝ] E => A v) (a.unique b)
    simpa using this
  have one (x) (hx : f x = 0) : ((s x : ℤ) : ZMod 2) = 1 := by
    rcases lt_or_gt_of_ne (rf x hx) with h|h
    · simp only [s, sign_neg h]; decide
    · simp only [s, sign_pos h]; decide
  have z0 : f 0 = 0 := by
    have := of 0
    rw [neg_zero] at this
    exact zeroOfNeg this
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, ← ZMod.intCast_eq_one_iff_odd, Int.cast_sum]
  have m0 : (0:E) ∈ fin.toFinset := by simp [hr, z0]
  rw [← Finset.add_sum_erase _ _ m0]
  change ((s 0 : ℤ) : ZMod 2) + ∑ x ∈ fin.toFinset.erase 0, ((s x : ℤ) : ZMod 2) = 1
  rw [one 0 z0, Finset.sum_involution (fun x _ => -x), add_zero]
  · intro x hx
    have hx : f x = 0 := by simp at hx; exact hx.2.2
    rw [one x hx, one (-x) (by rw [of, hx, neg_zero])]
    decide
  · intro x hx _ e
    exact (Finset.mem_erase.mp hx).1 (zeroOfNeg e.symm)
  · intro x hx
    simp only [Finset.mem_erase, Finite.mem_toFinset, mem_ofPred_eq, mem_ball_zero_iff,
      ne_eq, neg_eq_zero, norm_neg, of] at hx ⊢
    exact hx
  · intro x _; exact neg_neg x

/-- A continuous map on a closed ball that is odd on the border has a zero. -/
theorem oddZero {r : ℝ} (hr : 0 < r) {F : E → E} (cF : ContinuousOn F (closedBall 0 r))
    (oF : ∀ x ∈ sphere (0:E) r, F (-x) = -F x) : ∃ x ∈ closedBall (0:E) r, F x = 0 := by
  by_contra! nz
  have cl : closure (ball (0:E) r) = closedBall 0 r := closure_ball _ hr.ne'
  have fr : frontier (ball (0:E) r) = sphere 0 r := frontier_ball _ hr.ne'
  obtain ⟨m,hm,low⟩ : ∃ m > 0, ∀ x ∈ sphere (0:E) r, m ≤ ‖F x‖ :=
    (isCompact_sphere (0:E) r).exists_forall_le' (cF.mono sphere_subset_closedBall).norm
      fun x hx => norm_pos_iff.mpr (nz x (sphere_subset_closedBall hx))
  obtain ⟨u,su,cu⟩ := Degree.approx (isCompact_closedBall (0:E) r) cF (half_pos hm)
  let g := fun x => (1/2:ℝ) • (u x - u (-x))
  have sg : ContDiff ℝ ∞ g := contDiff_const.smul (su.sub (su.comp contDiff_neg))
  have og (x) : g (-x) = -g x := by simp only [g, neg_neg]; module
  obtain ⟨f,sf,of,cf,rf⟩ := generic sg og hr (half_pos hm)
  have near (x) (hx : x ∈ sphere (0:E) r) : ‖f x - F x‖ < m := by
    have hb := sphere_subset_closedBall hx
    have hb' : -x ∈ closedBall (0:E) r := by simpa using hb
    have e : f x - F x = (f x - g x) + (1/2:ℝ) • ((u x - F x) - (u (-x) - F (-x))) := by
      rw [oF x hx]; simp only [g]; module
    have a := norm_sub_le (u x - F x) (u (-x) - F (-x))
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [cf x (by simpa using hb), cu x hb, cu (-x) hb']
  obtain ⟨deg,hdeg⟩ := Degree.degree E
  obtain ⟨reg,_,hom,_,exc⟩ := hdeg (ball 0 r) isOpen_ball isBounded_ball
  rw [cl, fr] at reg hom exc
  have av (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ sphere (0:E) r) :
      F x + t • (f x - F x) ≠ 0 := by
    intro e
    have : ‖F x‖ = t * ‖f x - F x‖ := by
      rw [← Real.norm_of_nonneg ht.1, ← norm_smul, ← norm_neg (t • _),
        ← eq_neg_of_add_eq_zero_left e]
    nlinarith [low x hx, near x hx, norm_nonneg (f x - F x), ht.1, ht.2]
  have eq := hom (fun z => F z.2 + z.1 • (f z.2 - F z.2)) (fun _ => 0)
    (by
      have c2 : ContinuousOn (fun z : ℝ × E => F z.2) (Icc 0 1 ×ˢ closedBall 0 r) :=
        cF.comp continuousOn_snd fun _ hz => (mem_prod.mp hz).2
      exact c2.add (continuousOn_fst.smul ((sf.continuous.comp continuous_snd).continuousOn.sub c2)))
    continuousOn_const av 0 (by simp) 1 (by simp)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at eq
  have zero : deg F (ball 0 r) 0 = 0 := by
    by_contra n
    obtain ⟨x,hx,e⟩ := (exc F 0 cF fun x hx => nz x (sphere_subset_closedBall hx)).2 n
    exact nz x (ball_subset_closedBall hx) e
  obtain ⟨fin,val⟩ := reg f f 0 sf (fun _ _ => rfl)
    (fun x hx => by simpa using av 1 (by simp) x hx) fun x _ e => rf x e
  have := parity sf of hr rf fin
  rw [← val, ← eq, zero] at this
  simp at this

/-- The theorem of Borsuk and Ulam: a continuous map from the sphere of radius `r` in `E × ℝ`
to `E` has the same value at two opposite points. -/
theorem borsuk_ulam {r : ℝ} (hr : 0 < r) (G : E × ℝ → E)
    (cG : ContinuousOn G {p | ‖p.1‖^2 + p.2^2 = r^2}) :
    ∃ p : E × ℝ, ‖p.1‖^2 + p.2^2 = r^2 ∧ G p = G (-p) := by
  let up := fun y : E => (y, √(r^2 - ‖y‖^2))
  have on (y) (hy : y ∈ closedBall (0:E) r) : ‖(up y).1‖^2 + (up y).2^2 = r^2 := by
    have : ‖y‖ ≤ r := by simpa using hy
    simp only [up]
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg y])]; ring
  have cu : Continuous up := by unfold up; fun_prop
  have cF : ContinuousOn (fun y => G (up y) - G (-up y)) (closedBall 0 r) :=
    (cG.comp cu.continuousOn on).sub (cG.comp cu.neg.continuousOn fun y hy => by
      simpa using on y hy)
  obtain ⟨y,hy,e⟩ := oddZero hr cF (by
    intro x hx
    have h : ‖x‖ = r := by simpa using hx
    have a : up (-x) = -up x := by simp [up, h]
    simp only [a, neg_neg, neg_sub])
  exact ⟨up y, on y hy, sub_eq_zero.mp e⟩

end Arche.Lessons.Degree.BorsukUlam
