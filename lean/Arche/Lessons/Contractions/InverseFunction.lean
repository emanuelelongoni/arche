import Mathlib
open Set Filter Topology Metric Asymptotics
open scoped NNReal
namespace Arche.Lessons.Contractions.InverseFunction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

omit [CompleteSpace E] [Nontrivial E] in
private lemma remainder {g f : E → E} {y : E} (C : E ≃L[ℝ] E)
    (df : HasFDerivAt f C.toContinuousLinearMap (g y)) (cg : ContinuousAt g y)
    (right : ∀ᶠ z in 𝓝 y, f (g z) = z)
    (bound : (fun z => g z - g y) =O[𝓝 y] fun z => z - y) :
    HasFDerivAt g C.symm.toContinuousLinearMap y := by
  have rho := ((hasFDerivAt_iff_isLittleO.mp df).comp_tendsto cg.tendsto).trans_isBigO bound
  have small := (C.symm.toContinuousLinearMap.isBigO_comp _ _).trans_isLittleO rho
  apply hasFDerivAt_iff_isLittleO.mpr
  apply small.neg_left.congr' _ EventuallyEq.rfl
  filter_upwards [right] with z hz
  simp [hz,right.self_of_nhds]

/-- ana.contract.inverse-function.proof -/
theorem localInverse {U : Set E} (ho : IsOpen U) {f : E → E} (hf : ContDiffOn ℝ 1 f U)
    {a : E} (ha : a ∈ U) (hi : (fderiv ℝ f a).IsInvertible) :
    ∃ W V : Set E, IsOpen W ∧ IsOpen V ∧ W ⊆ U ∧ a ∈ W ∧ f a ∈ V ∧ BijOn f W V ∧
      ∃ g : E → E, MapsTo g V W ∧ LeftInvOn g f W ∧ RightInvOn g f V ∧
        ContDiffOn ℝ 1 g V ∧ ∀ x ∈ W, (fderiv ℝ f x).IsInvertible ∧
          fderiv ℝ g (f x) = (fderiv ℝ f x).inverse := by
  have hn := hi.eventually_nhds
  obtain ⟨A,hA⟩ := hi
  let T := A.symm.toContinuousLinearMap
  have tp : 0 < ‖T‖ := by
    apply norm_pos_iff.mpr
    intro ht
    obtain ⟨u,hu⟩ := exists_ne (0:E)
    exact hu (A.symm.injective ((DFunLike.congr_fun ht u).trans (map_zero A.symm).symm))
  let φ := fun x => x - T (f x)
  let D := fun x => ContinuousLinearMap.id ℝ E - T.comp (fderiv ℝ f x)
  have da : D a = 0 := by
    unfold D
    rw [← hA]
    ext
    simp [T]
  have cf := (hf.contDiffAt (ho.mem_nhds ha)).continuousAt_fderiv one_ne_zero
  have cd : ContinuousAt D a := continuousAt_const.sub (continuousAt_const.clm_comp cf)
  have small := cd.norm.eventually (gt_mem_nhds (show ‖D a‖ < 1/2 by rw [da,norm_zero]; norm_num))
  obtain ⟨r,rp,S⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds ha) (inter_mem small (cf.eventually hn)))
  let B := closedBall a r
  have ba : a ∈ B := mem_closedBall_self rp.le
  have lip (x z : E) (hx : x ∈ B) (hz : z ∈ B) :
      ‖φ x - φ z‖ ≤ 1/2 * ‖x-z‖ := by
    apply (convex_closedBall a r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := D) _ (fun u hu => (S hu).2.1.le) hz hx
    intro u hu
    have d := ((hf.contDiffAt (ho.mem_nhds (S hu).1)).differentiableAt one_ne_zero).hasFDerivAt
    exact ((hasFDerivAt_id u).fun_sub (T.hasFDerivAt.comp u d)).hasFDerivWithinAt
  have lower (x z : E) (hx : x ∈ B) (hz : z ∈ B) :
      ‖x-z‖ ≤ 2*‖T‖ * ‖f x-f z‖ := by
    have eq : φ x - φ z + T (f x - f z) = x-z := by unfold φ; rw [map_sub]; abel
    have h := norm_add_le (φ x - φ z) (T (f x - f z))
    rw [eq] at h
    linarith [lip x z hx hz,T.le_opNorm (f x-f z)]
  let V := ball (f a) (r/(2*‖T‖))
  have va : f a ∈ V := mem_ball_self (by positivity)
  have solve (y : E) (hy : y ∈ V) : ∃ x ∈ ball a r, f x = y := by
    let P := fun x => φ x + T y
    have inner : MapsTo P B (ball a r) := by
      intro x hx
      have eq : P x - a = φ x - φ a + T (y - f a) := by unfold P φ; rw [map_sub]; abel
      rw [mem_ball,dist_eq_norm,eq]
      have h := (lt_div_iff₀ (by positivity : 0 < 2*‖T‖)).mp
        (show dist y (f a) < r/(2*‖T‖) from hy)
      rw [dist_eq_norm] at h
      have k := mem_closedBall.mp hx
      rw [dist_eq_norm] at k
      linarith [norm_add_le (φ x - φ a) (T (y-f a)),lip x a hx ba,T.le_opNorm (y-f a)]
    have self : MapsTo P B B := inner.mono_right ball_subset_closedBall
    have con : ContractingWith (1/2 : ℝ≥0) (self.restrict P B B) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      change dist (φ x + T y) (φ z + T y) ≤ _ * dist (x:E) (z:E)
      rw [dist_add_right,dist_eq_norm,dist_eq_norm]
      simpa using lip x z x.property z.property
    obtain ⟨x,hx,fix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
      self con ba (edist_ne_top _ _)
    change P x = x at fix
    refine ⟨x,fix ▸ inner hx,A.symm.injective ?_⟩
    change T (f x) = T y
    unfold P φ at fix
    exact sub_eq_zero.mp (by symm; calc
      (0:E) = x - x := (sub_self _).symm
      _ = T (f x) - T y := by linear_combination (norm := abel) fix)
  let W := ball a r ∩ f ⁻¹' V
  have sub : W ⊆ B := fun _ h => ball_subset_closedBall h.1
  have wu : W ⊆ U := fun _ h => (S (sub h)).1
  have ow : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (isOpen_ball.mem_nhds hx.1)
      ((hf.continuousOn.continuousAt (ho.mem_nhds (wu hx))) (isOpen_ball.mem_nhds hx.2))
  have bij : BijOn f W V := by
    refine ⟨fun _ h => h.2,?_,?_⟩
    · intro x hx z hz eq
      have h := lower x z (sub hx) (sub hz)
      simpa [eq,sub_eq_zero] using h
    · intro y hy
      obtain ⟨x,hx,eq⟩ := solve y hy
      exact ⟨x,⟨hx,show f x ∈ V by rwa [eq]⟩,eq⟩
  let g := Function.invFunOn f W
  have gw : MapsTo g V W := bij.surjOn.mapsTo_invFunOn
  have left : LeftInvOn g f W := bij.invOn_invFunOn.1
  have right : RightInvOn g f V := bij.invOn_invFunOn.2
  have gl : LipschitzOnWith ⟨2*‖T‖,by positivity⟩ g V := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [dist_eq_norm,dist_eq_norm]
    change _ ≤ 2*‖T‖ * ‖y-z‖
    simpa [right hy,right hz] using lower _ _ (gw hy |> sub) (gw hz |> sub)
  have cg (y : E) (hy : y ∈ V) := gl.continuousOn.continuousAt (isOpen_ball.mem_nhds hy)
  have dg (y : E) (hy : y ∈ V) : HasFDerivAt g (fderiv ℝ f (g y)).inverse y := by
    obtain ⟨C,hC⟩ := (S (sub (gw hy))).2.2
    rw [← hC,ContinuousLinearMap.inverse_equiv]
    refine remainder C ?_ (cg y hy) (eventually_of_mem (isOpen_ball.mem_nhds hy) fun _ h => right h) ?_
    · rw [hC]
      exact ((hf.contDiffAt (ho.mem_nhds (wu (gw hy)))).differentiableAt one_ne_zero).hasFDerivAt
    · apply isBigO_iff.mpr
      refine ⟨2*‖T‖,?_⟩
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      have h := gl.dist_le_mul z hz y hy
      rw [dist_eq_norm,dist_eq_norm] at h
      exact h
  refine ⟨W,V,ow,isOpen_ball,wu,⟨mem_ball_self rp,va⟩,va,bij,g,gw,left,right,?_,?_⟩
  · rw [← zero_add (1 : WithTop ℕ∞),contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun y hy => (dg y hy).differentiableAt.differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    intro y hy
    have c := (hf.contDiffAt (ho.mem_nhds (wu (gw hy)))).continuousAt_fderiv one_ne_zero
    have i := ((S (sub (gw hy))).2.2.contDiffAt_map_inverse (n := 1)).continuousAt
    exact ((i.comp c).comp (cg y hy)).continuousWithinAt.congr
      (fun z hz => (dg z hz).fderiv) (dg y hy).fderiv
  · intro x hx
    exact ⟨(S (sub hx)).2.2,by rw [(dg _ (bij.mapsTo hx)).fderiv,left hx]⟩


open Real
noncomputable def wind (p : ℝ × ℝ) := (exp p.1 * cos p.2, exp p.1 * sin p.2)

/-- ana.contract.false-global-inverse.witness -/
theorem winding :
    ContDiff ℝ 1 wind ∧ (∀ p, (fderiv ℝ wind p).IsInvertible) ∧
    (∀ x y, wind (x,y+2*π) = wind (x,y)) ∧ ¬ Function.Injective wind := by
  have smooth : ContDiff ℝ 1 wind := by unfold wind; fun_prop
  have inv (p : ℝ × ℝ) : (fderiv ℝ wind p).IsInvertible := by
    have X := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
    have Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    have d := (X.exp.mul Y.cos).prodMk (X.exp.mul Y.sin)
    let a := exp p.1 * cos p.2
    let b := exp p.1 * sin p.2
    have matrix (u v : ℝ) : fderiv ℝ wind p (u,v) = (a*u-b*v,b*u+a*v) := by
      have eq : fderiv ℝ wind p = _ := d.fderiv
      rw [eq]
      ext <;> simp [a,b] <;> ring
    have det : a^2+b^2 = exp (2*p.1) := by
      rw [two_mul,exp_add]
      unfold a b
      linear_combination exp p.1 ^ 2 * cos_sq_add_sin_sq p.2
    have inj : Function.Injective (fderiv ℝ wind p) := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨u,v⟩ h
      rw [matrix,Prod.mk_eq_zero] at h
      have pos : a^2+b^2 ≠ 0 := det ▸ (exp_pos _).ne'
      apply Prod.ext
      · change u = 0
        apply (mul_eq_zero.mp (show (a^2+b^2)*u=0 by
          linear_combination a*h.1 + b*h.2)).resolve_left pos
      · change v = 0
        apply (mul_eq_zero.mp (show (a^2+b^2)*v=0 by
          linear_combination a*h.2 - b*h.1)).resolve_left pos
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj)),rfl⟩
  have period (x y : ℝ) : wind (x,y+2*π) = wind (x,y) := by simp [wind]
  refine ⟨smooth,inv,period,fun h => ?_⟩
  have eq : (0:ℝ)+2*π = 0 := congrArg Prod.snd (h (period 0 0))
  linarith [pi_pos]

/-- ana.contract.false-global-inverse.witness, one variable. -/
theorem line {f : ℝ → ℝ} (hc : ContDiff ℝ 1 f) (hn : ∀ x, deriv f x ≠ 0) :
    StrictMono f ∨ StrictAnti f := by
  have c := hc.continuous_deriv le_rfl
  have no (x y : ℝ) (hx : deriv f x ≤ 0) (hy : 0 ≤ deriv f y) : False := by
    obtain ⟨z,hz⟩ := intermediate_value_univ (a := x) (b := y) c ⟨hx,hy⟩
    exact hn z hz
  rcases lt_or_gt_of_ne (hn 0) with h|h
  · exact .inr (strictAnti_of_deriv_neg fun x => lt_of_not_ge (no 0 x h.le))
  · exact .inl (strictMono_of_deriv_pos fun x => lt_of_not_ge fun hx => no x 0 hx h.le)
end Arche.Lessons.Contractions.InverseFunction

