import Mathlib
import Arche.Lessons.Contractions.ImplicitFunction

open Set Filter Topology Metric
noncomputable section
namespace Arche.Lessons.IntervalAndLattices.PeriodDoubling

/-- The partial derivative with respect to the parameter. -/
def Da (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ F q (1,0)
/-- The partial derivative with respect to the point. -/
def Dx (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ F q (0,1)

lemma along {F : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {t u' v' : ℝ} (hF : DifferentiableAt ℝ F (u t,v t))
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => F (u s,v s)) (u' * Da F (u t,v t) + v' * Dx F (u t,v t)) t := by
  have h : HasDerivAt (fun s => F (u s,v s)) (fderiv ℝ F (u t,v t) (u',v')) t :=
    hF.hasFDerivAt.comp_hasDerivAt t (hu.prodMk hv)
  refine h.congr_deriv ?_
  have e : ((u',v') : ℝ × ℝ) = u' • (1,0) + v' • (0,1) := by ext <;> simp
  rw [e, map_add, map_smul, map_smul]; rfl

lemma inX {F : ℝ × ℝ → ℝ} {a x : ℝ} (hF : DifferentiableAt ℝ F (a,x)) :
    HasDerivAt (fun y => F (a,y)) (Dx F (a,x)) x := by
  simpa using along (u := fun _ => a) (v := id) hF (hasDerivAt_const x a) (hasDerivAt_id x)

lemma inA {F : ℝ × ℝ → ℝ} {a x : ℝ} (hF : DifferentiableAt ℝ F (a,x)) :
    HasDerivAt (fun b => F (b,x)) (Da F (a,x)) a := by
  simpa using along (u := id) (v := fun _ => x) hF (hasDerivAt_id a) (hasDerivAt_const a x)

lemma smoothA {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (n+1) F) : ContDiff ℝ n (Da F) :=
  (hF.fderiv_right le_rfl).clm_apply contDiff_const
lemma smoothX {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (n+1) F) : ContDiff ℝ n (Dx F) :=
  (hF.fderiv_right le_rfl).clm_apply contDiff_const

/-- The implicit function theorem in the plane. The formula for the derivative gives the
higher derivatives one after the other. -/
lemma implicitX {n : ℕ} {F : ℝ × ℝ → ℝ} {a₀ b₀ : ℝ} (hF : ContDiffAt ℝ (n+1) F (a₀,b₀))
    (h0 : F (a₀,b₀) = 0) (hx : Dx F (a₀,b₀) ≠ 0) :
    ∃ r > 0, ∃ s > 0, ∃ g : ℝ → ℝ, g a₀ = b₀ ∧ ContDiffOn ℝ (n+1) g (ball a₀ r) ∧
      ∀ a ∈ ball a₀ r, g a ∈ ball b₀ s ∧ (∀ y ∈ ball b₀ s, F (a,y) = 0 ↔ y = g a) ∧
        Dx F (a,g a) ≠ 0 ∧ HasDerivAt g (-(Da F (a,g a))/Dx F (a,g a)) a := by
  obtain ⟨u,hu,cu⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨U,Uu,oU,mU⟩ := _root_.mem_nhds_iff.mp (by simpa using hu)
  have cU := cu.mono Uu
  have cont : ContinuousOn (Dx F) U :=
    ((cU.continuousOn_fderiv_of_isOpen oU (by simp)).clm_apply continuousOn_const)
  let W := U ∩ {q | Dx F q ≠ 0}
  have oW : IsOpen W := cont.isOpen_inter_preimage oU isOpen_ne
  have cW : ContDiffOn ℝ (n+1) F W := cU.mono inter_subset_left
  have inv : (Contractions.ImplicitFunction.dy F (a₀,b₀)).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hx), ?_⟩
    ext
    simp [Contractions.ImplicitFunction.dy, Dx]
  obtain ⟨r,s,rp,sp,sub,g,g0,cg,hg⟩ := Contractions.ImplicitFunction.graph oW
    (cW.of_le (by simp)) ⟨mU,hx⟩ h0 inv
  have pts (a) (ha : a ∈ ball a₀ r) : (a,g a) ∈ W := sub ⟨ha,(hg a ha).1⟩
  have der (a) (ha : a ∈ ball a₀ r) : HasDerivAt g (-(Da F (a,g a))/Dx F (a,g a)) a := by
    have d := (hg a ha).2.2.hasDerivAt
    have dF : DifferentiableAt ℝ F (a,g a) :=
      (cW.contDiffAt (oW.mem_nhds (pts a ha))).differentiableAt (by simp)
    have z := along (u := id) dF (hasDerivAt_id a) d
    have c : HasDerivAt (fun b => F (b,g b)) 0 a :=
      (hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds ha) fun b hb =>
          ((hg b hb).2.1 _ (hg b hb).1).mpr rfl)
    have e := z.unique c
    convert d using 1
    rw [div_eq_iff (pts a ha).2]
    simp only [id] at e
    linarith
  have dF : ContDiffOn ℝ n (fderiv ℝ F) W := cW.fderiv_of_isOpen oW (by simp)
  have boot (k : ℕ) (hk : k ≤ n) (h : ContDiffOn ℝ k g (ball a₀ r)) :
      ContDiffOn ℝ (k+1) g (ball a₀ r) := by
    have pair : ContDiffOn ℝ k (fun a => (a,g a)) (ball a₀ r) := contDiffOn_id.prodMk h
    have dk := dF.of_le (m := k) (by exact_mod_cast hk)
    have A : ContDiffOn ℝ k (fun a => Da F (a,g a)) (ball a₀ r) :=
      (dk.comp pair pts).clm_apply contDiffOn_const
    have X : ContDiffOn ℝ k (fun a => Dx F (a,g a)) (ball a₀ r) :=
      (dk.comp pair pts).clm_apply contDiffOn_const
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_ball).mpr
      ⟨fun a ha => (der a ha).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (A.neg.div X fun a ha => (pts a ha).2).congr fun a ha => (der a ha).deriv
  have all (k : ℕ) (hk : k ≤ n) : ContDiffOn ℝ (k+1) g (ball a₀ r) := by
    induction k with
    | zero => simpa using cg
    | succ k ih => exact boot (k+1) hk (by exact_mod_cast ih (by omega))
  exact ⟨r,rp,s,sp,g,g0,all n le_rfl,fun a ha =>
    ⟨(hg a ha).1,(hg a ha).2.1,(pts a ha).2,der a ha⟩⟩

/-- A function that is smooth near the origin agrees near the origin with one that is
smooth everywhere. -/
lemma extend {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ n f 0) :
    ∃ F, ContDiff ℝ n F ∧ F =ᶠ[𝓝 0] f := by
  obtain ⟨u,hu,cu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp (by simpa using hu)
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨ρ/4,ρ/2,by positivity,by linarith⟩
  refine ⟨fun q => χ q * f q, contDiff_iff_contDiffAt.mpr fun q => ?_, ?_⟩
  · by_cases hq : q ∈ ball 0 ρ
    · exact χ.contDiff.contDiffAt.mul ((cu.mono sub).contDiffAt (isOpen_ball.mem_nhds hq))
    · have : q ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun h => hq (closedBall_subset_ball (by change ρ/2 < ρ; linarith) h)
      have z := notMem_tsupport_iff_eventuallyEq.mp this
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (z.mono fun p hp => ?_)
      simp [hp]
  · filter_upwards [χ.eventuallyEq_one] with q hq
    simp [hq]

/-- Differentiation under the integral. -/
lemma under {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0:ℝ)..1, t^j * u (t*x)) (∫ t in (0:ℝ)..1, t^(j+1) * deriv u (t*x)) x := by
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (f := fun x t : ℝ => t^j * u (t*x)) (x₀ := x) (u := univ) (a := 0) (b := 1) univ_mem
    (by apply ContDiff.contDiffOn; unfold Function.uncurry; fun_prop)
  have d (t : ℝ) : HasDerivAt (fun x => t^j * u (t*x)) (t^(j+1) * deriv u (t*x)) x := by
    have := (((hu.differentiable one_ne_zero) (t*x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul t)).const_mul (t^j)
    convert this using 1
    simp; ring
  have int : IntervalIntegrable (fun t => fderiv ℝ (fun x => t^j * u (t*x)) x)
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    have e : (fun t => fderiv ℝ (fun x => t^j * u (t*x)) x) =
        fun t => (t^(j+1) * deriv u (t*x)) • ContinuousLinearMap.id ℝ ℝ := by
      funext t; exact (d t).hasFDerivAt.fderiv.trans (by ext; simp)
    rw [e]
    have := hu.continuous_deriv le_rfl
    fun_prop
  refine h.hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply int]
  exact intervalIntegral.integral_congr fun t _ => by
    simp only [(d t).hasFDerivAt.fderiv]; simp

/-! ### Step 2. The quotient -/
section Quotient
variable {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 3 G)

/-- The second iterate. -/
def H (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := G (q.1,G q)

/-- `k(a,x) = ∫₀¹ (h_x(a,tx) - 1) dt`. -/
def K (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := ∫ t in (0:ℝ)..1, (Dx (H G) (q.1,t*q.2) - 1)

include hG
lemma H_smooth : ContDiff ℝ 3 (H G) := hG.comp (contDiff_fst.prodMk hG)

lemma H_Dx (q : ℝ × ℝ) : Dx (H G) q = Dx G q * Dx G (q.1,G q) := by
  have dG := hG.differentiable (by simp)
  have h := along (u := fun _ => q.1) (v := fun y => G (q.1,y)) (t := q.2) (dG _)
    (hasDerivAt_const _ _) (inX (dG (q.1,q.2)))
  have := (inX ((H_smooth hG).differentiable (by simp) (q.1,q.2))).unique h
  simpa using this

lemma K_smooth : ContDiff ℝ 2 (K G) := by
  have c : ContDiff ℝ 2 (Dx (H G)) := smoothX (n := 2) (by exact_mod_cast H_smooth hG)
  have c' : ContDiff ℝ 2 fun p : (ℝ × ℝ) × ℝ => Dx (H G) (p.1.1,p.2*p.1.2) - 1 := by fun_prop
  exact ContDiff.parametric_intervalIntegral (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (n := 2) (f := fun p : (ℝ × ℝ) × ℝ => Dx (H G) (p.1.1,p.2*p.1.2) - 1) c'

/-- `h(a,x) - x = x k(a,x)`. -/
lemma split {a : ℝ} (h0 : G (a,0) = 0) (x : ℝ) : H G (a,x) = x + x * K G (a,x) := by
  have cD : Continuous (Dx (H G)) :=
    (smoothX (n := 2) (by exact_mod_cast H_smooth hG)).continuous
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t => H G (a,t*x) - t*x) (f' := fun t => x * (Dx (H G) (a,t*x) - 1))
    (fun t _ => by
      have d := (inX (a := a) ((H_smooth hG).differentiable (by simp) (a,t*x))).comp t
        ((hasDerivAt_id t).mul_const x)
      exact (d.sub ((hasDerivAt_id t).mul_const x)).congr_deriv (by ring))
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_const_mul] at ftc
  have z : H G (a,0) = 0 := by simp [H, h0]
  simp only [one_mul, zero_mul, z, sub_zero] at ftc
  simp only [K]
  linarith

/-- The value of `k` on the axis. -/
lemma K_axis {a : ℝ} (h0 : G (a,0) = 0) : K G (a,0) = Dx G (a,0)^2 - 1 := by
  simp only [K, mul_zero, intervalIntegral.integral_const, H_Dx hG, h0]
  simp; ring

/-- `k = 0`, `k_a = -2λ'(0)` at the origin. -/
lemma K_a {m : ℝ} (h0 : ∀ᶠ a in 𝓝 (0:ℝ), G (a,0) = 0) (h1 : Dx G (0,0) = -1)
    (hm : HasDerivAt (fun a => Dx G (a,0)) m 0) : K G (0,0) = 0 ∧ Da (K G) (0,0) = -2*m := by
  refine ⟨by rw [K_axis hG h0.self_of_nhds, h1]; norm_num, ?_⟩
  have d := inA ((K_smooth hG).differentiable (by simp) (0,0))
  have e : HasDerivAt (fun a => Dx G (a,0)^2 - 1) (-2*m) 0 := by
    have := (hm.pow 2).sub_const 1
    convert this using 1
    rw [h1]; simp
  exact d.unique (e.congr_of_eventuallyEq (h0.mono fun a ha => K_axis hG ha))

/-- `k_x = 0`, `k_xx = -2c` at the origin, from the second and third derivative of the second
iterate under the integral. Here `d₁, d₂, d₃` are the derivatives of `g(0,·)`. -/
lemma K_x (h0 : G (0,0) = 0) (h1 : Dx G (0,0) = -1) :
    Dx (K G) (0,0) = 0 ∧ HasDerivAt (fun x => Dx (K G) (0,x))
      (-2*(1/2*(iteratedDeriv 2 (fun x => G (0,x)) 0)^2 +
        1/3*iteratedDeriv 3 (fun x => G (0,x)) 0)) 0 := by
  let φ := fun x => G (0,x)
  have cφ : ContDiff ℝ 3 φ := hG.comp (contDiff_const.prodMk contDiff_id)
  let d₁ := deriv φ
  let d₂ := deriv d₁
  let d₃ := deriv d₂
  have c1 : ContDiff ℝ 2 d₁ := (contDiff_succ_iff_deriv (n := 2).mp (by exact_mod_cast cφ)).2.2
  have c2 : ContDiff ℝ 1 d₂ := (contDiff_succ_iff_deriv (n := 1).mp (by exact_mod_cast c1)).2.2
  have D0 (x) : HasDerivAt φ (d₁ x) x := (cφ.differentiable (by simp) x).hasDerivAt
  have D1 (x) : HasDerivAt d₁ (d₂ x) x := (c1.differentiable (by simp) x).hasDerivAt
  have D2 (x) : HasDerivAt d₂ (d₃ x) x := (c2.differentiable (by simp) x).hasDerivAt
  have e1 (x) : Dx G (0,x) = d₁ x := (inX (hG.differentiable (by simp) (0,x))).unique (D0 x)
  have p1 : d₁ 0 = -1 := by rw [← e1, h1]
  have p0 : φ 0 = 0 := h0
  -- the derivatives of the second iterate
  let ψ := fun x => d₁ x * d₁ (φ x) - 1
  have ψe (x) : Dx (H G) (0,x) - 1 = ψ x := by rw [H_Dx hG, e1, e1]
  let ψ₂ := fun x => d₂ x * d₁ (φ x) + d₁ x * (d₂ (φ x) * d₁ x)
  have E1 (x) : HasDerivAt ψ (ψ₂ x) x :=
    ((D1 x).mul ((D1 (φ x)).comp x (D0 x))).sub_const 1
  have E2 (x) : HasDerivAt ψ₂ (d₃ x * d₁ (φ x) + d₂ x * (d₂ (φ x) * d₁ x) +
      (d₂ x * (d₂ (φ x) * d₁ x) + d₁ x * (d₃ (φ x) * d₁ x * d₁ x + d₂ (φ x) * d₂ x))) x :=
    ((D2 x).mul ((D1 (φ x)).comp x (D0 x))).add
      ((D1 x).mul (((D2 (φ x)).comp x (D0 x)).mul (D1 x)))
  have cψ : ContDiff ℝ 1 ψ := by
    have a := c1.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
    exact (a.mul (a.comp (cφ.of_le (by norm_num)))).sub contDiff_const
  have cψ₂ : ContDiff ℝ 1 ψ₂ := by
    have a := c1.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
    have b := cφ.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num)
    exact (c2.mul (a.comp b)).add (a.mul ((c2.comp b).mul a))
  have dψ : deriv ψ = ψ₂ := funext fun x => (E1 x).deriv
  have Kx (x) : Dx (K G) (0,x) = ∫ t in (0:ℝ)..1, t^1 * ψ₂ (t*x) := by
    have d := inX ((K_smooth hG).differentiable (by simp) (0,x))
    have u := under cψ 0 x
    rw [dψ] at u
    refine d.unique (u.congr_of_eventuallyEq (.of_forall fun y => ?_))
    simp only [K, ψe, pow_zero, one_mul]
  have v2 : ψ₂ 0 = 0 := by simp only [ψ₂, p0, p1]; ring
  refine ⟨by rw [Kx]; simp [v2], ?_⟩
  have u := (under cψ₂ 1 0).congr_of_eventuallyEq (.of_forall Kx)
  convert u using 1
  have i2 : iteratedDeriv 2 φ 0 = d₂ 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have i3 : iteratedDeriv 3 φ 0 = d₃ 0 := by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 φ = d₂ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
  simp only [mul_zero, (E2 0).deriv, p0, p1]
  rw [show iteratedDeriv 2 (fun x => G (0,x)) 0 = d₂ 0 from i2,
    show iteratedDeriv 3 (fun x => G (0,x)) 0 = d₃ 0 from i3,
    intervalIntegral.integral_mul_const, integral_pow]
  norm_num; ring
end Quotient

/-- Step 3. The curve `a = α(x)` of the points of period two. -/
lemma curve {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ 2 k) {c m : ℝ} (hm : m ≠ 0) (k0 : k (0,0) = 0)
    (ka : Da k (0,0) = -2*m) (kx : Dx k (0,0) = 0)
    (kxx : HasDerivAt (fun x => Dx k (0,x)) (-2*c) 0) :
    ∃ r > 0, ∃ s > 0, ∃ α : ℝ → ℝ, α 0 = 0 ∧ ContDiffOn ℝ 2 α (ball 0 r) ∧
      (∀ x ∈ ball (0:ℝ) r, ∀ a ∈ ball (0:ℝ) s, k (a,x) = 0 ↔ a = α x) ∧
      deriv α 0 = 0 ∧ HasDerivAt (deriv α) (-c/m) 0 ∧
      HasDerivAt (fun x => Dx k (α x,x)) (-2*c) 0 := by
  -- exchange the roles of the variables
  let F : ℝ × ℝ → ℝ := fun q => k (q.2,q.1)
  have hF : ContDiff ℝ 2 F := hk.comp (contDiff_snd.prodMk contDiff_fst)
  have dk := hk.differentiable (by simp)
  have dF := hF.differentiable (by simp)
  have FA (x a) : Da F (x,a) = Dx k (a,x) := (inA (dF (x,a))).unique (inX (dk (a,x)))
  have FX (x a) : Dx F (x,a) = Da k (a,x) := (inX (dF (x,a))).unique (inA (dk (a,x)))
  obtain ⟨r,hr,s,hs,α,α0,cα,h⟩ := implicitX (n := 1) (F := F) (a₀ := 0) (b₀ := 0)
    (by exact_mod_cast hF.contDiffAt) k0 (by rw [FX, ka]; simpa using hm)
  have z : (0:ℝ) ∈ ball (0:ℝ) r := mem_ball_self hr
  have der (x) (hx : x ∈ ball (0:ℝ) r) :
      HasDerivAt α (-(Dx k (α x,x))/Da k (α x,x)) x := by
    have := (h x hx).2.2.2; rwa [FA, FX] at this
  have d0 : HasDerivAt α 0 0 := by
    have := der 0 z
    rwa [α0, kx, neg_zero, zero_div] at this
  have DX := (smoothX (n := 1) (by exact_mod_cast hk)).differentiable (by simp)
  have DA := (smoothA (n := 1) (by exact_mod_cast hk)).differentiable (by simp)
  have ux : HasDerivAt (fun x => Dx k (α x,x)) (-2*c) 0 := by
    have a := along (F := Dx k) (v := id) (t := 0) (DX _) d0 (hasDerivAt_id 0)
    have b := (inX (F := Dx k) (a := 0) (x := 0) (DX _)).unique kxx
    refine a.congr_deriv ?_
    simp only [α0, id, b]; ring
  have wx := along (F := Da k) (v := id) (t := 0) (DA _) d0 (hasDerivAt_id 0)
  have w0 : Da k (α 0,id 0) ≠ 0 := by rw [α0]; simpa [ka] using hm
  refine ⟨r,hr,s,hs,α,α0,by exact_mod_cast cα,fun x hx a ha => (h x hx).2.1 a ha,d0.deriv,?_,ux⟩
  refine ((ux.neg.div wx w0).congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds z)
    fun x hx => (der x hx).deriv)).congr_deriv ?_
  simp only [id, α0, ka, kx, Pi.neg_apply]
  field_simp; ring

/-- Step 4. A function with `β(0) = β'(0) = 0 < β''(0)` is strictly monotone on both sides. -/
lemma valley {β : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (cβ : ContDiffOn ℝ 2 β (ball 0 r))
    (b1 : deriv β 0 = 0) (b2 : HasDerivAt (deriv β) 1 0) :
    ∃ r' > 0, r' ≤ r ∧ StrictMonoOn β (Ico 0 r') ∧ StrictAntiOn β (Ioc (-r') 0) := by
  have z : (0:ℝ) ∈ ball (0:ℝ) r := mem_ball_self hr
  have c1 : ContDiffOn ℝ 1 (deriv β) (ball 0 r) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_ball).mp (by exact_mod_cast cβ)).2.2
  have c2 : ContinuousOn (deriv (deriv β)) (ball 0 r) :=
    c1.continuousOn_deriv_of_isOpen isOpen_ball le_rfl
  have pos : ∀ᶠ x in 𝓝 (0:ℝ), 0 < deriv (deriv β) x :=
    (c2.continuousAt (isOpen_ball.mem_nhds z)).eventually
      (lt_mem_nhds (by rw [b2.deriv]; exact one_pos))
  obtain ⟨r',hr',sub⟩ := Metric.mem_nhds_iff.mp (inter_mem pos (isOpen_ball.mem_nhds z))
  have I : ball (0:ℝ) r' = Ioo (-r') r' := by rw [Real.ball_eq_Ioo]; simp
  have mono : StrictMonoOn (deriv β) (Ioo (-r') r') := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · rw [← I]; exact c1.continuousOn.mono fun x hx => (sub hx).2
    · rw [interior_Ioo, ← I]; exact fun x hx => (sub hx).1
  have cont : ContinuousOn β (Ioo (-r') r') := by
    rw [← I]; exact cβ.continuousOn.mono fun x hx => (sub hx).2
  have z' : (0:ℝ) ∈ Ioo (-r') r' := ⟨by linarith,hr'⟩
  refine ⟨min r' r,lt_min hr' hr,min_le_right _ _,?_,?_⟩
  · apply StrictMonoOn.mono (s := Ico 0 r') _ (Ico_subset_Ico_right (min_le_left _ _))
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (cont.mono fun x hx => ⟨by linarith [hx.1],hx.2⟩)
    rw [interior_Ico]
    intro x hx
    have := mono z' ⟨by linarith [hx.1],hx.2⟩ hx.1
    rwa [b1] at this
  · apply StrictAntiOn.mono (s := Ioc (-r') 0) _
      (Ioc_subset_Ioc_left (neg_le_neg (min_le_left _ _)))
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (cont.mono fun x hx => ⟨hx.1,by linarith [hx.2]⟩)
    rw [interior_Ioc]
    intro x hx
    have := mono ⟨hx.1,by linarith [hx.2]⟩ z' hx.2
    rwa [b1] at this

/-- Step 5. The sign and the size of `x k_x(α(x),x) = -2cx² + x² r(x)`. -/
lemma slope {u : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (u0 : u 0 = 0) (hu : HasDerivAt u (-2*c) 0) :
    ∀ᶠ x in 𝓝 (0:ℝ), x ≠ 0 →
      (0 < c → 0 < 1+x*u x ∧ 1+x*u x < 1) ∧ (c < 0 → 1 < 1+x*u x) := by
  have lim := hasDerivAt_iff_tendsto_slope.mp hu
  have near := lim.eventually (Metric.ball_mem_nhds _ (abs_pos.mpr hc))
  have small : ∀ᶠ x in 𝓝 (0:ℝ), 3*|c| * x^2 < 1 := by
    have : Continuous fun x : ℝ => 3*|c| * x^2 := by fun_prop
    exact (this.tendsto 0).eventually (gt_mem_nhds (by simp))
  filter_upwards [eventually_nhdsWithin_iff.mp near, small] with x hx sm x0
  have h := hx x0
  rw [Real.dist_eq, slope_def_field, u0, sub_zero, sub_zero] at h
  have e : x*u x = x^2*(u x/x) := by field_simp
  have p : 0 < x^2 := by positivity
  rw [abs_lt] at h
  rw [e]
  constructor
  · intro cp
    rw [abs_of_pos cp] at h sm
    constructor <;> nlinarith
  · intro cn
    rw [abs_of_neg cn] at h
    nlinarith

/-- `x` has the least period `2`, and its orbit lies in `(-δ,δ)`. -/
def Per (f : ℝ × ℝ → ℝ) (a δ x : ℝ) : Prop :=
  |x| < δ ∧ |f (a,x)| < δ ∧ f (a,f (a,x)) = x ∧ f (a,x) ≠ x

/-- Steps 2 to 5 for a map with the fixed point `0`. -/
lemma core {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 3 G) (h0 : ∀ᶠ a in 𝓝 (0:ℝ), G (a,0) = 0)
    (h1 : Dx G (0,0) = -1) (fix : ∀ᶠ q in 𝓝 ((0:ℝ),(0:ℝ)), G q = q.2 → q.2 = 0) {m c : ℝ}
    (hm : HasDerivAt (fun a => Dx G (a,0)) m 0) (m0 : m ≠ 0) (c0 : c ≠ 0)
    (hc : c = 1/2*(iteratedDeriv 2 (fun x => G (0,x)) 0)^2 +
      1/3*iteratedDeriv 3 (fun x => G (0,x)) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ xm xp : ℝ → ℝ,
      (∀ ρ > 0, ∀ᶠ a in 𝓝 (0:ℝ), c*m*a < 0 → |xm a| < ρ ∧ |xp a| < ρ) ∧
      ∀ᶠ a in 𝓝 (0:ℝ),
        (0 < c*m*a → ∀ x, ¬Per G a δ x) ∧
        (c*m*a < 0 → xm a < 0 ∧ 0 < xp a ∧ G (a,xm a) = xp a ∧ G (a,xp a) = xm a ∧
          (∀ x, Per G a δ x → x = xm a ∨ x = xp a) ∧
          ∀ x, x = xm a ∨ x = xp a →
            (0 < c → deriv (fun y => G (a,G (a,y))) x ∈ Ioo 0 1) ∧
            (c < 0 → 1 < deriv (fun y => G (a,G (a,y))) x)) := by
  have g0 := h0.self_of_nhds
  obtain ⟨k0,ka⟩ := K_a hG h0 h1 hm
  obtain ⟨kx,kxx⟩ := K_x hG g0 h1
  rw [← hc] at kxx
  obtain ⟨r,hr,s,hs,α,α0,cα,root,α1,α2,ux⟩ := curve (K_smooth hG) m0 k0 ka kx kxx
  -- normalise the second derivative
  let β : ℝ → ℝ := fun x => -(m/c) * α x
  let b : ℝ → ℝ := fun a => -(m/c) * a
  have mc : -(m/c) ≠ 0 := neg_ne_zero.mpr (div_ne_zero m0 c0)
  have db : deriv β = fun x => -(m/c) * deriv α x := by
    funext x; exact deriv_const_mul_field _
  obtain ⟨r',hr',r'r,mono,anti⟩ := valley (β := β) hr (contDiffOn_const.mul cα)
    (by rw [db]; simp [α1])
    (by rw [db]; exact (α2.const_mul _).congr_deriv (by field_simp))
  have β0 : β 0 = 0 := by simp [β, α0]
  have βc : ContinuousOn β (ball 0 r) := (contDiffOn_const.mul cα).continuousOn
  -- the size of `δ`
  obtain ⟨w,hw,hwf⟩ := Metric.eventually_nhds_iff_ball.mp fix
  obtain ⟨v,hv,hvs⟩ := Metric.eventually_nhds_iff_ball.mp (slope c0 (by rw [α0, kx]) ux)
  let δ := min (min ε r') (min w v)
  have hδ : 0 < δ := by positivity
  have δr' : δ ≤ r' := (min_le_left _ _).trans (min_le_right _ _)
  have δw : δ ≤ w := (min_le_right _ _).trans (min_le_left _ _)
  have δv : δ ≤ v := (min_le_right _ _).trans (min_le_right _ _)
  have cG0 : ∀ᶠ q in 𝓝 ((0:ℝ),(0:ℝ)), |G q| < δ := by
    have : Continuous fun q => |G q| := hG.continuous.abs
    exact (this.tendsto _).eventually (gt_mem_nhds (by simpa [g0] using hδ))
  obtain ⟨ρ₀,hρ₀,hρG⟩ := Metric.eventually_nhds_iff_ball.mp cG0
  let ρ := min ρ₀ δ/2
  have hρ : 0 < ρ := by positivity
  have ρδ : ρ < δ := by have := min_le_right ρ₀ δ; unfold ρ; linarith
  have ρρ : ρ < ρ₀ := by have := min_le_left ρ₀ δ; unfold ρ; linarith
  have pos {x : ℝ} (hx : 0 < x) (hx' : x < r') : 0 < β x ∧ 0 < β (-x) := by
    constructor
    · have := mono ⟨le_rfl,hr'⟩ ⟨hx.le,hx'⟩ hx; rwa [β0] at this
    · have := anti ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ (show -x < 0 by linarith)
      rwa [β0] at this
  have bsmall {x : ℝ} (hx : 0 < x) (hx' : x < r') :
      ∀ᶠ a in 𝓝 (0:ℝ), b a < β x ∧ b a < β (-x) := by
    have : Continuous b := by unfold b; fun_prop
    have z : b 0 = 0 := by simp [b]
    exact ((this.tendsto 0).eventually (gt_mem_nhds (by rw [z]; exact (pos hx hx').1))).and
      ((this.tendsto 0).eventually (gt_mem_nhds (by rw [z]; exact (pos hx hx').2)))
  -- the two solutions of `α(x) = a`
  have sol (a : ℝ) : ∃ xm xp : ℝ, (0 < b a → b a < β ρ → b a < β (-ρ) →
      (-ρ < xm ∧ xm < 0 ∧ β xm = b a) ∧ 0 < xp ∧ xp < ρ ∧ β xp = b a) := by
    by_cases h : 0 < b a ∧ b a < β ρ ∧ b a < β (-ρ)
    · obtain ⟨p,h1,h2⟩ := h
      have sub1 : Icc 0 ρ ⊆ ball (0:ℝ) r := fun x hx => by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1,hx.2]
      have sub2 : Icc (-ρ) 0 ⊆ ball (0:ℝ) r := fun x hx => by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1,hx.2]
      obtain ⟨xp,hp,ep⟩ := intermediate_value_Ioo hρ.le (βc.mono sub1)
        (show b a ∈ Ioo (β 0) (β ρ) from ⟨by rw [β0]; exact p,h1⟩)
      obtain ⟨xm,hm,em⟩ := intermediate_value_Ioo' (by linarith : -ρ ≤ 0) (βc.mono sub2)
        (show b a ∈ Ioo (β 0) (β (-ρ)) from ⟨by rw [β0]; exact p,h2⟩)
      exact ⟨xm,xp,fun _ _ _ => ⟨⟨hm.1,hm.2,em⟩,hp.1,hp.2,ep⟩⟩
    · exact ⟨0,0,fun p h1 h2 => absurd ⟨p,h1,h2⟩ h⟩
  choose xm xp hx using sol
  have sign (a : ℝ) : c*m*a < 0 ↔ 0 < b a := by
    have e : b a = -(c*m*a)/c^2 := by simp only [b]; field_simp
    rw [e, div_pos_iff_of_pos_right (by positivity), neg_pos]
  have ρr' : ρ < r' := by linarith
  refine ⟨δ,hδ,(min_le_left _ _).trans (min_le_left _ _),xm,xp,?_,?_⟩
  · -- both points tend to `0`
    intro ρ' hρ'
    let t := min ρ' ρ
    have tp : 0 < t := by positivity
    have tr : t < r' := (min_le_right _ _).trans_lt ρr'
    filter_upwards [bsmall hρ ρr', bsmall tp tr] with a h1 h2 ha
    obtain ⟨⟨m1,m2,m3⟩,p1,p2,p3⟩ := hx a ((sign a).mp ha) h1.1 h1.2
    have tt : t ≤ ρ' := min_le_left _ _
    constructor
    · rw [abs_of_neg m2]
      have := (anti.lt_iff_gt ⟨by linarith,m2.le⟩ ⟨by linarith,by linarith⟩).mp
        (show β (xm a) < β (-t) by rw [m3]; exact h2.2)
      linarith
    · rw [abs_of_pos p1]
      have := (mono.lt_iff_lt ⟨p1.le,by linarith⟩ ⟨tp.le,tr⟩).mp
        (show β (xp a) < β t by rw [p3]; exact h2.1)
      linarith
  · filter_upwards [bsmall hρ ρr', h0, Metric.ball_mem_nhds (0:ℝ) hs, Metric.ball_mem_nhds (0:ℝ) hw,
      Metric.ball_mem_nhds (0:ℝ) hρ₀] with a h1 a0 as aw aρ
    have sp := split hG a0
    -- a point of period two is a zero of `k`, so it lies on the curve
    have onCurve {x : ℝ} (hx : |x| < δ) (x0 : x ≠ 0) (h : G (a,G (a,x)) = x) :
        a = α x ∧ β x = b a := by
      have e : x + x * K G (a,x) = x := (sp x).symm.trans h
      have kz : K G (a,x) = 0 := by
        have : x * K G (a,x) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left x0
      have := (root x (by rw [mem_ball_zero_iff]; exact hx.trans_le (δr'.trans r'r)) a as).mp kz
      exact ⟨this,by simp only [β, b, ← this]⟩
    have perNe {x : ℝ} (h : Per G a δ x) : x ≠ 0 := by
      rintro rfl; exact h.2.2.2 a0
    constructor
    · intro ha x h
      obtain ⟨_,e⟩ := onCurve h.1 (perNe h) h.2.2.1
      have bx : 0 < β x := by
        have hx := abs_lt.mp h.1
        rcases lt_or_gt_of_ne (perNe h) with n | p
        · have := (pos (x := -x) (by linarith) (by linarith)).2; rwa [neg_neg] at this
        · exact (pos p (by linarith)).1
      rw [e, ← sign] at bx
      linarith
    · intro ha
      obtain ⟨⟨m1,m2,m3⟩,p1,p2,p3⟩ := hx a ((sign a).mp ha) h1.1 h1.2
      have only {x : ℝ} (hx : |x| < δ) (x0 : x ≠ 0) (e : β x = b a) : x = xm a ∨ x = xp a := by
        have hx := abs_lt.mp hx
        rcases lt_or_gt_of_ne x0 with n | p
        · exact .inl (anti.injOn ⟨by linarith,n.le⟩ ⟨by linarith,m2.le⟩ (e.trans m3.symm))
        · exact .inr (mono.injOn ⟨p.le,by linarith⟩ ⟨p1.le,by linarith⟩ (e.trans p3.symm))
      have zero {x : ℝ} (hx : |x| < ρ) (e : β x = b a) : a = α x ∧ G (a,G (a,x)) = x := by
        have ea : a = α x := (mul_left_cancel₀ mc e).symm
        have kz := (root x (by rw [mem_ball_zero_iff]; exact hx.trans (by linarith)) a as).mpr ea
        exact ⟨ea,(sp x).trans (by rw [kz]; ring)⟩
      have absp : |xp a| < ρ := by rw [abs_of_pos p1]; exact p2
      have absm : |xm a| < ρ := by rw [abs_of_neg m2]; linarith
      obtain ⟨cp,hp⟩ := zero absp p3
      obtain ⟨cm,hm'⟩ := zero absm m3
      -- the image `y` of `x₊` is `x₋`
      have yd : |G (a,xp a)| < δ := hρG _ (by
        rw [← Prod.zero_eq_mk, mem_ball_zero_iff, Prod.norm_def]
        exact max_lt (by simpa using aρ) (by simpa using absp.trans ρρ))
      have y0 : G (a,xp a) ≠ 0 := fun z => by rw [z, a0] at hp; exact p1.ne hp
      have yy : G (a,G (a,G (a,xp a))) = G (a,xp a) := by rw [hp]
      have im : G (a,xp a) = xm a := by
        refine (only yd y0 (onCurve yd y0 yy).2).resolve_right fun e => ?_
        have := hwf (a,xp a) (by
          rw [← Prod.zero_eq_mk, mem_ball_zero_iff, Prod.norm_def]
          exact max_lt (by simpa using aw) (absp.trans (by linarith))) e
        exact p1.ne' this
      refine ⟨m2,p1,by rw [← im]; exact hp,im,
        fun x h => only h.1 (perNe h) (onCurve h.1 (perNe h) h.2.2.1).2,?_⟩
      intro x hx
      have data : x ≠ 0 ∧ |x| < ρ ∧ a = α x := by
        rcases hx with rfl | rfl
        · exact ⟨m2.ne,absm,cm⟩
        · exact ⟨p1.ne',absp,cp⟩
      obtain ⟨x0,xρ,ea⟩ := data
      have kz : K G (a,x) = 0 :=
        (root x (by rw [mem_ball_zero_iff]; exact xρ.trans (by linarith)) a as).mpr ea
      have dK := inX ((K_smooth hG).differentiable (by simp) (a,x))
      have D : HasDerivAt (fun y => G (a,G (a,y))) (1 + x * Dx (K G) (α x,x)) x := by
        have := (hasDerivAt_id x).add ((hasDerivAt_id x).mul dK)
        refine (this.congr_of_eventuallyEq (.of_forall fun y => sp y)).congr_deriv ?_
        rw [kz, ← ea]; simp
      rw [D.deriv]
      exact hvs x (by rw [mem_ball_zero_iff]; exact xρ.trans (by linarith)) x0

/-- Step 5. On which side the fixed point is attracting. -/
lemma sides {l : ℝ → ℝ} {m : ℝ} (hm : m ≠ 0) (l0 : l 0 = -1) (hl : HasDerivAt l m 0) :
    ∀ᶠ a in 𝓝 (0:ℝ), a ≠ 0 → (m*a < 0 ↔ 1 < |l a|) ∧ (0 < m*a ↔ |l a| < 1) := by
  have near := (hasDerivAt_iff_tendsto_slope.mp hl).eventually (ball_mem_nhds _ (abs_pos.mpr hm))
  have neg := hl.continuousAt.eventually (gt_mem_nhds (show l 0 < 0 by rw [l0]; norm_num))
  filter_upwards [eventually_nhdsWithin_iff.mp near, neg] with a ha la a0
  have h := ha a0
  rw [Real.dist_eq, slope_def_field, l0, sub_zero] at h
  set σ := (l a - -1)/a with hσ
  have e : l a = -1 + a*σ := by rw [hσ]; field_simp; ring
  have q : 0 < σ*m := by
    have := sq_lt_sq.mpr h
    nlinarith [sq_nonneg σ]
  have p : 0 < (a*σ)*(m*a) := by
    have : (a*σ)*(m*a) = a^2*(σ*m) := by ring
    rw [this]; positivity
  rw [abs_of_neg la, e]
  constructor <;> constructor <;> intro h' <;> nlinarith

/-- `top.dynamics.period-doubling.proof`. The function `f` is three times continuously
differentiable near `(0,0)`; `λ(a)` is the derivative at the fixed point `p(a)`. -/
theorem cert {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 3 f (0,0)) (f0 : f (0,0) = 0)
    (f1 : deriv (fun x => f (0,x)) 0 = -1) :
    ∃ η > 0, ∃ δ > 0, ∃ p : ℝ → ℝ,
      -- (a)
      (∀ a, |a| < η → |p a| < δ ∧ f (a,p a) = p a ∧ ∀ x, |x| < δ → f (a,x) = x → x = p a) ∧
      ContDiffOn ℝ 3 p (Ioo (-η) η) ∧ p 0 = 0 ∧
      ∀ (l : ℝ → ℝ) (c : ℝ), (l = fun a => deriv (fun x => f (a,x)) (p a)) →
        c = 1/2*(iteratedDeriv 2 (fun x => f (0,x)) 0)^2 +
          1/3*iteratedDeriv 3 (fun x => f (0,x)) 0 →
        deriv l 0 ≠ 0 → c ≠ 0 →
      -- (b)
      ∃ η' > 0, η' ≤ η ∧ ∃ δ' > 0, δ' ≤ δ ∧ ∃ xm xp : ℝ → ℝ,
        Tendsto xm (𝓝[{a | c*deriv l 0*a < 0}] 0) (𝓝 0) ∧
        Tendsto xp (𝓝[{a | c*deriv l 0*a < 0}] 0) (𝓝 0) ∧
        ∀ a, a ≠ 0 → |a| < η' → |p a| < δ' ∧
          (0 < c*deriv l 0*a → ∀ x, ¬Per f a δ' x) ∧
          (c*deriv l 0*a < 0 → xm a < p a ∧ p a < xp a ∧
            f (a,xm a) = xp a ∧ f (a,xp a) = xm a ∧ Per f a δ' (xm a) ∧ Per f a δ' (xp a) ∧
            (∀ x, Per f a δ' x → x = xm a ∨ x = xp a) ∧
            -- (c)
            ∀ x, x = xm a ∨ x = xp a →
              (0 < c → deriv (fun y => f (a,f (a,y))) x ∈ Ioo 0 1) ∧
              (c < 0 → 1 < deriv (fun y => f (a,f (a,y))) x)) ∧
          (0 < c → (c*deriv l 0*a < 0 ↔ 1 < |l a|)) ∧
          (c < 0 → (c*deriv l 0*a < 0 ↔ |l a| < 1)) := by
  -- Step 1. The fixed point
  have df := hf.differentiableAt (by simp)
  have hx1 : Dx f (0,0) = -1 := by rw [← f1]; exact (inX df).deriv.symm
  let F : ℝ × ℝ → ℝ := fun q => f q - q.2
  have hF : ContDiffAt ℝ 3 F (0,0) := hf.sub contDiffAt_snd
  have hx2 : Dx F (0,0) ≠ 0 := by
    have := (inX (hF.differentiableAt (by simp))).unique ((inX df).sub (hasDerivAt_id 0))
    rw [this, hx1]; norm_num
  obtain ⟨η,hη,δ,hδ,p,p0,cp,hp⟩ := implicitX (n := 2) (F := F) (by exact_mod_cast hF)
    (by simp [F, f0]) hx2
  have b0 {a t : ℝ} : a ∈ ball (0:ℝ) t ↔ |a| < t := by rw [mem_ball_zero_iff, Real.norm_eq_abs]
  have partA (a) (ha : |a| < η) :
      |p a| < δ ∧ f (a,p a) = p a ∧ ∀ x, |x| < δ → f (a,x) = x → x = p a := by
    obtain ⟨h1,h2,-⟩ := hp a (b0.mpr ha)
    exact ⟨b0.mp h1,sub_eq_zero.mp ((h2 _ h1).mpr rfl),
      fun x hx e => (h2 x (b0.mpr hx)).mp (sub_eq_zero.mpr e)⟩
  refine ⟨η,hη,δ,hδ,p,partA,?_,p0,?_⟩
  · have : ball (0:ℝ) η = Ioo (-η) η := by rw [Real.ball_eq_Ioo]; simp
    rw [← this]; exact_mod_cast cp
  intro l c hl hc m0 c0
  have pc : ContDiffAt ℝ 3 p 0 := by
    have := cp.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hη)); exact_mod_cast this
  -- move the fixed point to `0`
  let g : ℝ × ℝ → ℝ := fun q => f (q.1,p q.1+q.2) - p q.1
  have hg : ContDiffAt ℝ 3 g 0 := by
    have p1 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ => p q.1) 0 := pc.comp (0 : ℝ × ℝ) contDiffAt_fst
    refine ContDiffAt.sub (ContDiffAt.comp (g := f) (0 : ℝ × ℝ) ?_
      (contDiffAt_fst.prodMk (p1.add contDiffAt_snd))) p1
    simpa [p0] using hf
  obtain ⟨G,hG,eG⟩ := extend hg
  have eG : ∀ᶠ q in 𝓝 ((0:ℝ),(0:ℝ)), G q = g q := eG
  have axis : Tendsto (fun a : ℝ => (a,(0:ℝ))) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have small : ∀ᶠ a in 𝓝 (0:ℝ), |a| < η := by
    filter_upwards [ball_mem_nhds (0:ℝ) hη] with a ha using b0.mp ha
  have h0 : ∀ᶠ a in 𝓝 (0:ℝ), G (a,0) = 0 := by
    filter_upwards [axis.eventually eG, small] with a h ha
    rw [h]; simp [g, (partA a ha).2.1]
  have germ : ∀ᶠ a in 𝓝 (0:ℝ), Dx G (a,0) = l a := by
    filter_upwards [axis.eventually (eventually_eventually_nhds.mpr eG)] with a h
    have line : Tendsto (fun x : ℝ => (a,x)) (𝓝 0) (𝓝 (a,0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have e : (fun x => G (a,x)) =ᶠ[𝓝 0] fun x => f (a,p a+x) - p a := line.eventually h
    rw [← (inX (hG.differentiable (by simp) (a,0))).deriv, e.deriv_eq, deriv_sub_const,
      deriv_comp_const_add (fun x => f (a,x)), add_zero, hl]
  have l0 : l 0 = -1 := by rw [hl]; simp only [p0]; exact f1
  have h1 : Dx G (0,0) = -1 := germ.self_of_nhds.trans l0
  have hm : HasDerivAt (fun a => Dx G (a,0)) (deriv l 0) 0 := by
    have d : DifferentiableAt ℝ (fun a => Dx G (a,0)) 0 :=
      (inA ((smoothX (n := 2) (by exact_mod_cast hG)).differentiable (by simp) (0,0))).differentiableAt
    rw [← EventuallyEq.deriv_eq germ]
    exact d.hasDerivAt
  have hml : HasDerivAt l (deriv l 0) 0 := hm.congr_of_eventuallyEq (germ.mono fun a h => h.symm)
  have pcont : ContinuousAt p 0 := pc.continuousAt
  have fix : ∀ᶠ q in 𝓝 ((0:ℝ),(0:ℝ)), G q = q.2 → q.2 = 0 := by
    have c1 : ContinuousAt (fun q : ℝ × ℝ => |p q.1+q.2|) (0,0) :=
      ((ContinuousAt.comp (f := Prod.fst) (x := ((0:ℝ),(0:ℝ))) pcont continuousAt_fst).add
        continuousAt_snd).abs
    have c2 := (continuous_fst.tendsto ((0:ℝ),(0:ℝ))).eventually small
    filter_upwards [eG, c2, c1.eventually (gt_mem_nhds (show |p 0+0| < δ by simpa [p0] using hδ))]
      with q h1 h2 h3 h4
    rw [h1] at h4
    have := (partA q.1 h2).2.2 _ h3 (by simp only [g] at h4; linarith)
    linarith
  have hc' : c = 1/2*(iteratedDeriv 2 (fun x => G (0,x)) 0)^2 +
      1/3*iteratedDeriv 3 (fun x => G (0,x)) 0 := by
    have line : Tendsto (fun x : ℝ => ((0:ℝ),x)) (𝓝 0) (𝓝 (0,0)) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    have e : (fun x => G (0,x)) =ᶠ[𝓝 0] fun x => f (0,x) :=
      (line.eventually eG).mono fun x h => by simpa [g, p0] using h
    rw [e.iteratedDeriv_eq 2, e.iteratedDeriv_eq 3]; exact hc
  -- a square on which `G = g`
  obtain ⟨ε,hε,box⟩ := Metric.eventually_nhds_iff_ball.mp eG
  have box {a x : ℝ} (ha : |a| < ε) (hx : |x| < ε) : f (a,p a+x) = p a + G (a,x) := by
    have := box (a,x) (by
      rw [← Prod.zero_eq_mk, mem_ball_zero_iff, Prod.norm_def]; exact max_lt ha hx)
    rw [this]; simp [g]
  obtain ⟨ρ,hρ,ρε,ym,yp,lim,main⟩ := core hG h0 h1 fix hm m0 c0 hc' (lt_min hε hδ)
  have ρ1 : ρ ≤ ε := ρε.trans (min_le_left _ _)
  have ρ2 : ρ ≤ δ := ρε.trans (min_le_right _ _)
  have psmall : ∀ t > 0, ∀ᶠ a in 𝓝 (0:ℝ), |p a| < t := fun t ht =>
    pcont.abs.eventually (gt_mem_nhds (by simpa [p0] using ht))
  have as : ∀ᶠ a in 𝓝 (0:ℝ), |a| < ε := by
    filter_upwards [ball_mem_nhds (0:ℝ) hε] with a ha using b0.mp ha
  obtain ⟨η',hη',all⟩ := Metric.eventually_nhds_iff_ball.mp
    (main.and ((lim (ρ/4) (by positivity)).and ((psmall (ρ/4) (by positivity)).and
      (as.and (sides m0 l0 hml)))))
  have tend {y : ℝ → ℝ} (hy : ∀ t > 0, ∀ᶠ a in 𝓝 (0:ℝ), c*deriv l 0*a < 0 → |y a| < t) :
      Tendsto (fun a => p a + y a) (𝓝[{a | c*deriv l 0*a < 0}] 0) (𝓝 0) := by
    have y0 : Tendsto y (𝓝[{a | c*deriv l 0*a < 0}] 0) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun t ht => eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [hy t ht] with a h ha
      rw [Real.dist_eq, sub_zero]; exact h ha
    have := (pcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {a | c*deriv l 0*a < 0}))).add y0
    rwa [p0, add_zero] at this
  refine ⟨min η' η,lt_min hη' hη,min_le_right _ _,ρ/2,by positivity,by linarith,
    fun a => p a + ym a,fun a => p a + yp a,
    tend fun t ht => (lim t ht).mono fun a h ha => (h ha).1,
    tend fun t ht => (lim t ht).mono fun a h ha => (h ha).2,?_⟩
  intro a a0 ha
  obtain ⟨⟨none,some⟩,sm,pa,aε,side⟩ := all a (b0.mpr (ha.trans_le (min_le_left _ _)))
  have pa' := abs_lt.mp pa
  -- orbits of `f` are translated orbits of `G`
  have back {x : ℝ} (h : Per f a (ρ/2) x) : Per G a ρ (x - p a) := by
    obtain ⟨x1,x2,x3,x4⟩ := h
    have x1 := abs_lt.mp x1
    have x2 := abs_lt.mp x2
    have z1 : |x - p a| < ρ := abs_lt.mpr ⟨by linarith,by linarith⟩
    have z2 : |f (a,x) - p a| < ρ := abs_lt.mpr ⟨by linarith,by linarith⟩
    have e1 : G (a,x - p a) = f (a,x) - p a := by
      have := box aε (z1.trans_le ρ1)
      rw [add_sub_cancel] at this; linarith
    have e2 : G (a,f (a,x) - p a) = x - p a := by
      have := box aε (z2.trans_le ρ1)
      rw [add_sub_cancel, x3] at this; linarith
    exact ⟨z1,by rw [e1]; exact z2,by rw [e1,e2],by rw [e1]; exact fun h => x4 (by linarith)⟩
  refine ⟨pa.trans (by linarith),fun s x h => none s _ (back h),fun s => ?_,?_,?_⟩
  · obtain ⟨n,q,im,ip,only,ders⟩ := some s
    obtain ⟨sm1,sm2⟩ := sm s
    have sm1' := abs_lt.mp sm1
    have sm2' := abs_lt.mp sm2
    have fm : f (a,p a + ym a) = p a + yp a := by rw [box aε (sm1.trans (by linarith)), im]
    have fp : f (a,p a + yp a) = p a + ym a := by rw [box aε (sm2.trans (by linarith)), ip]
    have bm : |p a + ym a| < ρ/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have bp : |p a + yp a| < ρ/2 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have dd {y : ℝ} (y1 : |y| < ε) (y2 : |G (a,y)| < ε) :
        deriv (fun z => f (a,f (a,z))) (p a + y) = deriv (fun z => G (a,G (a,z))) y := by
      have cG : Continuous fun z => G (a,z - p a) :=
        hG.continuous.comp (continuous_const.prodMk (continuous_id.sub continuous_const))
      have n1 : ∀ᶠ z in 𝓝 (p a + y), |z - p a| < ε :=
        ((continuous_id.sub continuous_const).abs.tendsto (p a + y)).eventually
          (gt_mem_nhds (by simpa using y1))
      have n2 : ∀ᶠ z in 𝓝 (p a + y), |G (a,z - p a)| < ε :=
        (cG.abs.tendsto (p a + y)).eventually (gt_mem_nhds (by simpa using y2))
      have e : (fun z => f (a,f (a,z))) =ᶠ[𝓝 (p a + y)] fun z => p a + G (a,G (a,z - p a)) := by
        filter_upwards [n1,n2] with z z1 z2
        have := box aε z1
        rw [add_sub_cancel] at this
        rw [this, box aε z2]
      rw [e.deriv_eq, deriv_const_add, deriv_comp_sub_const (fun z => G (a,G (a,z))),
        add_sub_cancel_left]
    refine ⟨by linarith,by linarith,fm,fp,⟨bm,by rw [fm]; exact bp,by rw [fm,fp],
      by rw [fm]; intro h; linarith⟩,⟨bp,by rw [fp]; exact bm,by rw [fp,fm],
      by rw [fp]; intro h; linarith⟩,fun x h => ?_,?_⟩
    · rcases only _ (back h) with h | h
      · left; linarith
      · right; linarith
    · rintro x (rfl | rfl)
      · rw [dd (sm1.trans (by linarith)) (by rw [im]; exact sm2.trans (by linarith))]
        exact ders _ (.inl rfl)
      · rw [dd (sm2.trans (by linarith)) (by rw [ip]; exact sm1.trans (by linarith))]
        exact ders _ (.inr rfl)
  · intro cp
    rw [← (side a0).1, mul_assoc]
    exact ⟨fun h => by by_contra k; nlinarith,fun h => mul_neg_of_pos_of_neg cp h⟩
  · intro cn
    rw [← (side a0).2, mul_assoc]
    exact ⟨fun h => by by_contra k; nlinarith,fun h => mul_neg_of_neg_of_pos cn h⟩
end Arche.Lessons.IntervalAndLattices.PeriodDoubling
