import Mathlib
import Arche.Lessons.ComplexAnalysis.Schwarz
import Arche.Lessons.Conformal.Injective
import Arche.Lessons.Conformal.Star
import Arche.Lessons.Univalent.Operations
import Arche.Lessons.Univalent.SharedB

open Set Filter Metric Topology Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Arche.Lessons.Univalent.Approximation
open Defs SharedB Arche.Lessons.Conformal

/-- Injective holomorphic maps of the disc into itself that fix the origin. -/
structure Self (h : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ h D
  maps : MapsTo h D D
  inj : InjOn h D
  zero : h 0 = 0

variable {h h₁ : ℂ → ℂ} {p b z w : ℂ} {r η : ℝ}

/-- The numbers `ϱ u`, `ϱ`, `A`, `B` of `h = ϱ u (z + A z² + B z³ + ⋯)`. -/
def lead (h : ℂ → ℂ) : ℂ := coeff h 1
def rho (h : ℂ → ℂ) : ℝ := ‖lead h‖
def A (h : ℂ → ℂ) : ℂ := coeff h 2 / coeff h 1
def B (h : ℂ → ℂ) : ℂ := coeff h 3 / coeff h 1

lemma Self.lead_ne (s : Self h) : lead h ≠ 0 := by
  rw [lead,coeff_one]
  exact (Injective.injective open_D s.diff s.inj).1 0 zero_mem

lemma Self.rho_pos (s : Self h) : 0 < rho h := norm_pos_iff.mpr s.lead_ne

lemma Self.rho_le (s : Self h) : rho h ≤ 1 := by
  rw [rho,lead,coeff_one]
  exact (ComplexAnalysis.Schwarz.schwarz s.diff s.maps s.zero).2.1

/-! ### Step 1 -/

/-- The involution `m_a` of the disc. -/
def m (a w : ℂ) : ℂ := (a - w) / (1 - conj a * w)

/-- The map of degree two. -/
def q (b w : ℂ) : ℂ := w * ((b - w) / (1 - conj b * w))

lemma den (ha : p ∈ D) (hw : w ∈ D) : 1 - conj p * w ≠ 0 :=
  den_ne (by simpa using (mem_D.mp ha).le) hw

lemma m_eq (a w : ℂ) : m a w = -ComplexAnalysis.Schwarz.phi a w := by
  rw [m,ComplexAnalysis.Schwarz.phi,← neg_div,neg_sub]

lemma m_sym (ha : p ∈ D) : DifferentiableOn ℂ (m p) D ∧ MapsTo (m p) D D := by
  have s := ComplexAnalysis.Schwarz.classification.mpr
    ⟨p,ha,-1,by simp,fun z _ => rfl⟩
  have e : (fun z => -1 * ComplexAnalysis.Schwarz.phi p z) = m p := by
    funext z; rw [m_eq]; ring
  rw [e] at s
  exact ⟨s.1,s.2.1⟩

lemma m_m (ha : p ∈ D) (hw : w ∈ D) : m p (m p w) = w := by
  have h1 := den ha hw
  have h2 := den ha ((m_sym ha).2 hw)
  have e : m p w * (1 - conj p * w) = p - w := div_mul_cancel₀ _ h1
  rw [m,div_eq_iff h2]
  linear_combination -e

/-- Numerator and denominator are differences of squares. -/
lemma squares {β γ w : ℂ} (n1 : 1 - γ*w ≠ 0) (n2 : 1 + γ*β ≠ 0) (n3 : 1 - γ*β ≠ 0)
    (n4 : 1 - 2*γ/(1+γ*β)*w ≠ 0) :
    (β^2 - ((β-w)/(1-γ*w))^2) / (1 - γ^2*((β-w)/(1-γ*w))^2) =
      w * ((2*β/(1+γ*β) - w) / (1 - 2*γ/(1+γ*β)*w)) := by
  have e4 : 1 - 2*γ/(1+γ*β)*w = (1 + γ*β - 2*γ*w)/(1+γ*β) := by field_simp
  have n1' : 1 - w*γ ≠ 0 := by rwa [mul_comm]
  have n5 : 1 + γ*β - 2*γ*w ≠ 0 := by
    intro e
    rw [e4,e,zero_div] at n4
    exact n4 rfl
  have e1 : β^2 - ((β-w)/(1-γ*w))^2 = w*(1-γ*β)*(2*β-(1+γ*β)*w)/(1-γ*w)^2 := by
    field_simp; ring
  have e2 : 1 - γ^2*((β-w)/(1-γ*w))^2 = (1-γ*β)*(1+γ*β-2*γ*w)/(1-γ*w)^2 := by
    field_simp; ring
  rw [e1,e2,e4]
  field_simp

/-- The first step: one square root. -/
lemma step1 (s : Self h) (hp : p ∈ D) (om : ∀ z ∈ D, h z ≠ p) :
    ∃ (h₁ : ℂ → ℂ) (b : ℂ), Self h₁ ∧ ‖b‖ = 2 * √‖p‖ / (1 + ‖p‖) ∧
      ∀ z ∈ D, h z = q b (h₁ z) := by
  have d1 : DifferentiableOn ℂ (fun z => m p (h z)) D := (m_sym hp).1.comp s.diff s.maps
  obtain ⟨g,t,-,dt,ht⟩ := (Arche.Lessons.Conformal.Star.star open_D zero_mem ((convex_ball _ _).starConvex zero_mem) d1).2
    (fun z hz => div_ne_zero (sub_ne_zero.mpr (om z hz).symm) (den hp (s.maps hz)))
  have sq (z) (hz : z ∈ D) : m p (h z) = t z ^ 2 := (ht z hz).2
  have mt : MapsTo t D D := by
    intro z hz
    have := mem_D.mp ((m_sym hp).2 (s.maps hz))
    rw [sq z hz,norm_pow] at this
    exact mem_D.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mp this)
  set β := t 0
  have hβ : β ∈ D := mt zero_mem
  have eβ : β^2 = p := by rw [← sq 0 zero_mem,s.zero]; simp [m]
  have cβ : 1 + conj β * β ≠ 0 := by
    have e : 1 + conj β * β = ((1 + ‖β‖^2 : ℝ) : ℂ) := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [e,ofReal_ne_zero]; positivity
  have dβ : 1 - conj β * β ≠ 0 := den hβ hβ
  let h₁ := fun z => m β (t z)
  let b := 2 * β / (1 + conj β * β)
  have m1 : MapsTo h₁ D D := (m_sym hβ).2.comp mt
  have nb : ‖b‖ = 2 * √‖p‖ / (1 + ‖p‖) := by
    have e : 1 + conj β * β = ((1 + ‖β‖^2 : ℝ) : ℂ) := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]; push_cast; rfl
    have : ‖p‖ = ‖β‖^2 := by rw [← eβ,norm_pow]
    rw [this,Real.sqrt_sq (norm_nonneg _)]
    simp only [b]
    rw [e,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    simp
  have hb : ‖b‖ ≤ 1 := by
    rw [nb,div_le_one (by positivity)]
    nlinarith [Real.sq_sqrt (norm_nonneg p),_root_.sq_nonneg (√‖p‖ - 1)]
  have cb : conj b = 2 * conj β / (1 + conj β * β) := by
    simp only [b,map_div₀,map_mul,map_add,map_one,conj_conj,map_ofNat]
    rw [mul_comm β]
  have eq (z) (hz : z ∈ D) : h z = q b (h₁ z) := by
    have w1 := m1 hz
    have e1 : h z = m p ((m β (h₁ z))^2) := by
      rw [show m β (h₁ z) = t z from m_m hβ (mt hz),← sq z hz,m_m hp (s.maps hz)]
    have n1 := den hβ w1
    have n2 := den_ne (c := conj b) (by simpa using hb) w1
    rw [e1]
    generalize h₁ z = w at *
    rw [cb] at n2
    rw [m,q,cb,← eβ,m,map_pow]
    exact squares n1 cβ dβ n2
  refine ⟨h₁,b,⟨(m_sym hβ).1.comp dt mt,m1,fun z hz w hw e => s.inj hz hw ?_,?_⟩,nb,eq⟩
  · rw [eq z hz,eq w hw,e]
  · simp [h₁,m,β]

/-! ### Step 2 -/

/-- The expansion of `q ∘ h₁` up to the third order. -/
lemma compose (d : DifferentiableOn ℂ h D) {R : ℂ → ℂ} {a β c : ℂ} (cR : ContinuousAt R 0)
    (d₁ : DifferentiableOn ℂ h₁ D) (m₁ : MapsTo h₁ D D)
    (b0 : b ≠ 0) (hb : ‖b‖ < 1) (eq : ∀ z ∈ D, h z = q b (h₁ z))
    (e₁ : ∀ z, h₁ z = c * (z + a * z^2 + β * z^3 + z^4 * R z)) {e : ℂ} (he : e = conj b - 1/b) :
    coeff h 1 = b*c ∧ coeff h 2 = b*c*(a + e*c) ∧
      coeff h 3 = b*c*(β + 2*e*c*a + e*conj b*c^2) := by
  have ch := (d₁.differentiableAt (nhds_D zero_mem)).continuousAt
  obtain ⟨T,cT,hT⟩ : ∃ T : ℂ → ℂ, ContinuousAt T 0 ∧
      ∀ z, T z = e * conj b^2 / (1 - conj b * h₁ z) :=
    ⟨_,ContinuousAt.div continuousAt_const (continuousAt_const.sub (continuousAt_const.mul ch))
      (show 1 - conj b * h₁ 0 ≠ 0 by rw [show h₁ 0 = 0 by rw [e₁ 0]; ring]; simp),fun _ => rfl⟩
  let Y := fun z => β + z*R z
  let U := fun z => a + z*Y z
  have cY : ContinuousAt Y 0 := continuousAt_const.add (continuousAt_id.mul cR)
  have cU : ContinuousAt U 0 := continuousAt_const.add (continuousAt_id.mul cY)
  have cS : ContinuousAt (fun z => b*c*(R z + e*c*(2*Y z + U z^2)
      + e*conj b*c^2*(U z*(3 + 3*z*U z + z^2*U z^2)) + c^3*(1 + z*U z)^4*T z)) 0 := by
    fun_prop
  refine coeffs_of d cS ?_
  filter_upwards [nhds_D zero_mem] with z hz
  have n := den_ne (c := conj b) (by simpa using hb.le) (m₁ hz)
  have qe : q b (h₁ z) = b*(h₁ z + e*h₁ z^2 + e*conj b*h₁ z^3 + h₁ z^4*T z) := by
    rw [hT z,q,he]
    generalize h₁ z = w at *
    generalize conj b = γ at *
    have n' : 1 - w*γ ≠ 0 := by rwa [mul_comm]
    field_simp
    ring
  rw [eq z hz,qe]
  generalize T z = t
  rw [e₁ z]
  simp only [U,Y]
  ring

/-- The second step: the change of the coefficients. -/
lemma step2 (s : Self h) (s₁ : Self h₁) (nb : 0 < ‖b‖) (hb : ‖b‖ < 1)
    (eq : ∀ z ∈ D, h z = q b (h₁ z)) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ rho h = ‖b‖ * rho h₁ ∧
      A h = A h₁ - κ * ((1 + ‖b‖) / ‖b‖ * (rho h₁ - rho h) : ℝ) ∧
      B h - A h ^ 2 = B h₁ - A h₁ ^ 2 - κ^2 * ((rho h₁^2 - rho h^2) / ‖b‖^2 : ℝ) := by
  have b0 : b ≠ 0 := norm_pos_iff.mp nb
  set c := lead h₁ with hc
  have c0 : c ≠ 0 := s₁.lead_ne
  obtain ⟨R,dR,eR⟩ := expand3 s₁.diff s₁.zero
  have cR := (dR.differentiableAt (nhds_D zero_mem)).continuousAt
  have eR' (z) : h₁ z = c * (z + A h₁ * z^2 + B h₁ * z^3 + z^4 * (R z / c)) := by
    rw [eR z]
    simp only [A,B]
    change c * z + _ + _ + _ = c * (z + _ / c * _ + _ / c * _ + _)
    field_simp
  set a := A h₁
  set β := B h₁
  obtain ⟨e,he⟩ : ∃ e, e = conj b - 1/b := ⟨_,rfl⟩
  obtain ⟨k1,k2,k3⟩ := compose s.diff (cR.div_const c) s₁.diff s₁.maps b0 hb eq eR' he
  have bc : b*c ≠ 0 := mul_ne_zero b0 c0
  have eA : A h = a + e*c := by rw [A,k1,k2]; field_simp
  have eB : B h = β + 2*e*c*a + e*conj b*c^2 := by rw [B,k1,k3]; field_simp
  have er : rho h = ‖b‖ * rho h₁ := by rw [rho,lead,k1,norm_mul]; rfl
  have rp : (rho h₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr s₁.rho_pos.ne'
  have bp : (‖b‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr nb.ne'
  have bb : conj b * b = (‖b‖:ℂ)^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]; push_cast; rfl
  have ee : e = -(1 - (‖b‖:ℂ)^2)/b := by
    rw [he,← bb]; field_simp; ring
  refine ⟨c / rho h₁ * ‖b‖ / b,?_,er,?_,?_⟩
  · have : ‖c‖ = rho h₁ := rfl
    rw [norm_div,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,norm_norm,this,
      Real.norm_of_nonneg s₁.rho_pos.le]
    have := s₁.rho_pos.ne'
    field_simp
  · rw [eA,ee,er]
    push_cast
    field_simp
    ring
  · have : e*(conj b - e)*c^2 = -(1 - (‖b‖:ℂ)^2)/b^2*c^2 := by
      have : conj b - e = 1/b := by rw [he]; ring
      rw [this,ee]; field_simp
    have e2 : B h - A h^2 = β - a^2 + e*(conj b - e)*c^2 := by rw [eA,eB]; ring
    rw [e2,this,er]
    push_cast
    field_simp
    ring

/-! ### Step 3 -/

/-- The integral of `σ'/σ` over a circle has the exponential one: `σ` returns to its first value. -/
lemma around {σ : ℂ → ℂ} {V : Set ℂ} (o : IsOpen V) (d : DifferentiableOn ℂ σ V)
    (nz : ∀ w ∈ V, σ w ≠ 0) (r0 : 0 < r) (sub : sphere (0:ℂ) r ⊆ V) :
    exp (∮ w in C(0,r), deriv σ w / σ w) = 1 := by
  let u := fun t : ℝ => deriv (circleMap 0 r) t • (deriv σ (circleMap 0 r t) / σ (circleMap 0 r t))
  have mem (t : ℝ) : circleMap 0 r t ∈ V := sub (circleMap_mem_sphere 0 r0.le t)
  have cu : Continuous u := by
    have c1 : Continuous fun t : ℝ => deriv (circleMap 0 r) t := by
      simp only [deriv_circleMap]; fun_prop
    have c := (d.deriv o).continuousOn.div d.continuousOn nz
    exact c1.smul (c.comp_continuous (continuous_circleMap 0 r) mem)
  let F := fun t : ℝ => ∫ x in (0:ℝ)..t, u x
  have dF (t : ℝ) : HasDerivAt F (u t) t :=
    intervalIntegral.integral_hasDerivAt_right (cu.intervalIntegrable _ _)
      (cu.stronglyMeasurableAtFilter _ _) cu.continuousAt
  let k := fun t : ℝ => exp (-F t) * σ (circleMap 0 r t)
  have dk (t : ℝ) : HasDerivAt k 0 t := by
    have h1 := ((d.differentiableAt (o.mem_nhds (mem t))).hasDerivAt.scomp t
      (hasDerivAt_circleMap 0 r t))
    have h2 := ((dF t).neg.cexp).mul h1
    refine h2.congr_deriv ?_
    have := nz _ (mem t)
    simp only [u,deriv_circleMap,smul_eq_mul,Function.comp_def]
    field_simp
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (dk t).differentiableAt) (fun t => (dk t).deriv)
    (2*Real.pi) 0
  have F0 : F 0 = 0 := by simp [F]
  have per : circleMap 0 r (2*Real.pi) = circleMap 0 r 0 := by
    simpa using periodic_circleMap 0 r 0
  simp only [k,F0,per,neg_zero,exp_zero,one_mul] at e
  have e1 : exp (-F (2*Real.pi)) = 1 := mul_right_cancel₀ (nz _ (mem 0)) (by rw [e,one_mul])
  rw [exp_neg,inv_eq_one] at e1
  exact e1

/-- The third step: a circle in the image fills its disc. -/
lemma step3 (s : Self h) (r0 : 0 < r) (sub : sphere (0:ℂ) r ⊆ h '' D) :
    ball (0:ℂ) r ⊆ h '' D := by
  intro a ha
  by_contra no
  obtain ⟨g,t,-,dt,ht⟩ := (Arche.Lessons.Conformal.Star.star open_D zero_mem
    ((convex_ball _ _).starConvex zero_mem) (s.diff.sub_const a)).2
    (fun z hz e => no ⟨z,hz,sub_eq_zero.mp e⟩)
  obtain ⟨-,o,di⟩ := Injective.injective open_D s.diff s.inj
  let σ := t ∘ Function.invFunOn h D
  have dσ : DifferentiableOn ℂ σ (h '' D) := dt.comp di fun w hw => Function.invFunOn_mem hw
  have sq (w) (hw : w ∈ h '' D) : σ w^2 = w - a := by
    have e := (ht _ (Function.invFunOn_mem hw)).2
    rw [Function.invFunOn_eq hw] at e
    exact e.symm
  have nz (w) (hw : w ∈ h '' D) : σ w ≠ 0 := fun e => by
    have := sq w hw
    rw [e] at this
    apply no
    rwa [← sub_eq_zero.mp (this.symm.trans (by simp))]
  have half (w) (hw : w ∈ h '' D) : deriv σ w / σ w = 1/2 * (w - a)⁻¹ := by
    have h1 := ((dσ.differentiableAt (o.mem_nhds hw)).hasDerivAt.pow 2)
    have h2 : HasDerivAt (fun w => w - a) 1 w := (hasDerivAt_id w).sub_const a
    have ev : (σ^2) =ᶠ[𝓝 w] fun w => w - a := by
      filter_upwards [o.mem_nhds hw] with x hx using sq x hx
    have e := h1.unique (h2.congr_of_eventuallyEq ev)
    have n := nz w hw
    rw [← sq w hw]
    simp only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one] at e
    field_simp
    linear_combination e
  have e := around o dσ nz r0 sub
  rw [circleIntegral.integral_congr r0.le (fun w hw => half w (sub hw)),
    circleIntegral.integral_const_mul,circleIntegral.integral_sub_inv_of_mem_ball ha,
    show 1/2 * (2*(Real.pi:ℂ)*I) = Real.pi*I by ring,exp_pi_mul_I] at e
  norm_num at e

/-- Schwarz for the inverse function. -/
lemma schwarzInv (s : Self h) (r0 : 0 < r) (sub : ball (0:ℂ) r ⊆ h '' D) : r ≤ rho h := by
  rw [rho,lead,coeff_one]
  exact schwarz_inverse s.diff s.inj s.zero r0 sub

/-! ### Step 4 -/

/-- The maps obtained from `h₀` by finitely many first steps with omitted values of absolute
value at least `1 - η`. -/
inductive Chain (η : ℝ) (h₀ : ℂ → ℂ) : (ℂ → ℂ) → Prop
  | base : Chain η h₀ h₀
  | step {h h₁ : ℂ → ℂ} {p b : ℂ} (c : Chain η h₀ h) (hp : p ∈ D) (big : 1 - η ≤ ‖p‖)
      (om : ∀ z ∈ D, h z ≠ p) (s : Self h₁) (nb : ‖b‖ = 2 * √‖p‖ / (1 + ‖p‖))
      (eq : ∀ z ∈ D, h z = q b (h₁ z)) : Chain η h₀ h₁

lemma Chain.self {h₀ : ℂ → ℂ} (s₀ : Self h₀) (c : Chain η h₀ h) : Self h := by
  cases c with
  | base => exact s₀
  | step _ _ _ _ s _ _ => exact s

/-- The absolute value of `b` as a function of that of `p`. -/
def size (x : ℝ) : ℝ := 2 * √x / (1 + x)

lemma size_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : size x ≤ size y := by
  unfold size
  have hx' := hx.trans hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have a := Real.sq_sqrt hx
  have b := Real.sq_sqrt hx'
  have c := Real.sqrt_le_sqrt hxy
  have d : √y ≤ 1 := Real.sqrt_le_one.mpr hy
  have e := Real.sqrt_nonneg x
  have : 0 ≤ (√y - √x) * (1 - √x*√y) :=
    mul_nonneg (by linarith) (by nlinarith)
  have x' : x = √x^2 := a.symm
  have y' : y = √y^2 := b.symm
  generalize √x = u at *
  generalize √y = v at *
  subst x' y'
  nlinarith

lemma size_lt {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) : size x < 1 := by
  unfold size
  rw [div_lt_one (by positivity)]
  have a := Real.sq_sqrt hx
  have b : √x < 1 := by rw [Real.sqrt_lt' one_pos]; simpa
  nlinarith

lemma size_pos {x : ℝ} (hx : 0 < x) : 0 < size x := by unfold size; positivity

/-- The fourth step: many small steps lead to a derivative close to one. -/
lemma step4 {h₀ : ℂ → ℂ} (s₀ : Self h₀) (h0 : 0 < η) (h1 : η < 1) :
    ∃ h, Chain η h₀ h ∧ 1 - η < rho h := by
  by_contra! no
  obtain ⟨r,hr,r1⟩ := exists_between (show 1 - η < 1 by linarith)
  have r0 : 0 < r := by linarith
  set t := size r
  have t0 : 0 < t := size_pos r0
  have t1 : t < 1 := size_lt r0.le r1
  have grow (n : ℕ) : ∃ h, Chain η h₀ h ∧ rho h₀ ≤ t^n * rho h := by
    induction n with
    | zero => exact ⟨h₀,.base,by simp⟩
    | succ n ih =>
      obtain ⟨h,c,le⟩ := ih
      have s := c.self s₀
      obtain ⟨p,hp,om⟩ : ∃ p : ℂ, ‖p‖ = r ∧ ∀ z ∈ D, h z ≠ p := by
        by_contra! all
        have := schwarzInv s r0 (step3 s r0 fun p hp =>
          (all p (by simpa using hp)))
        linarith [no h c]
      have pD : p ∈ D := mem_D.mpr (by rw [hp]; exact r1)
      obtain ⟨h₁,b,s₁,nb,eq⟩ := step1 s pD om
      have eb : ‖b‖ = t := by rw [nb,hp]; rfl
      obtain ⟨-,-,er,-⟩ := step2 s s₁ (eb ▸ t0) (eb ▸ t1) eq
      refine ⟨h₁,.step c pD (by rw [hp]; exact hr.le) om s₁ nb eq,?_⟩
      rwa [er,eb,← mul_assoc,← pow_succ] at le
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one s₀.rho_pos t1
  obtain ⟨h,c,le⟩ := grow n
  have := (c.self s₀).rho_le
  have := (c.self s₀).rho_pos
  have := pow_pos t0 n
  nlinarith

/-! ### Step 5 -/

/-- Append one more step to a step function. -/
def extend (κ : ℝ → ℂ) (b : ℝ) (k : ℂ) (x : ℝ) : ℂ := if x ≤ b then κ x else k

lemma extend_steps {κ : ℝ → ℂ} {a b c : ℝ} (h : Steps κ a b) (bc : b ≤ c) (k : ℂ) :
    Steps (extend κ b k) a c := by
  obtain ⟨N,s,sa,sb,mono,const⟩ := h
  have le (n) (hn : n ≤ N) : s n ≤ b := by
    rw [← sb]
    induction hn using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (mono j hj).trans ih
  refine ⟨N+1,fun n => if n ≤ N then s n else c,by simpa using sa,by simp,?_,?_⟩
  · intro n hn
    rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with rfl | lt
    · simpa [sb] using bc
    · simpa [lt.le,Nat.succ_le_of_lt lt] using mono n lt
  · intro n hn
    rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with rfl | lt
    · refine ⟨k,fun x hx => ?_⟩
      simp only [le_refl,ite_true,sb] at hx
      exact ite_eq_right (not_le.mpr hx.1)
    · obtain ⟨d,hd⟩ := const n lt
      refine ⟨d,fun x hx => ?_⟩
      simp only [lt.le,Nat.succ_le_of_lt lt,ite_true] at hx
      rw [extend,ite_eq_left (hx.2.trans (le _ lt)),hd x hx]

lemma extend_integral {κ : ℝ → ℂ} {a b c : ℝ} (h : Steps κ a b) (ab : a ≤ b) (bc : b ≤ c)
    (k : ℂ) {G : ℝ → ℂ → ℂ} (hG : ∀ c, Continuous fun x => G x c) :
    (∫ x in a..c, G x (extend κ b k x)) = (∫ x in a..b, G x (κ x)) + ∫ x in b..c, G x k := by
  have e1 : EqOn (fun x => G x (κ x)) (fun x => G x (extend κ b k x)) (uIoc a b) := by
    intro x hx
    rw [uIoc_of_le ab] at hx
    simp only [extend,ite_eq_left hx.2]
  have e2 : EqOn (fun x => G x k) (fun x => G x (extend κ b k x)) (uIoc b c) := by
    intro x hx
    rw [uIoc_of_le bc] at hx
    simp only [extend,ite_eq_right (not_le.mpr hx.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((h.integrable hG).congr e1) (((hG k).intervalIntegrable b c).congr e2)]
  congr 1
  · exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => (e1 hx).symm)
  · exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => (e2 hx).symm)

lemma extend_norm {κ : ℝ → ℂ} {b : ℝ} {k : ℂ} (h : ∀ x, ‖κ x‖ = 1) (hk : ‖k‖ = 1) (x : ℝ) :
    ‖extend κ b k x‖ = 1 := by
  unfold extend; split_ifs <;> simp [h,hk]

lemma integral_x (b c : ℝ) (k : ℂ) : (∫ x in b..c, k * (x:ℂ)) = k * ((c^2 - b^2)/2 : ℝ) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,integral_id]

/-- The sums of the second step along a chain, as integrals of a step function. -/
lemma sums {h₀ : ℂ → ℂ} (s₀ : Self h₀) (h0 : 0 < η) (h1 : η < 1) (c : Chain η h₀ h) :
    rho h₀ ≤ rho h ∧ ∃ κ : ℝ → ℂ, Steps κ (rho h₀) (rho h) ∧ (∀ x, ‖κ x‖ = 1) ∧
      ‖A h₀ - A h + 2 * ∫ x in rho h₀..rho h, κ x‖ ≤
        (1/size (1-η) - 1) * (rho h - rho h₀) ∧
      ‖(B h₀ - A h₀^2) - (B h - A h^2) + 2 * ∫ x in rho h₀..rho h, κ x^2 * x‖ ≤
        (1/size (1-η)^2 - 1) * (rho h^2 - rho h₀^2) := by
  induction c with
  | base =>
    refine ⟨le_rfl,fun _ => 1,⟨0,fun _ => rho h₀,rfl,rfl,by simp,by simp⟩,by simp,?_,?_⟩ <;> simp
  | @step h h₁ p b c hp big om s₁ nb eq ih =>
    obtain ⟨mono,κ,st,nκ,ea,eb⟩ := ih
    have s := c.self s₀
    have p1 := mem_D.mp hp
    have t0 : 0 < size (1-η) := size_pos (by linarith)
    have lo : size (1-η) ≤ ‖b‖ := by rw [nb]; exact size_mono (by linarith) big p1.le
    have b1 : ‖b‖ < 1 := by rw [nb]; exact size_lt (norm_nonneg _) p1
    have b0 := t0.trans_le lo
    obtain ⟨k,nk,er,eA,eB⟩ := step2 s s₁ b0 b1 eq
    have up : rho h ≤ rho h₁ := by rw [er]; nlinarith [s₁.rho_pos]
    have i1 : 1 ≤ 1/‖b‖ := (one_le_div b0).mpr b1.le
    have i2 : 1/‖b‖ ≤ 1/size (1-η) := one_div_le_one_div_of_le t0 lo
    have i3 : 1/‖b‖^2 ≤ 1/size (1-η)^2 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ t0.le lo 2)
    have i4 : 1 ≤ 1/‖b‖^2 := (one_le_div (by positivity)).mpr (pow_le_one₀ b0.le b1.le)
    have sq : rho h^2 ≤ rho h₁^2 := pow_le_pow_left₀ s.rho_pos.le up 2
    refine ⟨mono.trans up,extend κ (rho h) k,extend_steps st up k,extend_norm nκ nk,?_,?_⟩
    · rw [extend_integral st mono up k (G := fun _ c => c) (fun _ => continuous_const),
        intervalIntegral.integral_const]
      have e : A h₀ - A h₁ + 2*((∫ x in rho h₀..rho h, κ x) + (rho h₁ - rho h) • k) =
          (A h₀ - A h + 2*∫ x in rho h₀..rho h, κ x) +
            -(k * (((1/‖b‖ - 1)*(rho h₁ - rho h) : ℝ) : ℂ)) := by
        rw [eA,Complex.real_smul]
        have : (‖b‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr b0.ne'
        push_cast
        field_simp
        ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg,norm_mul,nk,one_mul,Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      nlinarith [mul_le_mul_of_nonneg_right i2 (sub_nonneg.mpr up)]
    · rw [extend_integral st mono up k (G := fun x c => c^2 * x) (fun _ => by fun_prop),
        integral_x]
      have e : (B h₀ - A h₀^2) - (B h₁ - A h₁^2) + 2*((∫ x in rho h₀..rho h, κ x^2*x)
            + k^2 * ((rho h₁^2 - rho h^2)/2 : ℝ)) =
          ((B h₀ - A h₀^2) - (B h - A h^2) + 2*∫ x in rho h₀..rho h, κ x^2*x) +
            -(k^2 * (((1/‖b‖^2 - 1)*(rho h₁^2 - rho h^2) : ℝ) : ℂ)) := by
        rw [eB]
        have : (‖b‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr b0.ne'
        push_cast
        field_simp
        ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg,norm_mul,norm_pow,nk,one_pow,one_mul,Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      nlinarith [mul_le_mul_of_nonneg_right i3 (sub_nonneg.mpr sq)]

/-- The mean of the squared absolute value of `h(z)/z` over a circle. -/
lemma mean (s : Self h) (r0 : 0 < r) (r1 : r < 1) :
    ‖coeff h 1‖^2 + ‖coeff h 2‖^2 * r^2 + ‖coeff h 3‖^2 * r^4 ≤ 1 := by
  obtain ⟨R,dR,eR⟩ := expand3 s.diff s.zero
  set a := coeff h 1
  set b := coeff h 2
  set c := coeff h 3
  let H := fun z => conj a*(b*z + c*z^2 + z^3*R z) + conj b*r^2*(c*z + z^2*R z) + conj c*r^4*(z*R z)
  have sub : closedBall (0:ℂ) |r| ⊆ D := by rw [abs_of_pos r0]; exact closedBall_subset_ball r1
  have dH : DifferentiableOn ℂ H D := by fun_prop
  have cH : CircleIntegrable H 0 r := (dH.continuousOn.mono
    ((sphere_subset_closedBall).trans (by simpa [abs_of_pos r0] using sub))).circleIntegrable r0.le
  have av := (dH.diffContOnCl_ball sub).circleAverage
  have H0 : H 0 = 0 := by simp [H]
  have av2 := reCLM.circleAverage_comp_comm cH
  rw [av,H0,map_zero] at av2
  have ic : CircleIntegrable (reCLM ∘ H) 0 r := by
    have : ContinuousOn (reCLM ∘ H) (sphere 0 r) := reCLM.continuous.comp_continuousOn
      (dH.continuousOn.mono ((sphere_subset_closedBall).trans (by simpa [abs_of_pos r0] using sub)))
    exact this.circleIntegrable r0.le
  have bd : ∀ z ∈ sphere (0:ℂ) |r|, (reCLM ∘ H) z ≤
      (1 - (‖a‖^2 + ‖b‖^2*r^2 + ‖c‖^2*r^4))/2 := by
    intro z hz
    have nz : ‖z‖ = r := by simpa [abs_of_pos r0] using hz
    have zD : z ∈ D := mem_D.mpr (nz ▸ r1)
    have z0 : 0 < ‖z‖ := nz ▸ r0
    let P := a + b*z + c*z^2 + z^3*R z
    have eP : h z = z*P := by rw [eR z]; ring
    have lP : ‖P‖ ≤ 1 := by
      have := (ComplexAnalysis.Schwarz.schwarz s.diff s.maps s.zero).1 z zD
      rw [eP,norm_mul] at this
      exact le_of_mul_le_mul_left (by linarith) z0
    have zz : z * conj z = (r:ℂ)^2 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,nz]; push_cast; rfl
    have id : P * conj P = a*conj a + b*conj b*r^2 + c*conj c*r^4 + (H z + conj (H z))
        + (z^3*R z) * conj (z^3*R z) := by
      simp only [P,H,map_add,map_mul,map_pow,conj_conj,conj_ofReal]
      rw [show (r:ℂ)^4 = (z*conj z)^2 by rw [zz]; ring,← zz]
      ring
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.add_conj] at id
    have id' : ‖P‖^2 = ‖a‖^2 + ‖b‖^2*r^2 + ‖c‖^2*r^4 + 2*(H z).re + ‖z^3*R z‖^2 := by
      exact_mod_cast id
    have : ‖P‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) lP
    have := _root_.sq_nonneg ‖z^3*R z‖
    change (H z).re ≤ _
    linarith
  have fin := Real.circleAverage_mono_on_of_le_circle ic bd
  rw [av2] at fin
  linarith

lemma energy (s : Self h) : rho h^2 * (1 + ‖A h‖^2 + ‖B h‖^2) ≤ 1 := by
  have lim : Tendsto (fun r : ℝ => ‖coeff h 1‖^2 + ‖coeff h 2‖^2 * r^2 + ‖coeff h 3‖^2 * r^4)
      (𝓝[<] 1) (𝓝 (‖coeff h 1‖^2 + ‖coeff h 2‖^2 * 1^2 + ‖coeff h 3‖^2 * 1^4)) :=
    (by fun_prop : Continuous fun r : ℝ =>
      ‖coeff h 1‖^2 + ‖coeff h 2‖^2 * r^2 + ‖coeff h 3‖^2 * r^4).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have le := le_of_tendsto lim (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using mean s hr.1 hr.2)
  have n : ‖coeff h 1‖ ≠ 0 := s.rho_pos.ne'
  have e : rho h^2 * (1 + ‖A h‖^2 + ‖B h‖^2) = ‖coeff h 1‖^2 + ‖coeff h 2‖^2 + ‖coeff h 3‖^2 := by
    simp only [rho,lead,A,B,norm_div]
    field_simp
  rw [e]
  simpa using le

/-- All errors together tend to zero. -/
lemma small {ε : ℝ} (he : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    (1/size (1-η) - 1) + (1/size (1-η)^2 - 1) + √(1/(1-η)^2 - 1) + (1/(1-η)^2 - 1) + 2*η < ε := by
  have s1 : size (1-0) = 1 := by norm_num [size]
  have c1 : ContinuousAt (fun η : ℝ => size (1-η)) 0 := by
    have a : Continuous fun η : ℝ => 2 * √(1-η) := by fun_prop
    have b : Continuous fun η : ℝ => 1 + (1-η) := by fun_prop
    exact a.continuousAt.div b.continuousAt (by norm_num)
  have c2 : ContinuousAt (fun η : ℝ => 1/(1-η)^2 - 1) 0 :=
    (continuousAt_const.div (by fun_prop : Continuous fun η : ℝ => (1-η)^2).continuousAt
      (by norm_num)).sub continuousAt_const
  have c3 : ContinuousAt (fun η : ℝ => (1/size (1-η) - 1) + (1/size (1-η)^2 - 1)
      + √(1/(1-η)^2 - 1) + (1/(1-η)^2 - 1) + 2*η) 0 :=
    ((((continuousAt_const.div c1 (by rw [s1]; norm_num)).sub continuousAt_const).add
      ((continuousAt_const.div (c1.pow 2) (show size (1-0)^2 ≠ 0 by rw [s1]; norm_num)).sub continuousAt_const)).add
      c2.sqrt).add c2 |>.add (by fun_prop)
  have ev := c3.eventually_lt_const (u := ε) (show (1/size (1-0) - 1) + (1/size (1-0)^2 - 1)
      + √(1/(1-0)^2 - 1) + (1/(1-0)^2 - 1) + 2*0 < ε by rw [s1]; norm_num; exact he)
  obtain ⟨η,h,h0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  exact ⟨η,h0.1,h0.2,h⟩

/-- The fifth step: the theorem for maps into the disc. -/
lemma step5 {h₀ : ℂ → ℂ} (s₀ : Self h₀) {ε : ℝ} (he : 0 < ε) :
    ∃ κ : ℝ → ℂ, Steps κ (rho h₀) 1 ∧ (∀ x, ‖κ x‖ = 1) ∧
      ‖A h₀ + 2 * ∫ x in rho h₀..1, κ x‖ ≤ ε ∧
      ‖B h₀ - A h₀^2 + 2 * ∫ x in rho h₀..1, κ x^2 * x‖ ≤ ε := by
  obtain ⟨η,h0,h1,lt⟩ := small he
  obtain ⟨h,c,big⟩ := step4 s₀ h0 h1
  obtain ⟨mono,κ,st,nκ,ea,eb⟩ := sums s₀ h0 h1 c
  have s := c.self s₀
  have le1 := s.rho_le
  have p0 := s₀.rho_pos
  have t0 : 0 < size (1-η) := size_pos (by linarith)
  have t1 : size (1-η) < 1 := size_lt (by linarith) (by linarith)
  have i1 : 0 ≤ 1/size (1-η) - 1 := sub_nonneg.mpr ((one_le_div t0).mpr t1.le)
  have i2 : 0 ≤ 1/size (1-η)^2 - 1 :=
    sub_nonneg.mpr ((one_le_div (by positivity)).mpr (pow_le_one₀ t0.le t1.le))
  set δ := 1/(1-η)^2 - 1
  have en : ‖A h‖^2 + ‖B h‖^2 ≤ δ := by
    have e := energy s
    have sq : (1-η)^2 ≤ rho h^2 := pow_le_pow_left₀ (by linarith) big.le 2
    have pos : 0 < (1-η)^2 := pow_pos (by linarith) 2
    have : 1 + ‖A h‖^2 + ‖B h‖^2 ≤ 1/(1-η)^2 := by
      rw [le_div_iff₀ pos]
      nlinarith [mul_le_mul_of_nonneg_right sq (show 0 ≤ 1 + ‖A h‖^2 + ‖B h‖^2 by positivity)]
    simp only [δ]; linarith
  have a2 := _root_.sq_nonneg ‖A h‖
  have b2 := _root_.sq_nonneg ‖B h‖
  have nA : ‖A h‖ ≤ √δ := Real.le_sqrt_of_sq_le (by linarith)
  have nB : ‖B h‖ ≤ √δ := Real.le_sqrt_of_sq_le (by linarith)
  have δ0 := Real.sqrt_nonneg δ
  have δ1 : 0 ≤ δ := by linarith
  have sq1 : rho h^2 ≤ 1 := pow_le_one₀ s.rho_pos.le le1
  refine ⟨extend κ (rho h) 1,extend_steps st le1 1,extend_norm nκ (by simp),?_,?_⟩
  · rw [extend_integral st mono le1 1 (G := fun _ c => c) (fun _ => continuous_const),
      intervalIntegral.integral_const]
    have e : A h₀ + 2*((∫ x in rho h₀..rho h, κ x) + (1 - rho h) • (1:ℂ)) =
        (A h₀ - A h + 2*∫ x in rho h₀..rho h, κ x) + (A h + ((2*(1 - rho h) : ℝ) : ℂ)) := by
      rw [Complex.real_smul]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ea (norm_add_le _ _)).trans ?_)
    rw [Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    nlinarith [mul_le_of_le_one_right i1 (show rho h - rho h₀ ≤ 1 by linarith)]
  · rw [extend_integral st mono le1 1 (G := fun x c => c^2 * x) (fun _ => by fun_prop),integral_x]
    have e : B h₀ - A h₀^2 + 2*((∫ x in rho h₀..rho h, κ x^2*x)
          + 1^2 * ((1^2 - rho h^2)/2 : ℝ)) =
        ((B h₀ - A h₀^2) - (B h - A h^2) + 2*∫ x in rho h₀..rho h, κ x^2*x) +
          (B h - A h^2 + ((1 - rho h^2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add eb ((norm_add_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl))).trans ?_)
    rw [Complex.norm_real,Real.norm_of_nonneg (by linarith),norm_pow]
    nlinarith [mul_le_of_le_one_right i2 (show rho h^2 - rho h₀^2 ≤ 1 by nlinarith)]

/-- The theorem for bounded functions: divide by a bound `R > 1`. -/
lemma bounded {g : ℂ → ℂ} (hg : S g) {R : ℝ} (R1 : 1 < R) (bd : ∀ z ∈ D, ‖g z‖ < R)
    {ε : ℝ} (he : 0 < ε) :
    ∃ κ : ℝ → ℂ, Steps κ (1/R) 1 ∧ (∀ x, ‖κ x‖ = 1) ∧
      ‖coeff g 2 + 2 * ∫ x in 1/R..1, κ x‖ ≤ ε ∧
      ‖coeff g 3 - coeff g 2^2 + 2 * ∫ x in 1/R..1, κ x^2 * x‖ ≤ ε := by
  have R0 : 0 < R := by linarith
  have Rc : (R:ℂ) ≠ 0 := ofReal_ne_zero.mpr R0.ne'
  have sh : Self (fun z => g z / R) := by
    refine ⟨hg.diff.div_const _,fun z hz => ?_,fun z hz w hw e => ?_,by simp [hg.zero]⟩
    · rw [mem_D,norm_div,Complex.norm_real,Real.norm_of_nonneg R0.le,div_lt_one R0]
      exact bd z hz
    · exact hg.inj hz hw ((div_left_inj₀ Rc).mp e)
  obtain ⟨T,dT,eT⟩ := expand3 hg.diff hg.zero
  have cT := (dT.differentiableAt (nhds_D zero_mem)).continuousAt
  obtain ⟨k1,k2,k3⟩ := coeffs_of (R := fun z => T z / R) (a := 1/R) (b := coeff g 2/R)
    (c := coeff g 3/R) sh.diff (cT.div_const _) (Eventually.of_forall fun z => by
      rw [eT z,hg.coeff_one]; ring)
  have eA : A (fun z => g z / R) = coeff g 2 := by rw [A,k1,k2]; field_simp
  have eB : B (fun z => g z / R) = coeff g 3 := by rw [B,k1,k3]; field_simp
  have er : rho (fun z => g z / R) = 1/R := by
    rw [rho,lead,k1,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg R0.le]
  have := step5 sh he
  rwa [eA,eB,er] at this

/-- ana.univalent.approximation.proof. Square roots factor the bounded function `f(rz)/(rR)` into
maps of degree two, and the changes of the coefficients add up to integrals of a step function. -/
theorem approximation {f : ℂ → ℂ} (hf : S f) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∃ κ : ℝ → ℂ, Steps κ ρ₀ 1 ∧ (∀ x ∈ Icc ρ₀ 1, ‖κ x‖ = 1) ∧
      ‖coeff f 2 + 2 * ∫ x in ρ₀..1, κ x‖ ≤ ε ∧
      ‖coeff f 3 - coeff f 2^2 + 2 * ∫ x in ρ₀..1, κ x^2 * x‖ ≤ ε := by
  obtain ⟨r,⟨ha,hb⟩,r0,r1⟩ : ∃ r : ℝ, ((1-r)*‖coeff f 2‖ < ε/2 ∧
      (1-r^2)*‖coeff f 3-coeff f 2^2‖ < ε/2) ∧ 0 < r ∧ r < 1 := by
    have c1 : ContinuousAt (fun r : ℝ => (1-r)*‖coeff f 2‖) 1 := by fun_prop
    have c2 : ContinuousAt (fun r : ℝ => (1-r^2)*‖coeff f 3-coeff f 2^2‖) 1 := by fun_prop
    exact ((((c1.eventually_lt_const (u := ε/2) (by simpa using he)).and
      (c2.eventually_lt_const (u := ε/2) (by simpa using he))).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
    (hf.diff.continuousOn.mono (closedBall_subset_ball r1))
  obtain ⟨sg,cg⟩ := Operations.scale hf r0 r1
  let R := max (M/r) 1 + 1
  have R1 : 1 < R := by have := le_max_right (M/r) 1; simp only [R]; linarith
  have RM : M/r < R := by have := le_max_left (M/r) 1; simp only [R]; linarith
  obtain ⟨κ,st,nκ,i1,i2⟩ := bounded sg R1 (fun z hz => by
    have m : (r:ℂ)*z ∈ closedBall (0:ℂ) r := by
      rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg r0.le]
      nlinarith [mem_D.mp hz]
    refine lt_of_le_of_lt ?_ RM
    rw [norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg r0.le,one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM _ m) r0.le) (half_pos he)
  rw [cg,cg] at i2
  rw [cg] at i1
  simp only [Nat.add_one_sub_one,pow_one] at i1 i2
  refine ⟨1/R,by positivity,(div_lt_one (by linarith)).mpr R1,κ,st,fun x _ => nκ x,?_,?_⟩
  · rw [show coeff f 2 + 2*(∫ x in 1/R..1, κ x) =
        (r*coeff f 2 + 2*∫ x in 1/R..1, κ x) + ((1-r : ℝ):ℂ)*coeff f 2 by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [show coeff f 3 - coeff f 2^2 + 2*(∫ x in 1/R..1, κ x^2*x) =
        (r^2*coeff f 3 - (r*coeff f 2)^2 + 2*∫ x in 1/R..1, κ x^2*x)
          + ((1-r^2 : ℝ):ℂ)*(coeff f 3-coeff f 2^2) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by nlinarith)]
    linarith

end Arche.Lessons.Univalent.Approximation
