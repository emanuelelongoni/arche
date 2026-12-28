import Arche.Lessons.Invariants.KleinForms
import Arche.Lessons.Invariants.Separate

set_option autoImplicit false

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Equation
noncomputable section

open MvPolynomial Arche.Lessons.Invariants.Separate Finset Filter Topology
open Arche.Lessons.Invariants.KleinForms (eval_scale)

abbrev V := Fin 2 → ℂ
abbrev W := Fin 3 → ℂ
abbrev P := MvPolynomial (Fin 2) ℂ
abbrev T := MvPolynomial (Fin 3) ℂ

variable {G : Type*} [Group G] [Fintype G] (ρ : G →* (V ≃ₗ[ℂ] V))

def phi (A : Fin 3 → P) (v : V) : W := fun i => eval v (A i)

structure Presentation (A : Fin 3 → P) (R : T) : Prop where
  free : ∀ v : V, v ≠ 0 → ∀ g, ρ g v = v → g = 1
  homogeneous : ∀ i, ∃ d, 0 < d ∧ (A i).IsHomogeneous d
  invariant : ∀ i g, act ρ g (A i) = A i
  generate : ∀ p : P, (∀ g, act ρ g p = p) → ∃ q : T, aeval A q = p
  relation : ∀ q : T, aeval A q = 0 ↔ R ∣ q

variable {ρ} {A : Fin 3 → P} {R : T} (D : Presentation ρ A R)

lemma comp_eval (q : T) (v : V) : eval v (aeval A q) = eval (phi A v) q := by
  have e : (aeval v).comp (aeval A) = aeval (phi A v) := by
    ext i : 1
    simp [phi]
  exact DFunLike.congr_fun e q

include D

lemma fibers (v w : V) : phi A v = phi A w ↔ ∃ g, ρ g v = w := by
  constructor
  · intro h
    by_contra! ne
    obtain ⟨p,hp,hv,hw⟩ := separate ρ v w ne
    obtain ⟨q,rfl⟩ := D.generate p hp
    rw [comp_eval, h, ← comp_eval, hw] at hv
    exact zero_ne_one hv
  · rintro ⟨g,rfl⟩
    ext i : 1
    exact (by simpa [phi, D.invariant] using atPoint ρ g⁻¹ v (A i))

/-- The orbit polynomial has invariant coefficients. -/
lemma integral : (aeval A : T →ₐ[ℂ] P).toRingHom.IsIntegral := by
  classical
  let φ := (aeval A : T →ₐ[ℂ] P).toRingHom
  intro x
  let q : Polynomial P := ∏ g : G, (Polynomial.X - Polynomial.C (act ρ g x))
  have monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have fix (h : G) : q.map (act ρ h).toRingHom = q := by
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    simp [← AlgHom.comp_apply, compose]
  have lift : q ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    apply D.generate
    intro h
    have := congrArg (fun p : Polynomial P => p.coeff k) (fix h)
    rwa [Polynomial.coeff_map] at this
  obtain ⟨p, hp, -, pm⟩ := Polynomial.lifts_and_degree_eq_and_monic lift monic
  refine ⟨p, pm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hp, Polynomial.eval_prod]
  apply prod_eq_zero (mem_univ 1)
  have e : act ρ 1 = AlgHom.id ℂ P := by
    ext i : 1
    fin_cases i <;>
      simp [act, M, LinearMap.toMatrix'_apply, Pi.single_apply]
  simp [e]

lemma image (z : W) : (∃ v, phi A v = z) ↔ eval z R = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [← comp_eval, (D.relation R).mpr dvd_rfl, map_zero]
  · intro h
    let : Algebra T P := (aeval A : T →ₐ[ℂ] P).toRingHom.toAlgebra
    have : Algebra.IsIntegral T P := ⟨integral D⟩
    have : (eval z).ker.IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ (fun x => ⟨C x, eval_C _⟩)
    have hker : (algebraMap T P).ker ≤ (eval z).ker := by
      intro q hq
      obtain ⟨f, rfl⟩ := (D.relation q).mp hq
      rw [RingHom.mem_ker, map_mul, h, zero_mul]
    obtain ⟨I, hi, he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (eval z).ker hker
    obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hi
    refine ⟨x, funext fun i => ?_⟩
    have hz : X i - C (z i) ∈ (eval z).ker := by simp
    rw [← he] at hz
    change aeval A (X i - C (z i) : T) ∈ vanishingIdeal ℂ {x} at hz
    rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, comp_eval] at hz
    simpa [sub_eq_zero] using hz

omit D
lemma smooth {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    ContDiff ℂ 1 (fun z => eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; fun_prop
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (by fun_prop)

lemma smooth_phi : ContDiff ℂ 1 (phi A) := contDiff_pi.mpr fun i => smooth (A i)

include D
omit [Fintype G] in
lemma origin : phi A 0 = 0 := by
  funext i
  obtain ⟨d,hd,h⟩ := D.homogeneous i
  simpa [phi, zero_pow hd.ne'] using eval_scale h 0 0

lemma zero_iff (v : V) : phi A v = 0 ↔ v = 0 := by
  rw [← origin D, fibers D v 0]
  simp

lemma proper : IsProperMap (phi A) := by
  have hc := (smooth_phi (A := A)).continuous
  obtain ⟨a,ha,min⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hc.norm.continuousOn
  have pos : 0 < ‖phi A a‖ := norm_pos_iff.mpr (mt (zero_iff D a).mp
    (by intro h; simp [h] at ha))
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨hc, ?_⟩
  rw [← Metric.cobounded_eq_cocompact (α := W), ← tendsto_norm_atTop_iff_cobounded]
  apply tendsto_atTop_mono' _ _
    (tendsto_norm_cocompact_atTop.const_mul_atTop pos)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)] with v hv
  have vp : 0 < ‖v‖ := by linarith
  let r : ℂ := ‖v‖
  have nr : ‖r‖ = ‖v‖ := by simp [r]
  have rn : r ≠ 0 := norm_pos_iff.mp (by rwa [nr])
  let u := r⁻¹ • v
  have hu : u ∈ Metric.sphere (0 : V) 1 := by
    simp [u, norm_smul, nr, vp.ne']
  change ‖phi A a‖ * ‖v‖ ≤ ‖phi A v‖
  rw [mul_comm, ← le_div_iff₀' vp]
  refine (min hu).trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_)
  rw [le_div_iff₀' vp]
  obtain ⟨d,hd,h⟩ := D.homogeneous i
  have hi := norm_le_pi_norm (phi A v) i
  change ‖eval v (A i)‖ ≤ _ at hi
  conv_lhs at hi => rw [← smul_inv_smul₀ rn v, eval_scale h, norm_mul, norm_pow, nr]
  exact le_trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hv hd.ne') (norm_nonneg _)) hi

/-- The quotient relation is the orbit relation by fibers. -/
lemma homeo : ∃ e : Quotient (Setoid.ker (phi A)) ≃ₜ {z : W // eval z R = 0},
    ∀ v, (e ⟦v⟧).val = phi A v := by
  let f : C(V, {z : W // eval z R = 0}) :=
    ⟨fun v => ⟨phi A v,(image D _).mp ⟨v,rfl⟩⟩, smooth_phi.continuous.subtype_mk _⟩
  have hf : IsQuotientMap f := by
    refine ((proper D).isClosedMap.subtype_mk _).isQuotientMap f.continuous ?_
    rintro ⟨z,hz⟩
    obtain ⟨v,rfl⟩ := (image D z).mpr hz
    exact ⟨v,rfl⟩
  have e : Setoid.ker (phi A) = Setoid.ker f := by
    ext x y
    exact Subtype.ext_iff.symm
  have transport (s : Setoid V) (hs : s = Setoid.ker f) :
      ∃ e : Quotient s ≃ₜ {z : W // eval z R = 0}, ∀ v, (e ⟦v⟧).val = phi A v := by
    subst s
    exact ⟨hf.homeomorph, fun _ => rfl⟩
  exact transport _ e

omit D
/-- The five possible defining relations, with the two pure power cases combined. -/
def Cases (R : T) : Prop :=
  (∃ m : ℕ, 2 ≤ m ∧ R = X 0 * X 1 - X 2 ^ m) ∨
  (∃ n : ℕ, 2 ≤ n ∧ R = X 0 ^ 2 + X 1 ^ 2 * X 2 + X 2 ^ (n + 1)) ∨
  (∃ n : ℕ, 2 ≤ n ∧ R = X 0 ^ 2 + X 1 ^ 3 + X 2 ^ n) ∨
  R = X 0 ^ 2 + X 1 ^ 3 + X 1 * X 2 ^ 3

def partialAt (R : T) (z : W) (i : Fin 3) := eval z (pderiv i R)

lemma gradient (cases : Cases R) (z : W) :
    (∀ i, partialAt R z i = 0) ↔ z = 0 := by
  rcases cases with ⟨m,hm,rfl⟩ | ⟨n,hn,rfl⟩ | ⟨n,hn,rfl⟩ | rfl <;>
    simp [partialAt, Fin.forall_fin_succ, pderiv_mul, pderiv_pow, pderiv_X, Pi.ext_iff]

#check Metric.cobounded_eq_cocompact
#check HasFDerivAt.mul
#check HasFDerivAt.clm_apply
#check HasFDerivAt.comp
#check hasFDerivAt_apply
#check fderiv_fun_mul
#check fderiv_fun_sum
#check pderiv_X_of_ne
#check pderiv_pow
#check ContinuousLinearMap.hasFDerivAt
