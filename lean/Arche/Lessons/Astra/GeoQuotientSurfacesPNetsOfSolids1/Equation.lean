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
    change phi A x = phi A y ↔ f x = f y
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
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
    simp [partialAt, Fin.forall_fin_succ, pderiv_X, funext_iff]

  · simp [show m ≠ 0 by omega, show m - 1 ≠ 0 by omega]; tauto
  · have hn' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    intro a
    constructor
    · rintro ⟨b|b,c⟩
      · simp [b, show n ≠ 0 by omega] at c ⊢
        exact c
      · simp [b, hn', show n ≠ 0 by omega] at c ⊢
        exact c
    · rintro ⟨b,c⟩
      simp [b,c,show n ≠ 0 by omega]
  · simp [show n ≠ 0 by omega, show n - 1 ≠ 0 by omega]
  · intro a
    constructor
    · rintro ⟨b,c|c⟩ <;> simp [c] at b ⊢ <;> exact b
    · rintro ⟨b,c⟩; simp [b,c]

def df {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) :=
  fderiv ℂ (fun z => eval z p) v

lemma diff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) :
    DifferentiableAt ℂ (fun z => eval z p) v := (smooth p).differentiable one_ne_zero v

lemma partial_df (z : W) (i : Fin 3) : df R z (Pi.single i 1) = partialAt R z i := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [df, partialAt]
  | add p q hp hq =>
    simp [df, partialAt, fderiv_fun_add (diff p z) (diff q z)] at *
    rw [hp,hq]
  | mul_X p j hp =>
    simp only [df, partialAt, map_mul, eval_X, fderiv_fun_mul (diff p z)
      ((hasFDerivAt_apply (𝕜 := ℂ) j z).differentiableAt),
      (hasFDerivAt_apply (𝕜 := ℂ) j z).fderiv] at *
    simp [hp, pderiv_X, Pi.single_apply, eq_comm, mul_comm, apply_ite]

omit [Fintype G] in
lemma translate (g : G) (v t : V) (p : P) :
    df (act ρ g p) v t = df p (ρ g⁻¹ v) (ρ g⁻¹ t) := by
  let L : V →L[ℂ] V := (ρ g⁻¹).toLinearMap.toContinuousLinearMap
  have he : (fun z => eval z (act ρ g p)) = (fun z => eval z p) ∘ L :=
    funext fun z => atPoint ρ g z p
  unfold df
  rw [he, ((diff p (L v)).hasFDerivAt.comp v L.hasFDerivAt).fderiv]
  rfl

include D
/-- Step 4. A squared interpolant kills both value and derivative at every
other point of the orbit. Average its product with a translated coordinate. -/
lemma see (v : V) (hv : v ≠ 0) (i : Fin 2) :
    ∃ q : T, ∀ t, df q (phi A v) (fderiv ℂ (phi A) v t) = t i := by
  classical
  let S := (univ.erase (1 : G)).image (fun g => ρ g v)
  have dis : ∀ a ∈ ({v} : Finset V), a ∉ S := by
    intro a ha h
    obtain rfl := mem_singleton.mp ha
    obtain ⟨g,hg,e⟩ := mem_image.mp h
    exact (mem_erase.mp hg).1 (D.free _ hv _ e)
  obtain ⟨u,hu,hu'⟩ := interpolate {v} S dis
  let b : P := X i - C (v i)
  let p := (u * u) * b
  let H := ∑ g, act ρ g p
  have hH (h : G) : act ρ h H = H := by
    rw [show H = ∑ g, act ρ g p from rfl, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => DFunLike.congr_fun (compose ρ h g) p
  obtain ⟨q,hq⟩ := D.generate _ hH
  refine ⟨q, fun t => ?_⟩
  have h : (fun z => eval z H) = (fun z => eval z q) ∘ phi A := by
    funext z; rw [← hq, comp_eval]; rfl
  have eq : df H v t = df q (phi A v) (fderiv ℂ (phi A) v t) := by
    unfold df
    rw [h, ((diff q (phi A v)).hasFDerivAt.comp v
      (smooth_phi.differentiable one_ne_zero v).hasFDerivAt).fderiv]
    rfl
  have dp (x y : V) : df p x y = eval x u * eval x u * y i +
      eval x b * (eval x u * df u x y + eval x u * df u x y) := by
    have db : df b x y = y i := by
      simp only [df,b,map_sub,eval_X,eval_C,fderiv_sub_const,
        (hasFDerivAt_apply (𝕜 := ℂ) i x).fderiv]
      rfl
    change fderiv ℂ (fun z => eval z ((u*u)*b)) x y = _
    simp_rw [map_mul]
    rw [fderiv_fun_mul ((diff u x).fun_mul (diff u x)) (diff b x), fderiv_fun_mul (diff u x) (diff u x)]
    unfold df at db ⊢
    simp [db, mul_add]
  rw [← eq]
  change fderiv ℂ (fun z => eval z (∑ g, act ρ g p)) v t = _
  simp_rw [map_sum]
  rw [fderiv_fun_sum (A := fun g z => eval z (act ρ g p)) (fun g _ => diff _ v)]
  simp
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · change df (act ρ 1 p) v t = _
    rw [translate]
    simp [dp, hu v (mem_singleton_self _), b]
  · intro g _ hg
    change df (act ρ g p) v t = _
    rw [translate, dp, hu' _ (mem_image.mpr ⟨g⁻¹, mem_erase.mpr
      ⟨inv_ne_one.mpr hg, mem_univ _⟩, rfl⟩)]
    ring

lemma directions (v : V) (hv : v ≠ 0) (ℓ : V →L[ℂ] ℂ) :
    ∃ L : W →L[ℂ] ℂ, ∀ t, L (fderiv ℂ (phi A) v t) = ℓ t := by
  choose q hq using see D v hv
  refine ⟨ℓ.comp (ContinuousLinearMap.pi fun i => df (q i) (phi A v)), fun t => ?_⟩
  exact congrArg ℓ (funext fun i => hq i t)

lemma tangent (v t : V) : df R (phi A v) (fderiv ℂ (phi A) v t) = 0 := by
  have he : (fun z => eval z R) ∘ phi A = fun _ => 0 := by
    funext w
    exact (image D _).mp ⟨w,rfl⟩
  have hf := ((diff R (phi A v)).hasFDerivAt.comp v
      (smooth_phi.differentiable one_ne_zero v).hasFDerivAt).fderiv
  rw [he, fderiv_const_apply] at hf
  exact (DFunLike.congr_fun hf t).symm

omit D
/-- A C¹ inverse over ℂ, defined near the image point. -/
lemma inverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace E]
    {f : E → F} {x : E} {L : E →L[ℂ] F} (smoothF : ContDiff ℂ 1 f)
    (diffF : HasFDerivAt f L x) (rank : Module.finrank ℂ E = Module.finrank ℂ F)
    (ker : ∀ t, L t = 0 → t = 0) :
    ∃ g : F → E, ContDiffAt ℂ 1 g (f x) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) := by
  have inj : Function.Injective L.toLinearMap := by
    intro a b h
    exact sub_eq_zero.mp (ker (a-b) (by rw [map_sub]; exact sub_eq_zero.mpr h))
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : E →L[ℂ] F) x := diffF
  have hs := smoothF.contDiffAt (x := x)
  have st := hs.hasStrictFDerivAt he one_ne_zero
  exact ⟨hs.localInverse he one_ne_zero, hs.to_localInverse he one_ne_zero,
    st.eventually_left_inverse, st.eventually_right_inverse⟩

/-- Drop the coordinate with nonvanishing partial derivative. -/
def dropCoord (i : Fin 3) : W →L[ℂ] V :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i.succAbove j)

lemma transverse {z : W} {i : Fin 3} (hi : partialAt R z i ≠ 0)
    (w : W) (hw : dropCoord i w = 0) (ht : df R z w = 0) : w = 0 := by
  have e : w = w i • Pi.single i (1 : ℂ) := by
    funext j
    by_cases h : j = i
    · simp [h]
    · have h' : w j = 0 := by
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
        exact congrFun hw k
      simp [h, h']
  rw [e, map_smul, partial_df, smul_eq_mul] at ht
  rw [e, (mul_eq_zero.mp ht).resolve_right hi, zero_smul]

/-- Implicit chart: invert (the two remaining coordinates, R) and set R to zero. -/
lemma chart {z : W} {i : Fin 3} (hz : eval z R = 0) (hi : partialAt R z i ≠ 0) :
    ∃ k : V → W, ContDiffAt ℂ 1 k (dropCoord i z) ∧
      (∀ᶠ w in 𝓝 z, eval w R = 0 → k (dropCoord i w) = w) ∧
      (∀ᶠ u in 𝓝 (dropCoord i z), dropCoord i (k u) = u ∧ eval (k u) R = 0) := by
  have hs := (dropCoord i).contDiff.prodMk (smooth R)
  have hd := (dropCoord i).hasFDerivAt.prodMk (diff R z).hasFDerivAt
  obtain ⟨g,hg,left,right⟩ := inverse hs hd (by simp [V,W, Module.finrank_prod]) (by
    intro w h
    exact transverse hi w (congrArg Prod.fst h) (congrArg Prod.snd h))
  simp only [hz] at hg right
  refine ⟨fun u => g (u,0), hg.comp (f := fun u : V => (u,(0:ℂ))) (dropCoord i z) (by fun_prop),
    ?_, ?_⟩
  · filter_upwards [left] with w hw he
    rwa [he] at hw
  · have hc : ContinuousAt (fun u : V => (u,(0:ℂ))) (dropCoord i z) := by fun_prop
    filter_upwards [hc.tendsto.eventually right] with u hu
    exact ⟨congrArg Prod.fst hu,congrArg Prod.snd hu⟩

include D
/-- In a chart of the orbit space represented by v, the coordinate map
is dropCoord ∘ phi. Its derivative has zero kernel by Steps 3 and 4. -/
lemma localLift {v : V} (hv : v ≠ 0) {i : Fin 3} (hi : partialAt R (phi A v) i ≠ 0) :
    ∃ h : V → V, ContDiffAt ℂ 1 h (dropCoord i (phi A v)) ∧
      (∀ᶠ t in 𝓝 v, h (dropCoord i (phi A t)) = t) ∧
      (∀ᶠ u in 𝓝 (dropCoord i (phi A v)), dropCoord i (phi A (h u)) = u) := by
  refine inverse ((dropCoord i).contDiff.comp smooth_phi)
    ((dropCoord i).hasFDerivAt.comp v (smooth_phi.differentiable one_ne_zero v).hasFDerivAt)
    rfl ?_
  intro t ht
  have e := transverse hi (fderiv ℂ (phi A) v t) ht (tangent D v t)
  funext j
  obtain ⟨q,hq⟩ := see D v hv j
  rw [← hq t, e, map_zero]; rfl

/-- The surface chart and the local lift's inverse agree, so the latter
really represents the inverse on the surface, even before taking orbits. -/
lemma inverse_on_surface {v : V} (hv : v ≠ 0) {i : Fin 3} (hi : partialAt R (phi A v) i ≠ 0) :
    ∃ h : V → V, ContDiffAt ℂ 1 h (dropCoord i (phi A v)) ∧
      (∀ᶠ t in 𝓝 v, h (dropCoord i (phi A t)) = t) ∧
      (∀ᶠ w in 𝓝 (phi A v), eval w R = 0 → phi A (h (dropCoord i w)) = w) := by
  obtain ⟨k,_,kl,_⟩ := chart ((image D _).mp ⟨v,rfl⟩) hi
  obtain ⟨h,hh,hl,hr⟩ := localLift D hv hi
  refine ⟨h,hh,hl,?_⟩
  have hc := (dropCoord i).continuous.continuousAt (x := phi A v)
  have th : Tendsto (fun w => phi A (h (dropCoord i w))) (𝓝 (phi A v)) (𝓝 (phi A v)) := by
    have := (smooth_phi (A := A)).continuous.continuousAt.comp
      (hh.continuousAt.comp hc)
    simpa only [ContinuousAt, Function.comp_apply, hl.self_of_nhds] using! this
  filter_upwards [kl, th.eventually kl, hc.tendsto.eventually hr] with w hw hp he hz
  have eq := hp ((image D _).mp ⟨_,rfl⟩)
  rw [← eq, he, hw hz]

/-- The orbit relation, the induced homeomorphism, the singular locus and
holomorphic chart expressions. ContDiffAt ℂ 1 means C¹ over the complex field,
so these maps are complex differentiable throughout some neighborhood.
The domain chart at a nonzero orbit uses a local representative as in
geo.quotient-surfaces.orbit-surface. -/
theorem certificate (cases : Cases R) :
    (∀ v w : V, (Setoid.ker (phi A)).r v w ↔ ∃ g, ρ g v = w) ∧
    (∃ e : Quotient (Setoid.ker (phi A)) ≃ₜ {z : W // eval z R = 0},
      ∀ v, (e ⟦v⟧).val = phi A v) ∧
    phi A 0 = 0 ∧ eval (0 : W) R = 0 ∧
    (∀ z : W, (∀ i, partialAt R z i = 0) ↔ z = 0) ∧
    (∀ z : W, eval z R = 0 → z ≠ 0 → ∃ i : Fin 3, partialAt R z i ≠ 0 ∧
      ∃ k : V → W, ContDiffAt ℂ 1 k (dropCoord i z) ∧
        (∀ᶠ w in 𝓝 z, eval w R = 0 → k (dropCoord i w) = w) ∧
        (∀ᶠ u in 𝓝 (dropCoord i z), dropCoord i (k u) = u ∧ eval (k u) R = 0)) ∧
    (∀ v : V, v ≠ 0 → ∀ ℓ : V →L[ℂ] ℂ, ∃ L : W →L[ℂ] ℂ,
      ∀ t, L (fderiv ℂ (phi A) v t) = ℓ t) ∧
    (∀ v : V, v ≠ 0 → ∀ i : Fin 3, partialAt R (phi A v) i ≠ 0 →
      ContDiff ℂ 1 (dropCoord i ∘ phi A) ∧ ∃ h : V → V, ContDiffAt ℂ 1 h (dropCoord i (phi A v)) ∧
        (∀ᶠ t in 𝓝 v, h (dropCoord i (phi A t)) = t) ∧
        (∀ᶠ w in 𝓝 (phi A v), eval w R = 0 → phi A (h (dropCoord i w)) = w)) := by
  refine ⟨fibers D,homeo D,origin D,(image D _).mp ⟨0,origin D⟩,gradient cases,
    fun z hz zn => ?_, directions D, fun _ hv i hi => ⟨(dropCoord i).contDiff.comp smooth_phi,
      inverse_on_surface D hv hi⟩⟩
  obtain ⟨i,hi⟩ := not_forall.mp (mt (gradient cases z).mp zn)
  exact ⟨i,hi,chart hz hi⟩

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Equation
