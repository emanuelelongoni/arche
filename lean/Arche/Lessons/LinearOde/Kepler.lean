import Mathlib

namespace Arche.Lessons.LinearOde.Kepler
open Real Set Matrix
noncomputable section
abbrev V := Fin 3 → ℝ
def len (u : V) := √(u ⬝ᵥ u)
def energy (μ : ℝ) (x v : V) := (v ⬝ᵥ v)/2 - μ/len x
def ecc (μ : ℝ) (x v L : V) := μ⁻¹ • (v ⨯₃ L) - (len x)⁻¹ • x

private lemma nn (u : V) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
private lemma sq (u : V) : len u ^ 2 = u ⬝ᵥ u := sq_sqrt (nn u)
private lemma pos {u : V} (h : u ≠ 0) : 0 < len u :=
  sqrt_pos.mpr ((nn u).lt_of_ne (Ne.symm (mt dotProduct_self_eq_zero.mp h)))

variable {x v : ℝ → V} {t μ : ℝ} {u w : V}
private lemma dotD (f : HasDerivAt x u t) (g : HasDerivAt v w t) :
    HasDerivAt (fun s => x s ⬝ᵥ v s) (u ⬝ᵥ v t + x t ⬝ᵥ w) t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp f i).mul (hasDerivAt_pi.mp g i)

private lemma crossD (f : HasDerivAt x u t) (g : HasDerivAt v w t) :
    HasDerivAt (fun s => x s ⨯₃ v s) (u ⨯₃ v t + x t ⨯₃ w) t := by
  have d (i j : Fin 3) := ((hasDerivAt_pi.mp f i).mul (hasDerivAt_pi.mp g j)).sub
    ((hasDerivAt_pi.mp f j).mul (hasDerivAt_pi.mp g i))
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · convert d 1 2 using 1
    · rfl
    simp [cross_apply]; ring
  · convert d 2 0 using 1
    · rfl
    simp [cross_apply]; ring
  · convert d 0 1 using 1
    · rfl
    simp [cross_apply]; ring

private lemma radiusD (f : HasDerivAt x u t) (nz : x t ≠ 0) :
    HasDerivAt (fun s => len (x s)) ((x t ⬝ᵥ u)/len (x t)) t := by
  convert (dotD f f).sqrt (mt dotProduct_self_eq_zero.mp nz) using 1
  · rfl
  rw [dotProduct_comm u]
  unfold len
  ring

structure Motion (μ : ℝ) (x v : ℝ → V) : Prop where
  grav : 0 < μ
  nz : ∀ t, x t ≠ 0
  dx : ∀ t, HasDerivAt x (v t) t
  dv : ∀ t, HasDerivAt v ((-μ / len (x t)^3) • x t) t

private lemma fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (d : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

/-- ana.ode.kepler.proof, step 1. Angular momentum, energy and eccentricity. -/
theorem constants (h : Motion μ x v) :
    let L := x 0 ⨯₃ v 0
    (∀ t, x t ⨯₃ v t = L) ∧ (∀ t, energy μ (x t) (v t) = energy μ (x 0) (v 0)) ∧
    ∀ t, ecc μ (x t) (v t) L = ecc μ (x 0) (v 0) L := by
  intro L
  have mom : ∀ t, x t ⨯₃ v t = L := by
    apply fixed (fun t => x t ⨯₃ v t)
    intro t
    simpa [cross_self] using crossD (h.dx t) (h.dv t)
  have dr (t) := radiusD (h.dx t) (h.nz t)
  refine ⟨mom,?_,?_⟩
  · apply fixed (fun t => energy μ (x t) (v t))
    intro t
    have r := pos (h.nz t)
    convert ((dotD (h.dv t) (h.dv t)).div_const 2).sub
      ((hasDerivAt_const t μ).div (dr t) r.ne') using 1
    · rfl
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,dotProduct_comm (v t) (x t)]
    field_simp
    ring
  apply fixed (fun t => ecc μ (x t) (v t) L)
  intro t
  have r := pos (h.nz t)
  have m := h.grav
  convert ((crossD (h.dv t) (hasDerivAt_const t L)).const_smul μ⁻¹).sub
    (((dr t).inv r.ne').smul (h.dx t)) using 1
  · rfl
  rw [← mom t,map_zero,add_zero,map_smul,LinearMap.smul_apply,
    cross_cross_eq_smul_sub_smul',← sq]
  ext i
  simp only [Pi.inv_apply, Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

def radial (u : V) := (len u)⁻¹ • u
def tangent (L u : V) := (len L)⁻¹ • (L ⨯₃ u)

private lemma unit {u : V} (nz : u ≠ 0) : radial u ⬝ᵥ radial u = 1 := by
  have r := pos nz
  simp only [radial,smul_dotProduct,dotProduct_smul,smul_eq_mul,← sq]
  field_simp

private lemma frame {L n : V} (l : L ≠ 0) (hn : n ⬝ᵥ n = 1) (perp : n ⬝ᵥ L = 0)
    {d : V} (hd : d ⬝ᵥ L = 0) :
    (d ⬝ᵥ n)^2 + (d ⬝ᵥ tangent L n)^2 = d ⬝ᵥ d := by
  have r := pos l
  have g : (d ⬝ᵥ L ⨯₃ n)^2 = (L ⬝ᵥ L)*((d ⬝ᵥ d)-(d ⬝ᵥ n)^2) := by
    rw [triple_product_permutation, ← show (L ⬝ᵥ n ⨯₃ d) * (L ⬝ᵥ n ⨯₃ d) =
      (L ⬝ᵥ n ⨯₃ d)^2 by ring]
    have k := cross_dot_cross L (n ⨯₃ d) L (n ⨯₃ d)
    rw [cross_cross_eq_smul_sub_smul',dotProduct_comm L d,hd,perp,
      zero_smul,zero_smul,sub_zero,zero_dotProduct,cross_dot_cross,hn,dotProduct_comm n d,
      dotProduct_comm (n ⨯₃ d) L] at k
    linarith
  rw [tangent,dotProduct_smul,smul_eq_mul,mul_pow,g,← sq L]
  field_simp
  ring

private lemma rotate (h : Motion μ x v) {L : V} (l : L ≠ 0) (mom : ∀ t, x t ⨯₃ v t = L) (t : ℝ) :
    let n := fun s => radial (x s)
    let m := fun s => tangent L (n s)
    let ω := len L / len (x t)^2
    HasDerivAt n (ω • m t) t ∧ HasDerivAt m ((-ω) • n t) t := by
  intro n m ω
  have r := pos (h.nz t)
  have p := pos l
  have dn : HasDerivAt n (ω • m t) t := by
    convert ((radiusD (h.dx t) (h.nz t)).inv r.ne').smul (h.dx t) using 1
    · rfl
    unfold m tangent n radial ω
    rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ p.ne', map_smul,
      ← mom t,cross_cross_eq_smul_sub_smul,← sq,dotProduct_comm (v t) (x t)]
    ext i
    simp only [Pi.inv_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
    field_simp
    ring
  refine ⟨dn,?_⟩
  have orth : n t ⬝ᵥ L = 0 := by
    unfold n radial
    rw [smul_dotProduct,← mom t,dot_self_cross,smul_zero]
  convert (crossD (hasDerivAt_const t L) dn).const_smul (len L)⁻¹ using 1
  · rfl
  unfold m tangent
  rw [map_zero,LinearMap.zero_apply,zero_add,map_smul,map_smul,
    cross_cross_eq_smul_sub_smul',dotProduct_comm L (n t),orth,zero_smul,← sq L]
  ext i
  simp only [Pi.smul_apply,Pi.zero_apply,Pi.sub_apply,smul_eq_mul]
  field_simp
  ring

private lemma ellipse (h : Motion μ x v) {L : V} (mom : ∀ t, x t ⨯₃ v t = L)
    {e : V} (ec : ∀ t, ecc μ (x t) (v t) L = e) (t : ℝ) :
    x t ⬝ᵥ L = 0 ∧ e ⬝ᵥ L = 0 ∧ len (x t) + x t ⬝ᵥ e = len L^2/μ ∧
    e ⬝ᵥ e = 1 + 2 * energy μ (x t) (v t) * len L^2 / μ^2 := by
  have m := h.grav
  have r := pos (h.nz t)
  have a : x t ⬝ᵥ L = 0 := by rw [← mom t,dot_self_cross]
  have b : v t ⬝ᵥ L = 0 := by rw [← mom t,dot_cross_self]
  have d : x t ⬝ᵥ v t ⨯₃ L = len L^2 := by
    rw [triple_product_permutation,triple_product_permutation,mom,sq]
  rw [← ec t]
  unfold ecc
  refine ⟨a,?_,?_,?_⟩
  · rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,a,dotProduct_comm _ L,dot_cross_self]
    simp
  · rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,d,← sq]
    simp only [smul_eq_mul]
    field_simp
    ring
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    cross_dot_cross,d,dotProduct_comm (v t ⨯₃ L) (x t),b,← sq L,← sq (x t),energy]
  field_simp
  ring

-- A primitive of twice the polar sector area, divided by ab.
-- A and B are the radial and tangential components of the eccentricity.
def correction (s A B : ℝ) := 2 * arctan (B/(1+s+A)) + s*B/(1+A)

private lemma areaD {φ A B : ℝ → ℝ} {s ω : ℝ} (p : 0 < s) (a : 0 < 1+A t)
    (circle : (A t)^2+(B t)^2 = 1-s^2) (dφ : HasDerivAt φ ω t)
    (da : HasDerivAt A (ω*B t) t) (db : HasDerivAt B (-ω*A t) t) :
    HasDerivAt (fun u => φ u + correction s (A u) (B u))
      (ω*s^3/(1+A t)^2) t := by
  have b : 0 < 1+s+A t := by linarith
  have g : 1 + (B t/(1+s+A t))^2 = 2*(1+s)*(1+A t)/(1+s+A t)^2 := by
    field_simp
    linarith
  convert dφ.add ((((db.div (da.const_add (1+s)) b.ne').arctan).const_mul 2).add
    ((db.const_mul s).div (da.const_add 1) a.ne')) using 1
  · rfl
  simp only [Pi.div_apply]
  rw [g,show B t * (ω * B t) = ω * (1-s^2-(A t)^2) by
    linear_combination ω*circle]
  have k : s*B t * (ω * B t) = s*ω * (1-s^2-(A t)^2) := by
    linear_combination s*ω*circle
  rw [k]
  field_simp
  ring

private lemma turn {n m : ℝ → V} {φ ω : ℝ → ℝ}
    (dn : ∀ t, HasDerivAt n (ω t • m t) t)
    (dm : ∀ t, HasDerivAt m ((-ω t) • n t) t)
    (dp : ∀ t, HasDerivAt φ (ω t) t) (d : V) (u t : ℝ) :
    d ⬝ᵥ n t = (d ⬝ᵥ n u)*cos (φ t-φ u) + (d ⬝ᵥ m u)*sin (φ t-φ u) := by
  let f := fun s => (d ⬝ᵥ n s)*cos (φ t-φ s) + (d ⬝ᵥ m s)*sin (φ t-φ s)
  have df (s) : HasDerivAt f 0 s := by
    have r := (dp s).const_sub (φ t)
    convert ((dotD (hasDerivAt_const s d) (dn s)).mul r.cos).add
      ((dotD (hasDerivAt_const s d) (dm s)).mul r.sin) using 1
    simp only [zero_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  simpa [f] using (fixed f df t).trans (fixed f df u).symm

private lemma sameDir {d n : V} (hd : d ⬝ᵥ d = 1) (hn : n ⬝ᵥ n = 1)
    (e : d ⬝ᵥ n = 1) : d = n := by
  apply sub_eq_zero.mp
  rw [← dotProduct_self_eq_zero,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_comm n d,e,hd,hn]
  norm_num

private lemma angle {a b : ℝ} (h : a^2+b^2 = 1) :
    ∃ t, cos t = a ∧ sin t = b := by
  let z : ℂ := ⟨a,b⟩
  have sqz : ‖z‖^2 = 1 := by rw [Complex.sq_norm,Complex.normSq_apply]; simpa [z,pow_two] using h
  have hz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have nz : z ≠ 0 := by intro e; simp [e] at hz
  exact ⟨z.arg,by rw [Complex.cos_arg nz,hz,div_one],
    by rw [Complex.sin_arg z,hz,div_one]⟩

private lemma covers {φ ω : ℝ → ℝ} (d : ∀ t, HasDerivAt φ (ω t) t)
    {k : ℝ} (p : 0 < k) (lb : ∀ t, k ≤ ω t) : Function.Surjective φ := by
  have C : Continuous φ := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have inc {x y : ℝ} (l : x < y) : k * (y-x) ≤ φ y-φ x := by
    obtain ⟨t,_,e⟩ := exists_hasDerivAt_eq_slope φ ω l C.continuousOn (fun t _ => d t)
    exact (le_div_iff₀ (sub_pos.mpr l)).mp ((lb t).trans e.le)
  intro z
  let a := (|z-φ 0|+1)/k
  have pa : 0 < a := by unfold a; positivity
  have g : k*a = |z-φ 0|+1 := mul_div_cancel₀ _ p.ne'
  obtain ⟨t,_,e⟩ := intermediate_value_Icc (neg_le_self pa.le) C.continuousOn
    (show z ∈ Icc (φ (-a)) (φ a) from
      ⟨by linarith [inc (neg_lt_zero.mpr pa),neg_le_abs (z-φ 0)],
       by linarith [inc pa,le_abs_self (z-φ 0)]⟩)
  exact ⟨t,e⟩

-- A full turn increases the normalized twice-area by 2π from any start.
private lemma period {φ C : ℝ → ℝ} {k : ℝ} (p : 0 < k)
    (sur : Function.Surjective φ) (mono : StrictMono φ)
    (area : ∀ t, HasDerivAt (fun s => φ s+C s) k t)
    (rep : ∀ u t, x t = x u ↔ cos (φ t-φ u) = 1)
    (same : ∀ u t, x t = x u → C t = C u) :
    IsLeast {T | 0 < T ∧ Function.Periodic x T} (2*π/k) := by
  let F := fun t => φ t+C t-k*t
  have d (t) : HasDerivAt F 0 t := by
    convert (area t).sub ((hasDerivAt_id' t).const_mul k) using 1
    ring
  have time (u t) (e : x t = x u) : φ t-φ u = k*(t-u) := by
    have g := (fixed F d t).trans (fixed F d u).symm
    unfold F at g
    rw [same u t e] at g
    linarith
  refine ⟨⟨by positivity,?_⟩,?_⟩
  · intro u
    obtain ⟨t,ht⟩ := sur (2*π+φ u)
    have e : x t = x u := (rep u t).mpr (by rw [ht,add_sub_cancel_right,cos_two_pi])
    have l : t-u = 2*π/k := (eq_div_iff p.ne').mpr (by linarith [time u t e])
    rwa [show u+2*π/k = t by linarith]
  rintro T ⟨ht,hT⟩
  have e : x T = x 0 := by simpa using hT 0
  obtain ⟨n,hn⟩ := (cos_eq_one_iff _).mp ((rep 0 T).mp e)
  have np : 0 < (n : ℝ) := pos_of_mul_pos_left (hn.symm ▸ sub_pos.mpr (mono ht))
    (by positivity : 0 ≤ 2*π)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by exact Int.add_one_le_of_lt (by exact_mod_cast np))
  exact (div_le_iff₀ p).mpr (by nlinarith [time 0 T e,Real.pi_pos])

private lemma recover {d n e : V} (nd : d ≠ 0) (nn' : n ≠ 0)
    (rad : radial d = radial n) (eq : len d + d ⬝ᵥ e = len n + n ⬝ᵥ e)
    (p : 0 < len d + d ⬝ᵥ e) : d = n := by
  have g : (len d)⁻¹*(d ⬝ᵥ e) = (len n)⁻¹*(n ⬝ᵥ e) := by
    simpa [radial,smul_dotProduct] using congrArg (fun u => u ⬝ᵥ e) rad
  have r := pos nd
  have s := pos nn'
  field_simp at g
  have l : len d = len n := by
    apply mul_right_cancel₀ p.ne'
    linear_combination len d * eq - g
  unfold radial at rad
  rw [l] at rad
  exact smul_right_injective _ (inv_ne_zero s.ne') rad

/-- ana.ode.kepler.proof (a)–(c). Polar sector area, the full focus-directrix
locus (including the circle), and the least positive period. -/
theorem laws (h : Motion μ x v) (l : x 0 ⨯₃ v 0 ≠ 0) (neg : energy μ (x 0) (v 0) < 0) :
    let L := x 0 ⨯₃ v 0
    let a := μ/(2*|energy μ (x 0) (v 0)|)
    let e := ecc μ (x 0) (v 0) L
    (∀ t, x t ⬝ᵥ L = 0) ∧
    (∃ φ : ℝ → ℝ, (∀ t, HasDerivAt φ (len L / len (x t)^2) t) ∧
      (∀ u t, radial (x u) ⬝ᵥ radial (x t) = cos (φ t-φ u)) ∧
      ∀ u : ℝ, (∫ t in u..u+1, len (x t)^2 * deriv φ t / 2) = len L/2) ∧
    e ⬝ᵥ e < 1 ∧ range x = {d | d ⬝ᵥ L = 0 ∧ len d + d ⬝ᵥ e = a*(1-e ⬝ᵥ e)} ∧
    ∃ T, IsLeast {P | 0 < P ∧ Function.Periodic x P} T ∧ T^2 = 4*π^2/μ*a^3 := by
  intro L a e
  obtain ⟨mom,en,ec⟩ := constants h
  have M := h.grav
  have H : 0 < len L := pos l
  have R (t) := pos (h.nz t)
  let r := fun t => len (x t)
  let n := fun t => radial (x t)
  let m := fun t => tangent L (n t)
  let ω := fun t => len L / (r t)^2
  have dn (t) : HasDerivAt n (ω t • m t) t := (rotate h l mom t).1
  have dm (t) : HasDerivAt m ((-ω t) • n t) t := (rotate h l mom t).2
  have cr : Continuous r := continuous_iff_continuousAt.mpr fun t =>
    (radiusD (h.dx t) (h.nz t)).continuousAt
  have cw : Continuous ω := continuous_const.div (cr.pow 2) (fun t => pow_ne_zero 2 (R t).ne')
  let φ := fun t => ∫ s in (0:ℝ)..t, ω s
  have dp (t) : HasDerivAt φ (ω t) t := intervalIntegral.integral_hasDerivAt_right
    (cw.intervalIntegrable 0 t) (cw.stronglyMeasurableAtFilter _ _) cw.continuousAt
  have un (t) : n t ⬝ᵥ n t = 1 := unit (h.nz t)
  have polar (u t) : n u ⬝ᵥ n t = cos (φ t-φ u) := by
    rw [turn dn dm dp (n u) u t,un,show n u ⬝ᵥ m u = 0 by
      unfold m tangent; rw [dotProduct_smul,dot_cross_self,smul_zero]]
    ring
  have fact (t) := ellipse h mom ec t
  have plane (t) : x t ⬝ᵥ L = 0 := (fact t).1
  refine ⟨plane,⟨φ,dp,polar,?_⟩,?_⟩
  · intro u
    have g : (fun t => len (x t)^2 * deriv φ t / 2) = fun _ => len L/2 := by
      funext t
      rw [(dp t).deriv]
      unfold ω r
      rw [mul_div_cancel₀ _ (pow_ne_zero _ (R t).ne')]
    rw [g,intervalIntegral.integral_const]
    simp
  have pa : 0 < a := by unfold a; rw [abs_of_neg neg]; exact div_pos M (mul_pos two_pos (neg_pos.mpr neg))
  have focus (t) : len (x t) + x t ⬝ᵥ e = len L^2/μ := (fact t).2.2.1
  have scale : a*(1-e ⬝ᵥ e) = len L^2/μ := by
    have id : e ⬝ᵥ e = 1 + 2 * energy μ (x 0) (v 0) * len L^2 / μ^2 := (fact 0).2.2.2
    unfold a
    rw [id,abs_of_neg neg]
    field_simp [neg.ne]
    ring
  have pe : 0 < 1-e ⬝ᵥ e := pos_of_mul_pos_right (by rw [scale]; positivity) pa.le
  let s := √(1-e ⬝ᵥ e)
  have ps : 0 < s := sqrt_pos.mpr pe
  have ss : s^2 = 1-e ⬝ᵥ e := sq_sqrt pe.le
  have asq : a*s^2 = len L^2/μ := by rw [ss,scale]
  have np (t) : n t ⬝ᵥ L = 0 := by unfold n radial; rw [smul_dotProduct,plane,smul_zero]
  let A := fun t => e ⬝ᵥ n t
  let B := fun t => e ⬝ᵥ m t
  have circle (t) : (A t)^2+(B t)^2 = 1-s^2 := by
    rw [ss,sub_sub_cancel]
    exact frame l (un t) (np t) (fact 0).2.1
  have orbit (t) : r t*(1+A t) = a*s^2 := by
    rw [asq,← focus t]
    unfold r A n radial
    rw [dotProduct_smul,smul_eq_mul,dotProduct_comm e,mul_add,mul_one,
      mul_inv_cancel_left₀ (R t).ne']
  have ap (t) : 0 < 1+A t := pos_of_mul_pos_right (by rw [orbit t]; positivity) (R t).le
  have bound (t) : r t ≤ 2*a := by
    apply le_of_mul_le_mul_right _ (ap t)
    rw [orbit]
    have g : s^2 ≤ 2*(1+A t) := by nlinarith [circle t,sq_nonneg (1+A t),sq_nonneg (B t)]
    nlinarith [mul_le_mul_of_nonneg_left g pa.le]
  have sur : Function.Surjective φ := by
    apply covers dp (show 0 < len L/(2*a)^2 by positivity)
    intro t
    exact div_le_div_of_nonneg_left H.le (pow_pos (R t) 2)
      (pow_le_pow_left₀ (R t).le (bound t) 2)
  have conic : 0 < len L^2/μ := by positivity
  refine ⟨sub_pos.mp pe,?_,?_⟩
  · ext d
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨plane t,(focus t).trans scale.symm⟩
    rintro ⟨perp,eq⟩
    rw [scale] at eq
    have nd : d ≠ 0 := by
      intro g
      rw [g,zero_dotProduct,show len (0:V) = 0 by simp [len],zero_add] at eq
      exact conic.ne eq
    have ort : radial d ⬝ᵥ L = 0 := by rw [radial,smul_dotProduct,perp,smul_zero]
    obtain ⟨θ,c,b⟩ := angle ((frame l (un 0) (np 0) ort).trans (unit nd))
    obtain ⟨t,ht⟩ := sur (θ+φ 0)
    have dir : radial d = n t := by
      apply sameDir (unit nd) (un t)
      rw [turn dn dm dp _ 0 t,ht,add_sub_cancel_right,c,b]
      simpa [pow_two,m] using (frame l (un 0) (np 0) ort).trans (unit nd)
    exact ⟨t,(recover nd (h.nz t) dir (eq.trans (focus t).symm) (eq.symm ▸ conic)).symm⟩
  let C := fun t => correction s (A t) (B t)
  let k := len L/(a^2*s)
  have pk : 0 < k := by unfold k; positivity
  have area (t) : HasDerivAt (fun u => φ u+C u) k t := by
    have da : HasDerivAt A (ω t*B t) t := by
      simpa [A,B,dotProduct_smul] using dotD (hasDerivAt_const t e) (dn t)
    have db : HasDerivAt B (-ω t*A t) t := by
      simpa [A,B,dotProduct_smul] using dotD (hasDerivAt_const t e) (dm t)
    have rt : 0 < r t := R t
    have at' := ap t
    have g : k = ω t*s^3/(1+A t)^2 := by
      unfold k ω
      rw [show r t = a*s^2/(1+A t) from (eq_div_iff at'.ne').mpr (orbit t)]
      field_simp
    rw [g]
    exact areaD ps at' (circle t) (dp t) da db
  have mono : StrictMono φ := strictMono_of_deriv_pos fun t => by
    rw [(dp t).deriv]
    exact div_pos H (pow_pos (R t) 2)
  have rep (u t) : x t = x u ↔ cos (φ t-φ u) = 1 := by
    rw [← polar]
    constructor
    · intro g
      unfold n
      rw [g,unit (h.nz u)]
    intro g
    exact (recover (h.nz u) (h.nz t) (sameDir (un u) (un t) g)
      ((focus u).trans (focus t).symm) ((focus u).symm ▸ conic)).symm
  have same (u t) (g : x t = x u) : C t = C u := by unfold C A B m n; rw [g]
  refine ⟨2*π/k,period pk sur mono area rep same,?_⟩
  unfold k
  have eq := (eq_div_iff M.ne').mp asq
  field_simp
  nlinarith [congrArg (fun z => z * a^3 * π^2 * 4) eq]

/-- ana.ode.kepler.proof. Conservation without sign restrictions on energy,
then the three laws for bound motion with nonzero angular momentum. -/
theorem kepler (h : Motion μ x v) :
    (∀ t, x t ⨯₃ v t = x 0 ⨯₃ v 0) ∧
    (∀ t, energy μ (x t) (v t) = energy μ (x 0) (v 0)) ∧
    (x 0 ⨯₃ v 0 ≠ 0 → energy μ (x 0) (v 0) < 0 →
    let L := x 0 ⨯₃ v 0
    let a := μ/(2*|energy μ (x 0) (v 0)|)
    let e := ecc μ (x 0) (v 0) L
    (∀ t, x t ⬝ᵥ L = 0) ∧
    (∃ φ : ℝ → ℝ, (∀ t, HasDerivAt φ (len L / len (x t)^2) t) ∧
      (∀ u t, radial (x u) ⬝ᵥ radial (x t) = cos (φ t-φ u)) ∧
      ∀ u : ℝ, (∫ t in u..u+1, len (x t)^2 * deriv φ t / 2) = len L/2) ∧
    e ⬝ᵥ e < 1 ∧ range x = {d | d ⬝ᵥ L = 0 ∧ len d + d ⬝ᵥ e = a*(1-e ⬝ᵥ e)} ∧
    ∃ T, IsLeast {P | 0 < P ∧ Function.Periodic x P} T ∧ T^2 = 4*π^2/μ*a^3) :=
  ⟨(constants h).1, (constants h).2.1, laws h⟩
end
end Arche.Lessons.LinearOde.Kepler
