import Arche.Lessons.Next.N4Turns.SharedGroups
import Arche.Lessons.Loops.Product
import Mathlib.Tactic

set_option autoImplicit false

/-! `x.top.turns.torus-curves`: curves on a tyre. -/

noncomputable section

namespace Arche.Lessons.Next.N4Turns.TorusCurves

open scoped unitInterval
open Set
open Arche.Lessons.Topology.Cylinder Arche.Lessons.First.W4Topology.Retracts
open Arche.Lessons.Loops HomotopyInvariance SharedGroups
open Lifting (e)

/-- The torus. -/
abbrev T := Circle × Circle

/-- The curve `z ↦ (z^p, z^q)`. -/
def curve (p q : ℤ) : C(Circle, T) := ⟨fun z => (z ^ p, z ^ q), by fun_prop⟩

/-- `C_{p,q}`. -/
def C (p q : ℤ) : Set T := {x | ∃ z : Circle, x = (z ^ p, z ^ q)}

/-- `K`. -/
def K : Set T := {x | ∃ θ : ℝ, x = (e (1 / 4 * Real.cos θ), e (1 / 4 * Real.sin θ))}

/-! ### Step 1 -/

/-- Integers `u`, `v` with `up + vq = 1`. -/
theorem bezout {p q : ℤ} (h : ∀ d : ℤ, 1 < d → ¬ (d ∣ p ∧ d ∣ q)) :
    ∃ u v : ℤ, u * p + v * q = 1 := by
  have g : Int.gcd p q = 1 := by
    rcases Nat.lt_trichotomy (Int.gcd p q) 1 with h0 | h1 | h2
    · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 (Nat.lt_one_iff.1 h0)
      exact absurd ⟨dvd_zero 2, dvd_zero 2⟩ (h 2 one_lt_two)
    · exact h1
    · exact absurd ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩ (h _ (by exact_mod_cast h2))
  exact Int.isCoprime_iff_gcd_eq_one.2 g

variable {p q u v : ℤ}

/-- The map `w(x,y) = x^u y^v`. -/
def back (u v : ℤ) : C(T, Circle) := ⟨fun x => x.1 ^ u * x.2 ^ v, by fun_prop⟩

theorem back_curve (h : u * p + v * q = 1) (z : Circle) : back u v (curve p q z) = z := by
  change (z ^ p) ^ u * (z ^ q) ^ v = z
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p, mul_comm q, h, zpow_one]

/-- `z ↦ (z^p, z^q)` is a homeomorphism to `C_{p,q}`, with the inverse `w`. -/
def curveHomeo (h : u * p + v * q = 1) : Circle ≃ₜ C p q where
  toFun z := ⟨curve p q z, z, rfl⟩
  invFun x := back u v x
  left_inv := back_curve h
  right_inv := by
    rintro ⟨_, z, rfl⟩
    exact Subtype.ext (congrArg (curve p q) (back_curve h z))
  continuous_toFun := (curve p q).continuous.subtype_mk _
  continuous_invFun := (back u v).continuous.comp continuous_subtypeVal

theorem retraction (h : u * p + v * q = 1) : IsRetraction (C p q)
    (fun x => ((x.1 ^ u * x.2 ^ v) ^ p, (x.1 ^ u * x.2 ^ v) ^ q)) := by
  refine ⟨by fun_prop, fun x => ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact congrArg (curve p q) (back_curve h z)

/-! ### Step 2 -/

/-- The map `k`, with `r` in the place of `1/4`. -/
def small (r : ℝ) (z : Circle) : T := (e (r * (z : ℂ).re), e (r * (z : ℂ).im))

theorem continuous_small : Continuous fun x : Circle × ℝ => small x.2 x.1 := by
  unfold small
  have h : Continuous fun x : Circle × ℝ => ((x.1 : Circle) : ℂ) := by fun_prop
  exact (Lifting.ce.comp (continuous_snd.mul (Complex.continuous_re.comp h))).prodMk
    (Lifting.ce.comp (continuous_snd.mul (Complex.continuous_im.comp h)))

theorem continuous_small_at (r : ℝ) : Continuous (small r) :=
  continuous_small.comp (g := fun x : Circle × ℝ => small x.2 x.1) (f := fun z => (z, r))
    (by fun_prop)

/-- `e` is injective on `[-1/4, 1/4]`. -/
theorem e_injective {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h : e (1 / 4 * a) = e (1 / 4 * b)) :
    a = b := by
  obtain ⟨n, hn⟩ := (Lifting.integral (a := 1 / 4 * a - 1 / 4 * b)).1 (by
    rw [Lifting.esub]; exact div_eq_one.2 h)
  rw [abs_le] at ha hb
  have l : (-1 : ℝ) < n := by linarith [ha.1, hb.2]
  have r : (n : ℝ) < 1 := by linarith [ha.2, hb.1]
  have : -1 < n := by exact_mod_cast l
  have : n < 1 := by exact_mod_cast r
  obtain rfl : n = 0 := by omega
  push_cast at hn
  linarith

def k : C(Circle, T) :=
  ⟨small (1 / 4), continuous_small_at (1 / 4)⟩

theorem k_injective : Function.Injective k := by
  intro z w h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have b (z : Circle) : |(z : ℂ).re| ≤ 1 ∧ |(z : ℂ).im| ≤ 1 := by
    have := Circle.norm_coe z
    exact ⟨this ▸ Complex.abs_re_le_norm _, this ▸ Complex.abs_im_le_norm _⟩
  exact Subtype.ext (Complex.ext (e_injective (b z).1 (b w).1 h1) (e_injective (b z).2 (b w).2 h2))

/-- `k(e(θ/2π)) = (e(cos θ / 4), e(sin θ / 4))`. -/
theorem k_apply (θ : ℝ) :
    k (e (θ / (2 * Real.pi))) = (e (1 / 4 * Real.cos θ), e (1 / 4 * Real.sin θ)) := by
  have h : e (θ / (2 * Real.pi)) = Circle.exp θ := by
    unfold Lifting.e; rw [div_mul_cancel₀ _ Real.two_pi_pos.ne']
  rw [h, ← Complex.exp_ofReal_mul_I_re, ← Complex.exp_ofReal_mul_I_im]
  rfl

theorem k_range : range k = K := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨Lifting.ell z * (2 * Real.pi), ?_⟩
    rw [← k_apply, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', Lifting.sectionE]
  · rintro ⟨θ, rfl⟩
    exact ⟨_, k_apply θ⟩

def kHomeo : Circle ≃ₜ K := ontoImage k k_injective K k_range

/-- With `(1-t)/4` in the place of `1/4`, `k` is homotopic to a constant map. -/
def shrink : Deformation k (ContinuousMap.const Circle (1, 1)) where
  map := ⟨fun x => small ((1 - (x.2 : ℝ)) / 4) x.1,
    continuous_small.comp (g := fun x : Circle × ℝ => small x.2 x.1)
      (f := fun x : Circle × I => (x.1, (1 - (x.2 : ℝ)) / 4)) (by fun_prop)⟩
  start z := by change small _ z = small _ z; norm_num
  finish z := by change small _ z = _; simp [small]

theorem K_not_retract : ¬ IsRetract K := by
  rintro ⟨r, cr, hr, fix⟩
  let r' : C(T, K) := ⟨fun x => ⟨r x, hr x⟩, cr.subtype_mk _⟩
  let j : C(T, Circle) := (⟨kHomeo.symm, kHomeo.symm.continuous⟩ : C(K, Circle)).comp r'
  have hj : j.comp k = ContinuousMap.id Circle := by
    refine ContinuousMap.ext fun z => ?_
    have h : r' (k z) = kHomeo z := Subtype.ext (fix _ (k_range ▸ mem_range_self z))
    change kHomeo.symm (r' (k z)) = z
    rw [h, kHomeo.symm_apply_apply]
  clear_value j
  have hom : Homotopic (j.comp k) (ContinuousMap.const Circle (j (1, 1))) :=
    ⟨⟨j.comp shrink.map, fun z => congrArg j (shrink.start z),
      fun z => congrArg j (shrink.finish z)⟩⟩
  have d := (Degree.degreeHomotopy _ _).1.1 ((homotopic_iff _ _).1 hom)
  rw [hj, degree_id, degree_const] at d
  exact one_ne_zero d

/-! ### Step 3 -/

/-- `top.loops.product` and `top.turns.circle-integers`: the group of `T` is `ℤ × ℤ`. -/
theorem torus_group (a b : Circle) :
    Nonempty (FundamentalGroup T (a, b) ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  obtain ⟨f⟩ := circle_group a
  obtain ⟨g⟩ := circle_group b
  exact ⟨(MulEquiv.ofBijective _ (Product.product a b)).trans (f.prodCongr g)⟩

/-- `ℤ` is generated by one element, and `ℤ × ℤ` is not. -/
theorem not_iso : IsEmpty (Multiplicative ℤ ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  refine ⟨fun f => ?_⟩
  let g := f (Multiplicative.ofAdd 1)
  have gen (x : Multiplicative ℤ × Multiplicative ℤ) :
      ∃ m : ℤ, m * g.1.toAdd = x.1.toAdd ∧ m * g.2.toAdd = x.2.toAdd := by
    refine ⟨(f.symm x).toAdd, ?_⟩
    have h : g ^ (f.symm x).toAdd = x := by
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, f.apply_symm_apply]
    constructor
    · conv_rhs => rw [← h]
      simp
    · conv_rhs => rw [← h]
      simp
  obtain ⟨m, h1, h2⟩ := gen (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
  obtain ⟨m', h3, h4⟩ := gen (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
  simp only [toAdd_ofAdd] at h1 h2 h3 h4
  have : m ≠ 0 := by rintro rfl; simp at h1
  have : g.2.toAdd = 0 := (mul_eq_zero.1 h2).resolve_left this
  rw [this, mul_zero] at h4
  exact zero_ne_one h4

theorem not_deformation (h : u * p + v * q = 1) : ¬ IsDeformationRetract (C p q) := by
  intro hC
  obtain ⟨f⟩ := integers hC (curveHomeo h) (1, 1)
  obtain ⟨g⟩ := torus_group 1 1
  exact not_iso.false (f.symm.trans g)

/-- Certifies `x.top.turns.torus-curves.solution`, parts (a), (b) and (c). -/
theorem torusCurves :
    (∀ p q : ℤ, (∀ d : ℤ, 1 < d → ¬ (d ∣ p ∧ d ∣ q)) →
      -- (a)
      (∃ h : Circle ≃ₜ C p q, ∀ z, (h z : Circle × Circle) = (z ^ p, z ^ q)) ∧
      (∃ u v : ℤ, u * p + v * q = 1) ∧
      (∀ u v : ℤ, u * p + v * q = 1 → IsRetraction (C p q)
        fun x => ((x.1 ^ u * x.2 ^ v) ^ p, (x.1 ^ u * x.2 ^ v) ^ q)) ∧
      IsRetract (C p q) ∧
      -- (c)
      ¬ IsDeformationRetract (C p q)) ∧
    -- (b)
    ¬ IsRetract K := by
  refine ⟨fun p q hpq => ?_, K_not_retract⟩
  obtain ⟨u, v, h⟩ := bezout hpq
  exact ⟨⟨curveHomeo h, fun _ => rfl⟩, ⟨u, v, h⟩, fun _ _ => retraction, ⟨_, retraction h⟩,
    not_deformation h⟩

end Arche.Lessons.Next.N4Turns.TorusCurves

