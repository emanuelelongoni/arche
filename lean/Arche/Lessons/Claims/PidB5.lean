import Mathlib.LinearAlgebra.Basis.VectorSpace
import Arche.Lessons.Next.N9Grid.Differential
import Arche.Lessons.Next.N9Grid.NoConstant

/-!
# Claims of the reading "How many constants does a linear system of differential equations leave free?"

Small claims of `dev.mod.grid.constants.no-constant-left` and its drills. All functions are smooth
functions of a real variable.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Claims.PidB5

open Polynomial Module Matrix
open Arche.Lessons.LinearOde.ConstantCoefficients (smooth D)
open Arche.Lessons.Next.N9Grid
open Arche.Lessons.Next.N9Grid.Constants Arche.Lessons.Next.N9Grid.Divisible
  Arche.Lessons.Next.N9Grid.SequencesFunctions
open scoped ContDiff

/-! ### Two equations for two functions -/

/-- The pairs `(x, y)` of smooth functions with `A(D)(x, y) = 0`. -/
def sol (A : Matrix (Fin 2) (Fin 2) ℂ[X]) : Submodule ℂ (smooth × smooth) :=
  LinearMap.ker (LinearMap.pi fun i =>
    (aeval D (A i 0)) ∘ₗ LinearMap.fst ℂ smooth smooth +
      (aeval D (A i 1)) ∘ₗ LinearMap.snd ℂ smooth smooth)

theorem mem_sol (A : Matrix (Fin 2) (Fin 2) ℂ[X]) (x y : smooth) :
    (x, y) ∈ sol A ↔ ∀ i, aeval D (A i 0) x + aeval D (A i 1) y = 0 := by
  rw [sol, LinearMap.mem_ker, funext_iff]
  rfl

theorem sol_rank (A : Matrix (Fin 2) (Fin 2) ℂ[X]) (h : A.det ≠ 0) :
    Module.rank ℂ (sol A) = A.det.natDegree := by
  have e := pairsEquiv D A (sol A) (mem_sol A)
  rw [e.rank_eq, (constants functions.count).2.1 2 A h]

theorem sol_infinite (A : Matrix (Fin 2) (Fin 2) ℂ[X]) (h : A.det = 0) :
    ¬ Module.Finite ℂ (sol A) := by
  intro fin
  have e := pairsEquiv D A (sol A) (mem_sol A)
  have := Module.Finite.equiv e
  refine (constants functions.count).2.2 2 2 A (Or.inr fun r hr => ?_) this
  have : r = id := by
    have h01 := hr (show (0 : Fin 2) < 1 by decide)
    funext i
    revert h01
    generalize hr0 : r 0 = a
    generalize hr1 : r 1 = b
    intro h01
    have : a = 0 ∧ b = 1 := by omega
    fin_cases i
    · exact hr0.trans this.1
    · exact hr1.trans this.2
  rw [this, minor, submatrix_id_id, h]

/-- `m3`. For a `2 × 2` matrix `A` of complex polynomials: if `det A ≠ 0`, the pairs of smooth functions
with `A(D)(x, y) = 0` form a space of dimension `deg det A`; if `det A = 0`, the space has infinite
dimension. -/
theorem m3 (A : Matrix (Fin 2) (Fin 2) ℂ[X]) :
    (∀ x y : smooth, (x, y) ∈ sol A ↔
      aeval D (A 0 0) x + aeval D (A 0 1) y = 0 ∧ aeval D (A 1 0) x + aeval D (A 1 1) y = 0) ∧
    (A.det ≠ 0 → Module.rank ℂ (sol A) = A.det.natDegree) ∧
    (A.det = 0 → ¬ Module.Finite ℂ (sol A)) :=
  ⟨fun x y => by rw [mem_sol, Fin.forall_fin_two], sol_rank A, sol_infinite A⟩

/-- `m1`. For smooth `f` and `g` there is exactly one pair of smooth functions with
`x'' + x + y'' = f` and `x'' + y'' - y = g`, namely `x = f - f'' + g''`, `y = f'' - g'' - g`. -/
theorem m1 (f g : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    NoConstant.Solves f g (f - NoConstant.dd f + NoConstant.dd g)
      (NoConstant.dd f - NoConstant.dd g - g) ∧
    ∀ x y, NoConstant.Solves f g x y →
      x = f - NoConstant.dd f + NoConstant.dd g ∧ y = NoConstant.dd f - NoConstant.dd g - g :=
  ⟨(NoConstant.solves_iff hf hg _ _).2 ⟨rfl, rfl⟩, fun x y => (NoConstant.solves_iff hf hg x y).1⟩

/-- `m2`. The pairs of smooth functions with `x'' = y`, `y'' = x` form a space of dimension `4`. -/
theorem m2 : (∀ x y : smooth, (x, y) ∈ NoConstant.secondSpace ↔ D (D x) = y ∧ D (D y) = x) ∧
    Module.rank ℂ NoConstant.secondSpace = 4 :=
  ⟨fun _ _ => Iff.rfl, NoConstant.second_count⟩

/-- `m4`. There is a smooth `x` with `x'' - x = f` and `x' - x = g` if and only if `f = g' + g`. -/
theorem m4 (f g : smooth) :
    (∃ x : smooth, D (D x) - x = f ∧ D x - x = g) ↔ f = D g + g :=
  Differential.solvable_iff f g

/-! ### Real functions -/

/-- The smooth real functions. -/
def smoothR : Submodule ℝ (ℝ → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u}
  zero_mem' := show ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)) from contDiff_const
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  smul_mem' := fun a f hf => (contDiff_const (c := a)).smul (show ContDiff ℝ ∞ f from hf)

theorem diffR (u : smoothR) : Differentiable ℝ u.1 :=
  (show ContDiff ℝ ∞ u.1 from u.2).differentiable (by simp)

/-- The derivative of the smooth real functions. -/
def DR : End ℝ smoothR where
  toFun u := ⟨deriv u.1, (NoConstant.deriv_smooth (show ContDiff ℝ ∞ u.1 from u.2) : _)⟩
  map_add' u v := Subtype.ext (funext fun t => deriv_add (diffR u t) (diffR v t))
  map_smul' a u := Subtype.ext (funext fun t => deriv_const_smul a (diffR u t))

theorem has_derivR (u : smoothR) (s : ℝ) : HasDerivAt u.1 ((DR u).1 s) s :=
  (diffR u s).hasDerivAt

/-- Composition with a real linear map `ℂ → ℝ`. -/
def part (L : ℂ →L[ℝ] ℝ) : smooth →ₗ[ℝ] smoothR where
  toFun z := ⟨fun s => L (z.1 s), L.contDiff.comp (smooth_mem z)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add L _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul L _ _)

/-- Composition with a real linear map `ℝ → ℂ`. -/
def lift (L : ℝ →L[ℝ] ℂ) (u : smoothR) : smooth :=
  ⟨fun s => L (u.1 s), L.contDiff.comp (show ContDiff ℝ ∞ u.1 from u.2)⟩

theorem part_D (L : ℂ →L[ℝ] ℝ) (z : smooth) : part L (D z) = DR (part L z) := by
  refine Subtype.ext (funext fun s => ?_)
  exact ((L.hasFDerivAt.comp_hasDerivAt s (has_deriv z s)).unique (has_derivR (part L z) s))

theorem part_pow (L : ℂ →L[ℝ] ℝ) (k : ℕ) (z : smooth) :
    part L ((D ^ k) z) = (DR ^ k) (part L z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, part_D, ih]

theorem part_poly (L : ℂ →L[ℝ] ℝ) (p : ℝ[X]) (z : smooth) :
    part L (aeval D (p.map (algebraMap ℝ ℂ)) z) = aeval DR p (part L z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, mul_apply_eq_comp,
      mul_apply_eq_comp, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      ← part_pow, algebraMap_smul, LinearMap.map_smul_of_tower]

theorem parts_zero (z : smooth) (h₁ : part Complex.reCLM z = 0) (h₂ : part Complex.imCLM z = 0) :
    z = 0 := by
  refine Subtype.ext (funext fun s => Complex.ext ?_ ?_)
  · exact congrFun (congrArg Subtype.val h₁) s
  · exact congrFun (congrArg Subtype.val h₂) s

section Real
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ[X])

/-- The real solutions of `A(D) y = 0`. -/
def realSol : Submodule ℝ (Fin n → smoothR) :=
  LinearMap.ker (LinearMap.pi fun i => ∑ j, (aeval DR (A i j)) ∘ₗ LinearMap.proj j)

theorem mem_realSol (y : Fin n → smoothR) :
    y ∈ realSol A ↔ ∀ i, ∑ j, aeval DR (A i j) (y j) = 0 := by
  rw [realSol, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i => ?_
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

/-- The complex solutions of the same system. -/
def cplxSol : Submodule ℂ (Fin n → smooth) :=
  LinearMap.ker (LinearMap.pi fun i =>
    ∑ j, (aeval D ((A i j).map (algebraMap ℝ ℂ))) ∘ₗ LinearMap.proj j)

theorem mem_cplxSol (z : Fin n → smooth) :
    z ∈ cplxSol A ↔ ∀ i, ∑ j, aeval D ((A i j).map (algebraMap ℝ ℂ)) (z j) = 0 := by
  rw [cplxSol, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i => ?_
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

theorem part_mem (L : ℂ →L[ℝ] ℝ) {z : Fin n → smooth} (hz : z ∈ cplxSol A) :
    (fun j => part L (z j)) ∈ realSol A := by
  rw [mem_realSol]
  intro i
  have := congrArg (part L) ((mem_cplxSol A z).1 hz i)
  simpa only [map_sum, part_poly, map_zero] using this

/-- A complex solution is the same as a pair of real solutions. -/
def split : (cplxSol A) ≃ₗ[ℝ] (realSol A × realSol A) := by
  refine LinearEquiv.ofBijective
    ({
      toFun := fun z => (⟨_, part_mem A Complex.reCLM z.2⟩, ⟨_, part_mem A Complex.imCLM z.2⟩)
      map_add' := fun z w => Prod.ext
        (Subtype.ext (funext fun j => map_add (part Complex.reCLM) (z.1 j) (w.1 j)))
        (Subtype.ext (funext fun j => map_add (part Complex.imCLM) (z.1 j) (w.1 j)))
      map_smul' := fun a z => Prod.ext
        (Subtype.ext (funext fun j => (part Complex.reCLM).map_smul a (z.1 j)))
        (Subtype.ext (funext fun j => (part Complex.imCLM).map_smul a (z.1 j))) } :
      cplxSol A →ₗ[ℝ] (realSol A × realSol A))
    ⟨?_, ?_⟩
  · intro z w h
    refine Subtype.ext (funext fun j => sub_eq_zero.1 (parts_zero _ ?_ ?_))
    · rw [map_sub, sub_eq_zero]
      exact congrFun (congrArg (fun q => q.1.1) h) j
    · rw [map_sub, sub_eq_zero]
      exact congrFun (congrArg (fun q => q.2.1) h) j
  · rintro ⟨u, v⟩
    let z : Fin n → smooth := fun j =>
      lift Complex.ofRealCLM (u.1 j) + Complex.I • lift Complex.ofRealCLM (v.1 j)
    have hre (j : Fin n) : part Complex.reCLM (z j) = u.1 j := by
      refine Subtype.ext (funext fun s => ?_)
      change (((u.1 j).1 s : ℂ) + Complex.I * ((v.1 j).1 s : ℂ)).re = (u.1 j).1 s
      simp
    have him (j : Fin n) : part Complex.imCLM (z j) = v.1 j := by
      refine Subtype.ext (funext fun s => ?_)
      change (((u.1 j).1 s : ℂ) + Complex.I * ((v.1 j).1 s : ℂ)).im = (v.1 j).1 s
      simp
    have hz : z ∈ cplxSol A := by
      rw [mem_cplxSol]
      intro i
      refine parts_zero _ ?_ ?_
      · simp only [map_sum, part_poly, hre]
        exact (mem_realSol A _).1 u.2 i
      · simp only [map_sum, part_poly, him]
        exact (mem_realSol A _).1 v.2 i
    refine ⟨⟨z, hz⟩, Prod.ext (Subtype.ext (funext hre)) (Subtype.ext (funext him))⟩

/-- `m5`. Let `A` be an `n × n` matrix of real polynomials, `n ≥ 1` (not needed), with `det A ≠ 0`. The
real smooth solutions of `A(D) y = 0` form a real space of dimension `deg det A`. -/
theorem m5 (h : A.det ≠ 0) :
    (∀ y : Fin n → smoothR, y ∈ realSol A ↔ ∀ i, ∑ j, aeval DR (A i j) (y j) = 0) ∧
    Module.rank ℝ (realSol A) = A.det.natDegree := by
  refine ⟨mem_realSol A, ?_⟩
  let B : Matrix (Fin n) (Fin n) ℂ[X] := A.map (Polynomial.map (algebraMap ℝ ℂ))
  have hdet : B.det = A.det.map (algebraMap ℝ ℂ) := by
    have := (mapRingHom (algebraMap ℝ ℂ)).map_det A
    simpa [B, RingHom.mapMatrix_apply] using this.symm
  have hB : B.det ≠ 0 := by
    rw [hdet, Ne, Polynomial.map_eq_zero]
    exact h
  have hd : B.det.natDegree = A.det.natDegree := by
    rw [hdet, natDegree_map]
  have e := solutionsEquiv D B (cplxSol A) fun z => mem_cplxSol A z
  have hC : Module.rank ℂ (cplxSol A) = A.det.natDegree := by
    rw [e.rank_eq, (constants functions.count).2.1 n B hB, hd]
  have : Module.Free ℂ (cplxSol A) := Module.Free.of_divisionRing ℂ (cplxSol A)
  have : Module.Free ℝ (realSol A) := Module.Free.of_divisionRing ℝ (realSol A)
  have : Module.Finite ℂ (cplxSol A) := Module.finite_of_rank_eq_nat hC
  have : Module.Finite ℝ (cplxSol A) := Module.Finite.trans ℂ _
  have hR : finrank ℝ (cplxSol A) = 2 * A.det.natDegree := by
    exact (finrank_real_of_complex (cplxSol A)).trans
      (by rw [Module.finrank, hC, Cardinal.toNat_natCast])
  have : Module.Finite ℝ (realSol A × realSol A) := Module.Finite.equiv (split A)
  have : Module.Finite ℝ (realSol A) :=
    Module.Finite.of_surjective (LinearMap.fst ℝ (realSol A) (realSol A)) LinearMap.fst_surjective
  have key := (split A).finrank_eq
  rw [hR, finrank_prod] at key
  rw [← finrank_eq_rank]
  congr 1
  omega

end Real

/-! ### One sign is changed -/

theorem deriv_comb (a b w s : ℝ) :
    HasDerivAt (fun r => a * Real.cos (r * w) + b * Real.sin (r * w))
      ((b * w) * Real.cos (s * w) + (-(a * w)) * Real.sin (s * w)) s := by
  have h : HasDerivAt (fun r => r * w) w s := by simpa using (hasDerivAt_id' s).mul_const w
  have := (h.cos.const_mul a).add (h.sin.const_mul b)
  convert this using 1
  ring

theorem dd_comb (a b w : ℝ) :
    NoConstant.dd (fun r => a * Real.cos (r * w) + b * Real.sin (r * w)) =
      fun s => -(w * w) * (a * Real.cos (s * w) + b * Real.sin (s * w)) := by
  have h (a b : ℝ) : deriv (fun r => a * Real.cos (r * w) + b * Real.sin (r * w)) =
      fun s => (b * w) * Real.cos (s * w) + (-(a * w)) * Real.sin (s * w) :=
    funext fun s => (deriv_comb a b w s).deriv
  rw [NoConstant.dd, h, h]
  funext s
  ring

theorem comb_smooth (a b w : ℝ) :
    ContDiff ℝ ∞ (fun r => a * Real.cos (r * w) + b * Real.sin (r * w)) := by
  have h : ContDiff ℝ ∞ fun r : ℝ => r * w := contDiff_id.mul contDiff_const
  exact (contDiff_const.mul h.cos).add (contDiff_const.mul h.sin)

/-- `m6`. The real smooth solutions of `x'' + x + y'' = 0`, `x'' + y'' + y = 0` are exactly
`x = y = α cos(s/√2) + β sin(s/√2)` with real `α`, `β`. -/
theorem m6 (x y : ℝ → ℝ) :
    (ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ NoConstant.dd x + x + NoConstant.dd y = 0 ∧
      NoConstant.dd x + NoConstant.dd y + y = 0) ↔
    ∃ α β : ℝ, x = (fun s => α * Real.cos (s / Real.sqrt 2) + β * Real.sin (s / Real.sqrt 2)) ∧
      y = x := by
  set w : ℝ := (Real.sqrt 2)⁻¹ with hw
  have hww : w * w = 1 / 2 := by
    rw [hw, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hww
    norm_num at hww
  simp only [div_eq_mul_inv, ← hw]
  constructor
  · rintro ⟨hx, hy, e₁, e₂⟩
    have xy : x = y := by
      funext s
      have a := congrFun e₁ s
      have b := congrFun e₂ s
      simp only [Pi.add_apply, Pi.zero_apply] at a b
      linarith
    subst xy
    refine ⟨x 0, deriv x 0 / w, ?_, rfl⟩
    set c : ℝ → ℝ := fun s => x 0 * Real.cos (s * w) + deriv x 0 / w * Real.sin (s * w) with hc
    have sc : ContDiff ℝ ∞ c := comb_smooth _ _ _
    set u := x - c with hu
    have su : ContDiff ℝ ∞ u := hx.sub sc
    have su' : ContDiff ℝ ∞ (deriv u) := NoConstant.deriv_smooth su
    have ode (s : ℝ) : 2 * deriv (deriv u) s + u s = 0 := by
      have a := congrFun e₁ s
      have b := congrFun (dd_comb (x 0) (deriv x 0 / w) w) s
      have m := congrFun (NoConstant.dd_minus hx sc) s
      simp only [Pi.add_apply, Pi.zero_apply] at a
      rw [hww] at b
      rw [← hu, Pi.sub_apply, b] at m
      change NoConstant.dd u s = _ at m
      change 2 * NoConstant.dd u s + u s = 0
      rw [m, hu, Pi.sub_apply, hc]
      linarith
    have d0 (s : ℝ) : HasDerivAt u (deriv u s) s := (su.differentiable (by simp) s).hasDerivAt
    have d1 (s : ℝ) : HasDerivAt (deriv u) (deriv (deriv u) s) s :=
      (su'.differentiable (by simp) s).hasDerivAt
    have energy (s : ℝ) : HasDerivAt (fun s => 2 * deriv u s ^ 2 + u s ^ 2) 0 s := by
      have := (((d1 s).pow 2).const_mul 2).add ((d0 s).pow 2)
      convert this using 1
      push_cast
      linear_combination (-(2 * deriv u s)) * ode s
    have u0 : u 0 = 0 := by
      simp [hu, hc]
    have u0' : deriv u 0 = 0 := by
      have h1 : HasDerivAt c (deriv x 0) 0 := by
        have := deriv_comb (x 0) (deriv x 0 / w) w 0
        simpa [hc, hw0] using this
      have h2 := ((hx.differentiable (by simp) 0).hasDerivAt).sub h1
      rw [sub_self] at h2
      exact h2.deriv
    have zero (s : ℝ) : u s = 0 := by
      have const := is_const_of_deriv_eq_zero (fun s => (energy s).differentiableAt)
        (fun s => (energy s).deriv) s 0
      simp only [u0, u0'] at const
      have h1 := sq_nonneg (deriv u s)
      have h2 := sq_nonneg (u s)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (by nlinarith)
    funext s
    have := zero s
    rw [hu, Pi.sub_apply, sub_eq_zero] at this
    exact this
  · rintro ⟨α, β, rfl, rfl⟩
    refine ⟨comb_smooth α β w, comb_smooth α β w, ?_, ?_⟩
    all_goals
      rw [dd_comb]
      funext s
      simp only [Pi.add_apply, Pi.zero_apply, hww]
      ring

/-! ### Division of polynomials by differential operators -/

theorem anti (f : ℂ[X]) : ∃ y : ℂ[X], derivative y = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [derivative_add, ha, hb]⟩
  | monomial n c =>
    refine ⟨monomial (n + 1) (c / (n + 1)), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel]
    congr 1
    push_cast
    rw [div_mul_cancel₀]
    exact Nat.cast_add_one_ne_zero n

theorem anti_pow (k : ℕ) (f : ℂ[X]) : ∃ y : ℂ[X], (derivative ^ k : End ℂ ℂ[X]) y = f := by
  induction k generalizing f with
  | zero => exact ⟨f, rfl⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih f
    obtain ⟨y, hy⟩ := anti g
    exact ⟨y, by rw [pow_succ, mul_apply_eq_comp, hy, hg]⟩

/-- A polynomial in `d/ds` with a constant term other than `0` reaches every polynomial. -/
theorem unit_onto (q : ℂ[X]) (hq : q.coeff 0 ≠ 0) (f : ℂ[X]) :
    ∃ y : ℂ[X], aeval (derivative : End ℂ ℂ[X]) q y = f := by
  have split : q = X * q.divX + C (q.coeff 0) := (X_mul_divX_add q).symm
  have act (z : ℂ[X]) : aeval (derivative : End ℂ ℂ[X]) q z =
      derivative (aeval (derivative : End ℂ ℂ[X]) q.divX z) + q.coeff 0 • z := by
    conv_lhs => rw [split]
    rw [map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply]
  have comm (z : ℂ[X]) : aeval (derivative : End ℂ ℂ[X]) q.divX (derivative z) =
      derivative (aeval (derivative : End ℂ ℂ[X]) q.divX z) := by
    have := congrArg (fun p => aeval (derivative : End ℂ ℂ[X]) p z) (mul_comm q.divX X)
    simpa only [map_mul, aeval_X, mul_apply_eq_comp] using this
  have main : ∀ n : ℕ, ∀ f : ℂ[X], f.natDegree = n →
      ∃ y : ℂ[X], aeval (derivative : End ℂ ℂ[X]) q y = f := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hf
      set y₀ := (q.coeff 0)⁻¹ • f with hy₀
      set r := derivative (aeval (derivative : End ℂ ℂ[X]) q.divX y₀) with hr
      have h0 : aeval (derivative : End ℂ ℂ[X]) q y₀ = r + f := by
        rw [act, ← hr, hy₀, smul_inv_smul₀ hq]
      by_cases hr0 : r = 0
      · exact ⟨y₀, by rw [h0, hr0, zero_add]⟩
      · have lt : r.natDegree < n := by
          have hy0 : y₀.natDegree = n := by
            rw [hy₀, natDegree_smul _ (inv_ne_zero hq), hf]
          have n0 : n ≠ 0 := by
            intro h
            apply hr0
            rw [hr, ← comm, derivative_of_natDegree_zero (hy0.trans h), map_zero]
          have le : (derivative y₀).natDegree < n := by
            have := natDegree_derivative_le y₀
            omega
          have bound : ∀ (p : ℂ[X]) (z : ℂ[X]),
              (aeval (derivative : End ℂ ℂ[X]) p z).natDegree ≤ z.natDegree := by
            intro p z
            induction p using Polynomial.induction_on' with
            | add a b ha hb =>
              rw [map_add, LinearMap.add_apply]
              exact (natDegree_add_le _ _).trans (max_le ha hb)
            | monomial k c =>
              rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
              refine (natDegree_smul_le _ _).trans ?_
              rw [Module.End.pow_apply]
              exact (natDegree_iterate_derivative z k).trans (Nat.sub_le _ _)
          rw [hr, ← comm]
          exact (bound _ _).trans_lt le
        obtain ⟨y₁, h1⟩ := ih _ lt r rfl
        exact ⟨y₀ - y₁, by rw [map_sub, h0, h1, add_sub_cancel_left]⟩
  exact main _ f rfl

/-- `m7`. For every complex polynomial `p ≠ 0` and every complex polynomial `f` there is a complex
polynomial `y` with `p(D) y = f`. -/
theorem m7 (p : ℂ[X]) (hp : p ≠ 0) (f : ℂ[X]) :
    ∃ y : ℂ[X], aeval (derivative : End ℂ ℂ[X]) p y = f := by
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [map_zero, sub_zero] at hpq hq
  have hq0 : q.coeff 0 ≠ 0 := fun h => hq (X_dvd_iff.2 h)
  obtain ⟨g, hg⟩ := anti_pow (p.rootMultiplicity 0) f
  obtain ⟨y, hy⟩ := unit_onto q hq0 g
  exact ⟨y, by rw [hpq, map_mul, map_pow, aeval_X, mul_apply_eq_comp, hy, hg]⟩

/-! ### Drills -/

/-- The matrices of the drill `three-systems`. -/
def S1 : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X, -1; -1, X]
def S2 : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X, X; X, X + 1]
def S3 : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X ^ 2, 1; X, 1]

theorem rank_of_det (A : Matrix (Fin 2) (Fin 2) ℂ[X]) (p : ℂ[X]) (d : ℕ) (h : A.det = p)
    (hd : p.natDegree = d) (h0 : d ≠ 0) : Module.rank ℂ (sol A) = d := by
  rw [sol_rank, h, hd]
  intro z
  rw [h] at z
  rw [z, natDegree_zero] at hd
  exact h0 hd.symm

/-- `dev.mod.grid.constants.no-constant-left/three-systems`. The three systems `x' = y, y' = x`;
`x' + y' = 0, x' + y' + y = 0`; `x'' + y = 0, x' + y = 0` leave `2`, `1`, `2` constants free. The
determinants are `D² - 1`, `D` and `D² - D`, of degrees `2, 1, 2`. -/
theorem three_systems :
    ((∀ x y : smooth, (x, y) ∈ sol S1 ↔ D x = y ∧ D y = x) ∧ S1.det = X ^ 2 - 1 ∧
      S1.det.natDegree = 2 ∧ Module.rank ℂ (sol S1) = 2) ∧
    ((∀ x y : smooth, (x, y) ∈ sol S2 ↔ D x + D y = 0 ∧ D x + D y + y = 0) ∧ S2.det = X ∧
      S2.det.natDegree = 1 ∧ Module.rank ℂ (sol S2) = 1) ∧
    ((∀ x y : smooth, (x, y) ∈ sol S3 ↔ D (D x) + y = 0 ∧ D x + y = 0) ∧ S3.det = X ^ 2 - X ∧
      S3.det.natDegree = 2 ∧ Module.rank ℂ (sol S3) = 2) := by
  have d1 : S1.det = X ^ 2 - 1 := by rw [S1, det_fin_two_of]; ring
  have d2 : S2.det = X := by rw [S2, det_fin_two_of]; ring
  have d3 : S3.det = X ^ 2 - X := by rw [S3, det_fin_two_of]; ring
  have n1 : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by compute_degree!
  have n3 : (X ^ 2 - X : ℂ[X]).natDegree = 2 := by compute_degree!
  refine ⟨⟨fun x y => ?_, d1, by rw [d1, n1], rank_of_det _ _ 2 d1 n1 two_ne_zero⟩,
    ⟨fun x y => ?_, d2, by rw [d2, natDegree_X], rank_of_det _ _ 1 d2 natDegree_X one_ne_zero⟩,
    ⟨fun x y => ?_, d3, by rw [d3, n3], rank_of_det _ _ 2 d3 n3 two_ne_zero⟩⟩
  · rw [mem_sol, Fin.forall_fin_two]
    refine and_congr ?_ ?_
    · simp [S1, ← sub_eq_add_neg, sub_eq_zero]
    · simp only [S1, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, map_neg,
        map_one, aeval_X, LinearMap.neg_apply, End.one_apply]
      rw [neg_add_eq_zero]
      exact eq_comm
  · rw [mem_sol, Fin.forall_fin_two]
    simp [S2, add_assoc]
  · rw [mem_sol, Fin.forall_fin_two]
    simp [S3, pow_two]

/-- The sequences in the field with two elements with `x (j+3) = x (j+1) + x j`. -/
def seqs : Set (ℕ → ZMod 2) := {x | ∀ j, x (j + 3) = x (j + 1) + x j}

def build (v : Fin 3 → ZMod 2) : ℕ → ZMod 2
  | 0 => v 0
  | 1 => v 1
  | 2 => v 2
  | j + 3 => build v (j + 1) + build v j

/-- `dev.mod.grid.constants.no-constant-left/sequences-in-two-elements`. There are exactly `8` such
sequences; the first three terms can be chosen freely (`2³` choices) and then all others follow. -/
theorem sequences_in_two_elements :
    (∀ v : Fin 3 → ZMod 2, ∃! x, x ∈ seqs ∧ x 0 = v 0 ∧ x 1 = v 1 ∧ x 2 = v 2) ∧
    seqs.ncard = 8 ∧ (2 : ℕ) ^ 3 = 8 ∧ (X ^ 3 - X - 1 : (ZMod 2)[X]).natDegree = 3 := by
  have mem (v : Fin 3 → ZMod 2) : build v ∈ seqs := fun j => by rw [build]
  have uniq (x y : ℕ → ZMod 2) (hx : x ∈ seqs) (hy : y ∈ seqs) (h0 : x 0 = y 0) (h1 : x 1 = y 1)
      (h2 : x 2 = y 2) : x = y := by
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | j + 3 => rw [hx j, hy j, ih (j + 1) (by omega), ih j (by omega)]
  have val (v : Fin 3 → ZMod 2) : build v 0 = v 0 ∧ build v 1 = v 1 ∧ build v 2 = v 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [build]
  have deg : (X ^ 3 - X - 1 : (ZMod 2)[X]).natDegree = 3 := by
    compute_degree!
  refine ⟨fun v => ⟨build v, ⟨mem v, val v⟩, fun y hy => ?_⟩, ?_, rfl, deg⟩
  · exact uniq y _ hy.1 (mem v) (hy.2.1.trans (val v).1.symm) (hy.2.2.1.trans (val v).2.1.symm)
      (hy.2.2.2.trans (val v).2.2.symm)
  · have range : seqs = Set.range build := by
      ext x
      constructor
      · intro hx
        refine ⟨![x 0, x 1, x 2], uniq _ _ (mem _) hx ?_ ?_ ?_⟩
        · exact (val _).1
        · exact (val _).2.1
        · exact (val _).2.2
      · rintro ⟨v, rfl⟩
        exact mem v
    have inj : Function.Injective build := by
      intro v w h
      funext i
      fin_cases i
      · exact (val v).1.symm.trans ((congrFun h 0).trans (val w).1)
      · exact (val v).2.1.symm.trans ((congrFun h 1).trans (val w).2.1)
      · exact (val v).2.2.symm.trans ((congrFun h 2).trans (val w).2.2)
    rw [range, Set.ncard_range_of_injective inj]
    simp [Nat.card_eq_fintype_card]

/-- The matrices of the five systems of `where-orders-add`. -/
def T1 : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X - 1, -1; -1, X + 1]
def T2 : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X - 1, X; X, X - 1]
def T3 : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X ^ 2, -X; -1, X]
def T4 : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X ^ 2, X; X, 1]
def T5 : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X - 1, 2 * X; 2 * X, X - 1]

/-- `dev.mod.grid.constants.no-constant-left/where-orders-add`. The number of free constants is the sum of
the orders for the first, third and fifth system (`2 = 1+1`, `3 = 2+1`, `2 = 1+1`), and not for the second
(`1` constant, orders `1+1`) nor the fourth (a whole function is free: the solutions are `y = -x'` with any
smooth `x`, so the dimension is infinite). The determinants of the highest coefficients are `1, 0, 1, 0, -3`,
and the full determinant of the second system is `1 - 2D`. -/
theorem where_orders_add :
    ((∀ x y : smooth, (x, y) ∈ sol T1 ↔ D x = x + y ∧ D y = x - y) ∧
      Module.rank ℂ (sol T1) = (1 + 1 : ℕ)) ∧
    ((∀ x y : smooth, (x, y) ∈ sol T2 ↔ D x + D y = x ∧ D x + D y = y) ∧ T2.det = 1 - 2 * X ∧
      Module.rank ℂ (sol T2) = 1 ∧ Module.rank ℂ (sol T2) ≠ (1 + 1 : ℕ)) ∧
    ((∀ x y : smooth, (x, y) ∈ sol T3 ↔ D (D x) = D y ∧ D y = x) ∧
      Module.rank ℂ (sol T3) = (2 + 1 : ℕ)) ∧
    ((∀ x y : smooth, (x, y) ∈ sol T4 ↔ D (D x) + D y = 0 ∧ D x + y = 0) ∧ T4.det = 0 ∧
      (∀ x y : smooth, (x, y) ∈ sol T4 ↔ y = -D x) ∧ ¬ Module.Finite ℂ (sol T4)) ∧
    ((∀ x y : smooth, (x, y) ∈ sol T5 ↔ D x + (2 : ℂ) • D y = x ∧ (2 : ℂ) • D x + D y = y) ∧
      Module.rank ℂ (sol T5) = (1 + 1 : ℕ)) ∧
    ((!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 0 ∧
      (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![1, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = 0 ∧
      (!![1, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = -3) := by
  have d1 : T1.det = X ^ 2 - 2 := by rw [T1, det_fin_two_of]; ring
  have d2 : T2.det = 1 - 2 * X := by rw [T2, det_fin_two_of]; ring
  have d3 : T3.det = X ^ 3 - X := by rw [T3, det_fin_two_of]; ring
  have d4 : T4.det = 0 := by rw [T4, det_fin_two_of]; ring
  have d5 : T5.det = -3 * X ^ 2 - 2 * X + 1 := by rw [T5, det_fin_two_of]; ring
  have n1 : (X ^ 2 - 2 : ℂ[X]).natDegree = 2 := by
    rw [show (2 : ℂ[X]) = C 2 from rfl]
    compute_degree!
  have n2 : (1 - 2 * X : ℂ[X]).natDegree = 1 := by
    rw [show (2 : ℂ[X]) = C 2 from rfl]
    compute_degree!
  have n3 : (X ^ 3 - X : ℂ[X]).natDegree = 3 := by compute_degree!
  have n5 : (-3 * X ^ 2 - 2 * X + 1 : ℂ[X]).natDegree = 2 := by
    rw [show (2 : ℂ[X]) = C 2 from rfl, show (-3 : ℂ[X]) = C (-3) by rw [map_neg]; rfl]
    compute_degree!
  have two (z : smooth) : aeval D (2 * X : ℂ[X]) z = (2 : ℂ) • D z := by
    rw [show (2 : ℂ[X]) = C 2 from rfl, map_mul, aeval_C, aeval_X, mul_apply_eq_comp,
      Module.algebraMap_end_apply]
  have m4 (x y : smooth) : (x, y) ∈ sol T4 ↔ D (D x) + D y = 0 ∧ D x + y = 0 := by
    rw [mem_sol, Fin.forall_fin_two]
    simp [T4, pow_two]
  have r2 := rank_of_det _ _ 1 d2 n2 one_ne_zero
  refine ⟨⟨fun x y => ?_, rank_of_det _ _ 2 d1 n1 two_ne_zero⟩,
    ⟨fun x y => ?_, d2, r2, by rw [r2]; norm_num⟩,
    ⟨fun x y => ?_, rank_of_det _ _ 3 d3 n3 three_ne_zero⟩,
    ⟨m4, d4, fun x y => ?_, sol_infinite _ d4⟩,
    ⟨fun x y => ?_, rank_of_det _ _ 2 d5 n5 two_ne_zero⟩, ?_⟩
  · rw [mem_sol, Fin.forall_fin_two]
    refine and_congr ?_ ?_
    · rw [← sub_eq_zero (a := D x)]
      simp [T1, sub_eq_add_neg, add_assoc]
      rw [add_comm (-x)]
    · rw [← sub_eq_zero (a := D y)]
      simp only [T1, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, map_add,
        map_neg, map_one, aeval_X, LinearMap.neg_apply, LinearMap.add_apply, End.one_apply]
      rw [show D y - (x - y) = -x + (D y + y) by abel]
  · rw [mem_sol, Fin.forall_fin_two]
    refine and_congr ?_ ?_
    · rw [← sub_eq_zero (a := D x + D y)]
      simp only [T2, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, map_sub,
        map_one, aeval_X, LinearMap.sub_apply, End.one_apply]
      rw [sub_add_eq_add_sub]
    · rw [← sub_eq_zero (a := D x + D y)]
      simp only [T2, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, map_sub,
        map_one, aeval_X, LinearMap.sub_apply, End.one_apply]
      rw [add_sub_assoc]
  · rw [mem_sol, Fin.forall_fin_two]
    refine and_congr ?_ ?_
    · simp [T3, pow_two, ← sub_eq_add_neg, sub_eq_zero]
    · simp only [T3, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, map_neg,
        map_one, aeval_X, LinearMap.neg_apply, End.one_apply]
      rw [neg_add_eq_zero]
      exact eq_comm
  · rw [m4]
    constructor
    · intro h
      exact eq_neg_of_add_eq_zero_right h.2
    · rintro rfl
      rw [map_neg, add_neg_cancel, add_neg_cancel]
      exact ⟨rfl, rfl⟩
  · rw [mem_sol, Fin.forall_fin_two]
    refine and_congr ?_ ?_
    · rw [← sub_eq_zero (a := D x + _)]
      simp only [T5, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, two,
        map_sub, map_one, aeval_X, LinearMap.sub_apply, End.one_apply]
      rw [sub_add_eq_add_sub]
    · rw [← sub_eq_zero (a := _ + D y)]
      simp only [T5, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, two,
        map_sub, map_one, aeval_X, LinearMap.sub_apply, End.one_apply]
      rw [add_sub_assoc]
  · simp only [det_fin_two_of]
    norm_num

/-- `dev.mod.grid.constants.no-constant-left/one-function-twice`. For smooth `f`, `g` there is a smooth `x`
with `x' = f` and `x'' = g` exactly if `f' = g`, and then every `x` with `x' = f` satisfies both. The other
three options are false: "exactly if `f = g'`" and "always" fail for `f = 0`, `g = 1`; "exactly if `f = g`"
fails for `x = s²`. -/
theorem one_function_twice :
    (∀ f g : smooth, (∃ x : smooth, D x = f ∧ D (D x) = g) ↔ D f = g) ∧
    (∀ f g x : smooth, D f = g → D x = f → D x = f ∧ D (D x) = g) ∧
    ¬ (∀ f g : smooth, (∃ x : smooth, D x = f ∧ D (D x) = g) ↔ f = D g) ∧
    ¬ (∀ f g : smooth, ∃ x : smooth, D x = f ∧ D (D x) = g) ∧
    ¬ (∀ f g : smooth, (∃ x : smooth, D x = f ∧ D (D x) = g) ↔ f = g) := by
  have anti (f : smooth) : ∃ x : smooth, D x = f := by
    obtain ⟨x, hx⟩ := linear_onto 0 f
    exact ⟨x, by simpa using hx⟩
  have main (f g : smooth) : (∃ x : smooth, D x = f ∧ D (D x) = g) ↔ D f = g := by
    constructor
    · rintro ⟨x, rfl, rfl⟩
      rfl
    · intro h
      obtain ⟨x, hx⟩ := anti f
      exact ⟨x, hx, by rw [hx, h]⟩
  let one : smooth := ⟨fun _ => 1, show ContDiff ℝ ∞ _ from contDiff_const⟩
  have one0 : one ≠ 0 := fun h => one_ne_zero (congrFun (congrArg Subtype.val h) 0)
  have D1 : D one = 0 := Subtype.ext (funext fun s => deriv_const s (1 : ℂ))
  have no : ¬ ∃ x : smooth, D x = 0 ∧ D (D x) = one := by
    rintro ⟨x, h1, h2⟩
    rw [h1, map_zero] at h2
    exact one0 h2.symm
  refine ⟨main, fun f g x h hx => ⟨hx, by rw [hx, h]⟩, fun h => no ((h 0 one).2 D1.symm),
    fun h => no (h 0 one), fun h => ?_⟩
  -- `x = s²`
  let x : smooth := ⟨fun s => (s : ℂ) ^ 2,
    show ContDiff ℝ ∞ _ from (Complex.ofRealCLM.contDiff).pow 2⟩
  have dx (s : ℝ) : (D x).1 s = 2 * (s : ℂ) := by
    refine (has_deriv x s).unique ?_
    exact ((hasDerivAt_id' s).ofReal_comp.pow 2).congr_deriv (by norm_num)
  have ddx (s : ℝ) : (D (D x)).1 s = 2 := by
    refine (has_deriv (D x) s).unique ?_
    rw [show (D x).1 = fun s : ℝ => 2 * (s : ℂ) from funext dx]
    simpa using (hasDerivAt_id' s).ofReal_comp.const_mul (2 : ℂ)
  have e := (h (D x) (D (D x))).1 ⟨x, rfl, rfl⟩
  have := congrFun (congrArg Subtype.val e) 0
  rw [dx, ddx] at this
  norm_num at this

/-- The space `ℂ[X]` of polynomials, on which `t` acts as `d/ds`, is divisible. -/
theorem polynomials_divisible : IsDivisible ℂ[X] (AEval' (derivative : End ℂ ℂ[X])) := by
  intro a ha f
  obtain ⟨y, hy⟩ := m7 a ha ((AEval'.of _).symm f)
  exact ⟨AEval'.of _ y, by rw [poly_smul, hy, LinearEquiv.apply_symm_apply]⟩

/-- `dev.mod.grid.constants.no-constant-left/divisible-or-not`. Divisible: `ℚ` over `ℤ`, the smooth
functions over `ℂ[D]`, the complex polynomials over `ℂ[D]`. Not divisible: `ℤ` over `ℤ` (`2y = 1`), and
`ℂ²` over `ℂ[t]` for every matrix. Explanation: the characteristic polynomial kills the space; on
polynomials one can integrate, and for `l ≠ 0` the finite series `-(1/l) ∑ (D/l)^k` undoes `D - l`. -/
theorem divisible_or_not :
    IsDivisible ℤ ℚ ∧ ¬ IsDivisible ℤ ℤ ∧ (¬ ∃ y : ℤ, 2 * y = 1) ∧
    IsDivisible ℂ[X] (AEval' D) ∧ IsDivisible ℂ[X] (AEval' (derivative : End ℂ ℂ[X])) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, ¬ IsDivisible ℂ[X] (AEval' (Matrix.toLin' M))) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
      (T : End K V), T.charpoly ≠ 0 ∧ aeval T T.charpoly = 0 ∧ ¬ IsDivisible K[X] (AEval' T)) ∧
    (∀ f : ℂ[X], ∃ y : ℂ[X], derivative y = f) ∧
    (∀ (l : ℂ), l ≠ 0 → ∀ f : ℂ[X], ∀ N : ℕ, f.natDegree ≤ N →
      let y := -(l⁻¹ • ∑ k ∈ Finset.range (N + 1), (l⁻¹) ^ k • derivative^[k] f);
      derivative y - l • y = f) ∧
    (∀ f : ℂ[X], ∀ k : ℕ, f.natDegree < k → derivative^[k] f = 0) := by
  have no2 : ¬ ∃ y : ℤ, 2 * y = 1 := by
    rintro ⟨y, hy⟩
    omega
  refine ⟨fun a ha f => ?_, fun h => no2 ?_, no2, functions.divisible, polynomials_divisible,
    fun M => Differential.finite_not _,
    fun _ _ _ _ _ _ _ T => ⟨T.charpoly_monic.ne_zero, T.aeval_self_charpoly,
      Differential.finite_not T⟩, anti,
    fun l hl f N hN => ?_, fun f k hk => iterate_derivative_eq_zero hk⟩
  · exact ⟨f / a, by rw [zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 ha)]⟩
  · obtain ⟨y, hy⟩ := h 2 two_ne_zero 1
    exact ⟨y, by simpa using hy⟩
  · intro y
    set g : ℕ → ℂ[X] := fun k => (l⁻¹) ^ k • derivative^[k] f with hg
    have step (k : ℕ) : l⁻¹ • derivative (g k) = g (k + 1) := by
      simp only [hg]
      rw [derivative_smul, smul_smul, ← pow_succ', Function.iterate_succ_apply']
    have last : g (N + 1) = 0 := by
      simp only [hg]
      rw [iterate_derivative_eq_zero (by omega), smul_zero]
    have g0 : g 0 = f := by simp [hg]
    have tel : (∑ k ∈ Finset.range (N + 1), g k) - l⁻¹ • derivative (∑ k ∈ Finset.range (N + 1), g k)
        = f := by
      rw [map_sum, Finset.smul_sum]
      simp only [step]
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub', g0, last, sub_zero]
    have hy : y = -(l⁻¹ • ∑ k ∈ Finset.range (N + 1), g k) := rfl
    rw [hy, derivative_neg, derivative_smul, smul_neg, smul_inv_smul₀ hl, ← tel]
    abel

end Arche.Lessons.Claims.PidB5
