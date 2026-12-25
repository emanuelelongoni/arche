import Arche.Lessons.First.W5Linearise.FalseMixed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.FourCorners

/-!
Certificates for the drills of `library/drills/dev.ana.linearise.symmetric.four-corners.yaml`.

`dx g` and `dy g` are the slopes of `g : ℝ × ℝ → ℝ` along the first and the second axis, with the
other variable fixed. They are defined in the certificate of `ana.linearise.false-mixed`. A slope
that is claimed to exist is stated with `HasDerivAt`.
-/

open Arche.Lessons.First.W5Linearise
open Arche.Lessons.First.W5Linearise.FalseMixed (dx dy)

/-! ### Two steps, two orders -/

/-- The sum `f(b, d) - f(b, c) - f(a, d) + f(a, c)` over the corners of a rectangle. -/
def cornerSum (f : ℝ → ℝ → ℝ) (a b c d : ℝ) : ℝ := f b d - f b c - f a d + f a c

/-- Drill `dev.ana.linearise.symmetric.four-corners/sum-over-corners`. For `f(x, y) = x²y` the sum over
the four corners is `24`, and `f(3, y) - f(1, y)` grows by `24`, if `y` goes from `2` to `5`. The four
values, the difference `8y`, its values `16` and `40`, and the other brackets are those of the
explanation. For every function the sum is the same with both ways of setting the brackets. -/
theorem sum_over_corners :
    let f : ℝ → ℝ → ℝ := fun x y => x ^ 2 * y
    (f 3 5 - f 3 2 - f 1 5 + f 1 2 = 24 ∧ (f 3 5 - f 1 5) - (f 3 2 - f 1 2) = 24) ∧
    (f 3 5 = 45 ∧ f 3 2 = 18 ∧ f 1 5 = 5 ∧ f 1 2 = 2) ∧
    ((∀ y, f 3 y - f 1 y = 8 * y) ∧ f 3 2 - f 1 2 = 16 ∧ f 3 5 - f 1 5 = 40) ∧
    (45 - 18 - 5 + 2 : ℝ) = (45 - 5) - (18 - 2) ∧
    ∀ (g : ℝ → ℝ → ℝ) (a b c d : ℝ),
      cornerSum g a b c d = (g b d - g a d) - (g b c - g a c) ∧
      cornerSum g a b c d = (g b d - g b c) - (g a d - g a c) := by
  refine ⟨by norm_num, by norm_num, ⟨fun y => by ring, by norm_num, by norm_num⟩, by norm_num,
    fun g a b c d => ?_⟩
  unfold cornerSum
  constructor <;> ring

/-- Drill `dev.ana.linearise.symmetric.four-corners/always-zero`. The sum over the corners is `0` for
all `a`, `b`, `c`, `d` for the functions 0 and 2, and not for the functions 1 and 3, which fail at the
square with the corners `(0, 0)` and `(1, 1)`. If `f(x, y) = p(x) + q(y)`, the change along `x` does not
depend on `y`, and the sum is `0`. The two products are those of the explanation. -/
theorem always_zero :
    ((∀ a b c d, cornerSum (fun x y => x ^ 2 + Real.sin y) a b c d = 0) ∧
      (¬ ∀ a b c d, cornerSum (fun x y => x * y) a b c d = 0) ∧
      (∀ a b c d, cornerSum (fun x y => 3 * x - 2 * y + 5) a b c d = 0) ∧
      ¬ ∀ a b c d, cornerSum (fun x y => Real.exp (x + y)) a b c d = 0) ∧
    (cornerSum (fun x y => x * y) 0 1 0 1 ≠ 0 ∧
      cornerSum (fun x y => Real.exp (x + y)) 0 1 0 1 ≠ 0) ∧
    (∀ (p q : ℝ → ℝ) (a b c d : ℝ),
      (p b + q d) - (p a + q d) = (p b + q c) - (p a + q c) ∧
      cornerSum (fun x y => p x + q y) a b c d = 0) ∧
    (∀ a b c d, cornerSum (fun x y => x * y) a b c d = (b - a) * (d - c)) ∧
    ∀ a b c d, cornerSum (fun x y => Real.exp (x + y)) a b c d =
      (Real.exp b - Real.exp a) * (Real.exp d - Real.exp c) := by
  have hxy : ∀ a b c d, cornerSum (fun x y => x * y) a b c d = (b - a) * (d - c) :=
    fun a b c d => by unfold cornerSum; ring
  have hexp : ∀ a b c d, cornerSum (fun x y => Real.exp (x + y)) a b c d =
      (Real.exp b - Real.exp a) * (Real.exp d - Real.exp c) :=
    fun a b c d => by simp only [cornerSum, Real.exp_add]; ring
  have n1 : cornerSum (fun x y => x * y) 0 1 0 1 ≠ 0 := by rw [hxy]; norm_num
  have n3 : cornerSum (fun x y => Real.exp (x + y)) 0 1 0 1 ≠ 0 := by
    have h : Real.exp 1 - Real.exp 0 ≠ 0 :=
      sub_ne_zero.2 (Real.exp_lt_exp.2 one_pos).ne'
    rw [hexp]
    exact mul_ne_zero h h
  exact ⟨⟨fun a b c d => by unfold cornerSum; ring, fun h => n1 (h 0 1 0 1),
    fun a b c d => by unfold cornerSum; ring, fun h => n3 (h 0 1 0 1)⟩, ⟨n1, n3⟩,
    fun p q a b c d => ⟨by ring, by unfold cornerSum; ring⟩, hxy, hexp⟩

/-- Drill `dev.ana.linearise.symmetric.four-corners/slopes-of-slopes`. For `f(x, y) = x³y² + 5x` the
three slopes of slopes at `(1, 2)` are `12`, `12` and `24`. All the slopes exist at every point, with
the formulas of the explanation. -/
theorem slopes_of_slopes :
    let f : ℝ × ℝ → ℝ := fun p => p.1 ^ 3 * p.2 ^ 2 + 5 * p.1
    (dy (dx f) (1, 2) = 12 ∧ dx (dy f) (1, 2) = 12 ∧ dx (dx f) (1, 2) = 24) ∧
    (∀ x y, HasDerivAt (fun s => f (s, y)) (3 * x ^ 2 * y ^ 2 + 5) x ∧
      HasDerivAt (fun s => f (x, s)) (2 * x ^ 3 * y) y) ∧
    (∀ x y, dx f (x, y) = 3 * x ^ 2 * y ^ 2 + 5 ∧ dy f (x, y) = 2 * x ^ 3 * y) ∧
    ∀ x y, HasDerivAt (fun s => dx f (x, s)) (6 * x ^ 2 * y) y ∧
      HasDerivAt (fun s => dy f (s, y)) (6 * x ^ 2 * y) x ∧
      HasDerivAt (fun s => dx f (s, y)) (6 * x * y ^ 2) x := by
  intro f
  have first : ∀ x y, HasDerivAt (fun s => f (s, y)) (3 * x ^ 2 * y ^ 2 + 5) x ∧
      HasDerivAt (fun s => f (x, s)) (2 * x ^ 3 * y) y := fun x y => by
    constructor
    · refine (((hasDerivAt_pow 3 x).mul_const (y ^ 2)).add
        ((hasDerivAt_id' x).const_mul 5)).congr_deriv ?_
      norm_num
    · refine (((hasDerivAt_pow 2 y).const_mul (x ^ 3)).add_const (5 * x)).congr_deriv ?_
      norm_num
      ring
  have formulas : ∀ x y, dx f (x, y) = 3 * x ^ 2 * y ^ 2 + 5 ∧ dy f (x, y) = 2 * x ^ 3 * y :=
    fun x y => ⟨(first x y).1.deriv, (first x y).2.deriv⟩
  have second : ∀ x y, HasDerivAt (fun s => dx f (x, s)) (6 * x ^ 2 * y) y ∧
      HasDerivAt (fun s => dy f (s, y)) (6 * x ^ 2 * y) x ∧
      HasDerivAt (fun s => dx f (s, y)) (6 * x * y ^ 2) x := fun x y => by
    simp only [formulas]
    refine ⟨?_, ?_, ?_⟩
    · refine (((hasDerivAt_pow 2 y).const_mul (3 * x ^ 2)).add_const 5).congr_deriv ?_
      push_cast
      ring
    · refine (((hasDerivAt_pow 3 x).const_mul 2).mul_const y).congr_deriv ?_
      push_cast
      ring
    · refine ((((hasDerivAt_pow 2 x).const_mul 3).mul_const (y ^ 2)).add_const 5).congr_deriv ?_
      push_cast
      ring
  refine ⟨⟨(second 1 2).1.deriv.trans ?_, (second 1 2).2.1.deriv.trans ?_,
    (second 1 2).2.2.deriv.trans ?_⟩, first, formulas, second⟩ <;> norm_num

/-! ### When the order does not matter -/

/-- Drill `dev.ana.linearise.symmetric.four-corners/second-of-square`. For the given `H` and `K` and every
`A` the change of `A²` over the four corners is the matrix with the rows `1, 0` and `0, 1`. The entries
may be from any ring, so real and complex numbers are included. For all `A`, `H`, `K` the change is
`HK + KH`, which stays the same if `H` and `K` are exchanged. The two products are those of the
explanation, and they are different. -/
theorem second_of_square {R : Type*} [Ring R] [Nontrivial R] :
    let H : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]
    let K : Matrix (Fin 2) (Fin 2) R := !![0, 0; 1, 0]
    (∀ A : Matrix (Fin 2) (Fin 2) R,
      (A + H + K) ^ 2 - (A + H) ^ 2 - (A + K) ^ 2 + A ^ 2 = !![1, 0; 0, 1]) ∧
    (∀ A H K : Matrix (Fin 2) (Fin 2) R,
      (A + H + K) ^ 2 - (A + H) ^ 2 - (A + K) ^ 2 + A ^ 2 = H * K + K * H) ∧
    (H * K = !![1, 0; 0, 0] ∧ K * H = !![0, 0; 0, 1] ∧ H * K ≠ K * H) ∧
    ∀ H K : Matrix (Fin 2) (Fin 2) R, H * K + K * H = K * H + H * K := by
  intro H K
  have general : ∀ A H K : Matrix (Fin 2) (Fin 2) R,
      (A + H + K) ^ 2 - (A + H) ^ 2 - (A + K) ^ 2 + A ^ 2 = H * K + K * H :=
    fun A H K => by noncomm_ring
  have hHK : H * K = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, K]
  have hKH : K * H = !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, K]
  refine ⟨fun A => ?_, general, ⟨hHK, hKH, fun h => ?_⟩, fun H K => add_comm _ _⟩
  · rw [general, hHK, hKH]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [hHK, hKH] at h
    exact one_ne_zero (α := R) (by simpa using congrFun (congrFun h 0) 0)

/-- If `f` has the derivative `A` at `p`, its slopes along the axes are the values of `A` at the steps
`(1, 0)` and `(0, 1)`. -/
theorem slopes_eq {f : ℝ × ℝ → ℝ} {A : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ} (h : HasFDerivAt f A p) :
    dx f p = A (1, 0) ∧ dy f p = A (0, 1) := by
  constructor
  · exact (HasFDerivAt.comp_hasDerivAt p.1 (f := fun s => (s, p.2)) h
      (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2))).deriv
  · exact (HasFDerivAt.comp_hasDerivAt p.2 (f := fun s => (p.1, s)) h
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).deriv

/-- Let `f` be differentiable at every point of the plane, and `Df` differentiable at `a`. If `l` is the
slope of `∂x f` along `y` at `a`, and `m` the slope of `∂y f` along `x`, then `l = m`. This is
`ana.linearise.symmetric` for the steps `(0, 1)` and `(1, 0)`. -/
theorem mixed_eq {f : ℝ × ℝ → ℝ} (hf : ∀ p, DifferentiableAt ℝ f p) {a : ℝ × ℝ}
    (hD : DifferentiableAt ℝ (fderiv ℝ f) a) {l m : ℝ}
    (hl : HasDerivAt (fun y => dx f (a.1, y)) l a.2)
    (hm : HasDerivAt (fun x => dy f (x, a.2)) m a.1) : l = m := by
  have sym := (Symmetric.all_parts isOpen_univ
    (Set.mem_univ a) (fun p _ => hf p) hD).1 (0, 1) (1, 0)
  have val (w : ℝ × ℝ) : HasFDerivAt (fun p => fderiv ℝ f p w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) a)) a :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp a hD.hasFDerivAt
  simp only [(slopes_eq (hf _).hasFDerivAt).1] at hl
  simp only [(slopes_eq (hf _).hasFDerivAt).2] at hm
  have hl' := hl.unique (HasFDerivAt.comp_hasDerivAt a.2 (f := fun s => (a.1, s)) (val (1, 0))
    (HasDerivAt.prodMk (hasDerivAt_const a.2 a.1) (hasDerivAt_id' a.2)))
  have hm' := hm.unique (HasFDerivAt.comp_hasDerivAt a.1 (f := fun s => (s, a.2)) (val (0, 1))
    (HasDerivAt.prodMk (hasDerivAt_id' a.1) (hasDerivAt_const a.1 a.2)))
  rw [hl', hm']
  exact sym

/-- The derivative of `f` at every `(x, y)` takes the step `(h, k)` to
`(3x² + cy) h + (4x + 2y) k`. -/
def HasRule (c : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, ∃ A : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt f A (x, y) ∧
    ∀ h k : ℝ, A (h, k) = (3 * x ^ 2 + c * y) * h + (4 * x + 2 * y) * k

/-- The linear map of the rule at the point `p`. -/
noncomputable def rule (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (3 * p.1 ^ 2 + c * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (4 * p.1 + 2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem HasRule.hasFDerivAt {c : ℝ} {f : ℝ × ℝ → ℝ} (hf : HasRule c f) (p : ℝ × ℝ) :
    HasFDerivAt f (rule c p) p := by
  obtain ⟨A, hA, hv⟩ := hf p.1 p.2
  have e : A = rule c p := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← Prod.mk.eta (p := v), hv]
    simp [rule]
  rwa [e] at hA

/-- The two slopes that must agree: `c` and `4`. -/
theorem HasRule.eq_four {c : ℝ} {f : ℝ × ℝ → ℝ} (hf : HasRule c f) : c = 4 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) 0 := by
    rw [show fderiv ℝ f = rule c from funext fun p => (hf.hasFDerivAt p).fderiv]
    unfold rule
    fun_prop
  refine mixed_eq (fun p => (hf.hasFDerivAt p).differentiableAt) hD ?_ ?_
  · simp only [(slopes_eq (hf.hasFDerivAt _)).1]
    simpa [rule] using (hasDerivAt_id' (0 : ℝ)).const_mul c
  · simp only [(slopes_eq (hf.hasFDerivAt _)).2]
    simpa [rule] using (hasDerivAt_id' (0 : ℝ)).const_mul 4

/-- The function `x³ + 4xy + y²` has the derivative of the rule with `c = 4`. -/
theorem hasRule_four : HasRule 4 (fun p => p.1 ^ 3 + 4 * p.1 * p.2 + p.2 ^ 2) := by
  intro x y
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_snd
  refine ⟨_, ((h1.pow 3).add ((h1.const_mul 4).mul h2)).add (h2.pow 2), fun h k => ?_⟩
  simp
  ring

/-- Drill `dev.ana.linearise.symmetric.four-corners/make-it-fit`. A function with the derivative of the
rule exists exactly for `c = 4`, and each such function grows by `6` from `(0, 0)` to `(1, 1)`. The two
slopes that must agree are `c` and `4`, at every point. The function `x³ + 4xy + y²` has the
derivative, and it grows by `1 + 4 + 1 = 6`. The functions with this derivative are exactly those that
differ from it by a constant. -/
theorem make_it_fit :
    (∀ c, (∃ f, HasRule c f) ↔ c = 4) ∧
    (∀ c f, HasRule c f → f (1, 1) - f (0, 0) = 6) ∧
    (∀ c x y : ℝ, HasDerivAt (fun s => 3 * x ^ 2 + c * s) c y ∧
      HasDerivAt (fun s => 4 * s + 2 * y) 4 x) ∧
    (let F : ℝ × ℝ → ℝ := fun p => p.1 ^ 3 + 4 * p.1 * p.2 + p.2 ^ 2;
      HasRule 4 F ∧ F (1, 1) - F (0, 0) = 1 + 4 + 1 ∧
      ∀ f, HasRule 4 f ↔ ∃ w : ℝ, ∀ p, f p = F p + w) := by
  have shift : ∀ f, HasRule 4 f →
      ∃ w : ℝ, ∀ p : ℝ × ℝ, f p = p.1 ^ 3 + 4 * p.1 * p.2 + p.2 ^ 2 + w := by
    intro f hf
    have h (p : ℝ × ℝ) := (hf.hasFDerivAt p).sub (hasRule_four.hasFDerivAt p)
    have hc := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun p => (h p).differentiableAt)
      (fun p => by rw [(h p).fderiv, sub_self])
    refine ⟨f 0 - 0, fun p => ?_⟩
    have := hc p 0
    simp at this
    linarith
  refine ⟨fun c => ⟨fun ⟨f, hf⟩ => hf.eq_four, fun h => h ▸ ⟨_, hasRule_four⟩⟩, ?_, ?_,
    hasRule_four, by norm_num, fun f => ⟨shift f, ?_⟩⟩
  · intro c f hf
    obtain rfl := hf.eq_four
    obtain ⟨w, hw⟩ := shift f hf
    rw [hw, hw]
    norm_num
  · intro c x y
    exact ⟨by simpa using ((hasDerivAt_id' y).const_mul c).const_add (3 * x ^ 2),
      by simpa using ((hasDerivAt_id' x).const_mul 4).add_const (2 * y)⟩
  · rintro ⟨w, hw⟩ x y
    obtain ⟨A, hA, hv⟩ := hasRule_four x y
    refine ⟨A, ?_, hv⟩
    rw [show f = fun p => p.1 ^ 3 + 4 * p.1 * p.2 + p.2 ^ 2 + w from funext hw]
    exact hA.add_const w

/-- Drill `dev.ana.linearise.symmetric.four-corners/two-numbers`. If `f` is differentiable at every point
of the plane, the slope of `∂x f` along `y` at `(0, 0)` is `-1` and the slope of `∂y f` along `x` is `1`,
then `Df` is not differentiable at `(0, 0)`. The reason holds at every point: if `Df` is differentiable
there, `D²f` is symmetric, and the two slopes are equal, if they exist. The function of the explanation
satisfies all the assumptions. -/
theorem two_numbers :
    (∀ f : ℝ × ℝ → ℝ, (∀ p, DifferentiableAt ℝ f p) →
      HasDerivAt (fun y => dx f (0, y)) (-1) 0 → HasDerivAt (fun x => dy f (x, 0)) 1 0 →
      ¬ DifferentiableAt ℝ (fderiv ℝ f) (0, 0)) ∧
    (∀ f : ℝ × ℝ → ℝ, (∀ p, DifferentiableAt ℝ f p) → ∀ a : ℝ × ℝ,
      DifferentiableAt ℝ (fderiv ℝ f) a →
      (∀ v w, fderiv ℝ (fderiv ℝ f) a v w = fderiv ℝ (fderiv ℝ f) a w v) ∧
      ∀ l m, HasDerivAt (fun y => dx f (a.1, y)) l a.2 →
        HasDerivAt (fun x => dy f (x, a.2)) m a.1 → l = m) ∧
    ∃ f : ℝ × ℝ → ℝ, f (0, 0) = 0 ∧
      (∀ x y, (x, y) ≠ ((0, 0) : ℝ × ℝ) →
        f (x, y) = x * y * ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2))) ∧
      (∀ p, DifferentiableAt ℝ f p) ∧
      HasDerivAt (fun y => dx f (0, y)) (-1) 0 ∧ HasDerivAt (fun x => dy f (x, 0)) 1 0 := by
  refine ⟨fun f hf hl hm hD => ?_, fun f hf a hD => ⟨?_, fun l m hl hm => mixed_eq hf hD hl hm⟩,
    FalseMixed.f, by simp [FalseMixed.f_eq],
    fun x y _ => FalseMixed.f_eq x y,
    fun p => (FalseMixed.hasFDerivAt_f p).differentiableAt, ?_, ?_⟩
  · have := mixed_eq hf hD hl hm
    norm_num at this
  · exact (Symmetric.all_parts isOpen_univ
      (Set.mem_univ a) (fun p _ => hf p) hD).1
  · rw [FalseMixed.dx_f]
    exact FalseMixed.mixed_yx
  · rw [FalseMixed.dy_f]
    exact FalseMixed.mixed_xy

end Arche.Drills.Items.FourCorners
