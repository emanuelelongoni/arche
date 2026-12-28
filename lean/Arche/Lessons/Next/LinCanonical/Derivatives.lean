import Arche.Lessons.Operator.Chains

/-! The derivative on the solutions of `y'''' = y`, and the partial derivatives on the polynomials
in two variables of bounded degree. -/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.LinCanonical.Derivatives

section Fourth
open Real Polynomial

/-- `y` can be differentiated twice and `y'' = c y`. -/
def Second (c : ℝ) (y : ℝ → ℝ) : Prop :=
  Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ deriv (deriv y) = c • y

lemma d_add {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (f + g) = deriv f + deriv g := funext fun x => deriv_add (hf x) (hg x)

lemma d_smul (c : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (c • f) = c • deriv f := funext fun x => deriv_const_smul c (hf x)

/-- The real functions that can be differentiated four times and satisfy `y'''' = y`. -/
def U : Submodule ℝ (ℝ → ℝ) where
  carrier := {y | Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
    Differentiable ℝ (deriv (deriv y)) ∧ Differentiable ℝ (deriv (deriv (deriv y))) ∧
    deriv (deriv (deriv (deriv y))) = y}
  zero_mem' := by
    have : deriv (0 : ℝ → ℝ) = 0 := by ext x; simp
    simp [this]
  add_mem' := by
    rintro f g ⟨f0, f1, f2, f3, f4⟩ ⟨g0, g1, g2, g3, g4⟩
    refine ⟨f0.add g0, ?_⟩
    rw [d_add f0 g0]
    refine ⟨f1.add g1, ?_⟩
    rw [d_add f1 g1]
    refine ⟨f2.add g2, ?_⟩
    rw [d_add f2 g2]
    exact ⟨f3.add g3, by rw [d_add f3 g3, f4, g4]⟩
  smul_mem' := by
    rintro c f ⟨f0, f1, f2, f3, f4⟩
    refine ⟨f0.const_smul c, ?_⟩
    rw [d_smul c f0]
    refine ⟨f1.const_smul c, ?_⟩
    rw [d_smul c f1]
    refine ⟨f2.const_smul c, ?_⟩
    rw [d_smul c f2]
    exact ⟨f3.const_smul c, by rw [d_smul c f3, f4]⟩

lemma deriv_mem {y : ℝ → ℝ} (h : y ∈ U) : deriv y ∈ U := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4.symm ▸ h0, by rw [h4]⟩

/-- The derivative as an operator on `U`. -/
def D : Module.End ℝ U where
  toFun y := ⟨deriv y, deriv_mem y.2⟩
  map_add' f g := Subtype.ext (d_add f.2.1 g.2.1)
  map_smul' c f := Subtype.ext (d_smul c f.2.1)

/-- The two halves of `y`. -/
def plus (y : ℝ → ℝ) : ℝ → ℝ := (1 / 2 : ℝ) • (y + deriv (deriv y))
def minus (y : ℝ → ℝ) : ℝ → ℝ := (1 / 2 : ℝ) • (y - deriv (deriv y))

lemma d_sub {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (f - g) = deriv f - deriv g := funext fun x => deriv_sub (hf x) (hg x)

lemma halves {y : ℝ → ℝ} (h : y ∈ U) :
    y = plus y + minus y ∧ Second 1 (plus y) ∧ Second (-1) (minus y) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨by ext x; simp [plus, minus]; ring, ⟨(h0.add h2).const_smul _, ?_⟩,
    (h0.sub h2).const_smul _, ?_⟩
  · rw [plus, d_smul _ (h0.add h2), d_add h0 h2]
    refine ⟨(h1.add h3).const_smul _, ?_⟩
    rw [d_smul _ (h1.add h3), d_add h1 h3, h4, one_smul, add_comm]
  · rw [minus, d_smul _ (h0.sub h2), d_sub h0 h2]
    refine ⟨(h1.sub h3).const_smul _, ?_⟩
    rw [d_smul _ (h1.sub h3), d_sub h1 h3, h4]
    ext x; simp; ring

lemma halves_unique {y p q : ℝ → ℝ} (hp : Second 1 p) (hq : Second (-1) q) (h : y = p + q) :
    p = plus y ∧ q = minus y := by
  have h2 : deriv (deriv y) = p - q := by
    rw [h, d_add hp.1 hq.1, d_add hp.2.1 hq.2.1, hp.2.2, hq.2.2, one_smul, neg_one_smul,
      sub_eq_add_neg]
  constructor <;> ext x <;> simp only [plus, minus, h2] <;> simp [h] <;> ring

/-- The halves of `p` for the factors `t - 1` and `t + 1`. -/
def rise (p : ℝ → ℝ) : ℝ → ℝ := (1 / 2 : ℝ) • (p + deriv p)
def fall (p : ℝ → ℝ) : ℝ → ℝ := (1 / 2 : ℝ) • (p - deriv p)

lemma quarters {p : ℝ → ℝ} (h : Second 1 p) :
    p = rise p + fall p ∧ (Differentiable ℝ (rise p) ∧ deriv (rise p) = rise p) ∧
      Differentiable ℝ (fall p) ∧ deriv (fall p) = -fall p := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨by ext x; simp [rise, fall]; ring, ⟨(h0.add h1).const_smul _, ?_⟩,
    (h0.sub h1).const_smul _, ?_⟩
  · rw [rise, d_smul _ (h0.add h1), d_add h0 h1, h2, one_smul, add_comm]
  · rw [fall, d_smul _ (h0.sub h1), d_sub h0 h1, h2, one_smul, ← smul_neg, neg_sub]

lemma exponential {r : ℝ → ℝ} (c : ℝ) (h : Differentiable ℝ r) (e : deriv r = c • r) :
    ∃ a : ℝ, r = fun x => a * exp (c * x) := by
  have hd (x : ℝ) : HasDerivAt (fun x => r x * exp (-(c * x))) 0 x := by
    have h1 := (h x).hasDerivAt
    rw [e] at h1
    have h2 : HasDerivAt (fun x => exp (-(c * x))) (exp (-(c * x)) * -(c * 1)) x :=
      ((hasDerivAt_id x).const_mul c).neg.exp
    refine (h1.mul h2).congr_deriv ?_
    simp; ring
  refine ⟨r 0, funext fun x => ?_⟩
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at this
  rw [← this, mul_assoc, ← exp_add]; simp

/-- The energy argument: `q'' = -q` forces `q = q(0) cos + q'(0) sin`. -/
lemma oscillation {q : ℝ → ℝ} (h : Second (-1) q) :
    q = fun x => q 0 * cos x + deriv q 0 * sin x := by
  obtain ⟨h0, h1, h2⟩ := h
  let g := fun x => q x - q 0 * cos x - deriv q 0 * sin x
  let k := fun x => deriv q x + q 0 * sin x - deriv q 0 * cos x
  have hg (x : ℝ) : HasDerivAt g (k x) x := by
    refine (((h0 x).hasDerivAt.sub ((hasDerivAt_cos x).const_mul (q 0))).sub
      ((hasDerivAt_sin x).const_mul (deriv q 0))).congr_deriv ?_
    simp only [k]; ring
  have hk (x : ℝ) : HasDerivAt k (-g x) x := by
    have hq := (h1 x).hasDerivAt
    rw [h2] at hq
    refine ((hq.add ((hasDerivAt_sin x).const_mul (q 0))).sub
      ((hasDerivAt_cos x).const_mul (deriv q 0))).congr_deriv ?_
    simp [g]; ring
  have hs (x : ℝ) : HasDerivAt (fun x => g x ^ 2 + k x ^ 2) 0 x := by
    refine (((hg x).pow 2).add ((hk x).pow 2)).congr_deriv ?_
    simp; ring
  funext x
  have c := is_const_of_deriv_eq_zero (fun x => (hs x).differentiableAt) (fun x => (hs x).deriv) x 0
  have g0 : g 0 = 0 := by simp [g]
  have k0 : k 0 = 0 := by simp [k]
  simp only [g0, k0] at c
  have : g x = 0 := by nlinarith [sq_nonneg (g x), sq_nonneg (k x)]
  simp only [g] at this
  linarith

/-- The combinations of the four functions. -/
def comb (a b c d : ℝ) : ℝ → ℝ := fun x => a * exp x + b * exp (-x) + c * cos x + d * sin x

lemma comb_deriv (a b c d : ℝ) : Differentiable ℝ (comb a b c d) ∧
    deriv (comb a b c d) = comb a (-b) d (-c) := by
  have h (x : ℝ) : HasDerivAt (comb a b c d) (comb a (-b) d (-c) x) x := by
    refine (((((hasDerivAt_exp x).const_mul a).add ((hasDerivAt_neg x).exp.const_mul b)).add
      ((hasDerivAt_cos x).const_mul c)).add ((hasDerivAt_sin x).const_mul d)).congr_deriv ?_
    simp [comb]; ring
  exact ⟨fun x => (h x).differentiableAt, funext fun x => (h x).deriv⟩

lemma comb_mem (a b c d : ℝ) : comb a b c d ∈ U := by
  refine ⟨(comb_deriv ..).1, ?_⟩
  rw [(comb_deriv ..).2]
  refine ⟨(comb_deriv ..).1, ?_⟩
  rw [(comb_deriv ..).2]
  refine ⟨(comb_deriv ..).1, ?_⟩
  rw [(comb_deriv ..).2]
  exact ⟨(comb_deriv ..).1, by rw [(comb_deriv ..).2]; simp⟩

lemma comb_zero {a b c d : ℝ} (h : comb a b c d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have z : deriv (0 : ℝ → ℝ) = 0 := by ext x; simp
  have h1 := congrArg deriv h
  rw [(comb_deriv ..).2, z] at h1
  have h2 := congrArg deriv h1
  rw [(comb_deriv ..).2, z] at h2
  have h3 := congrArg deriv h2
  rw [(comb_deriv ..).2, z] at h3
  have e0 := congrFun h 0
  have e1 := congrFun h1 0
  have e2 := congrFun h2 0
  have e3 := congrFun h3 0
  simp [comb] at e0 e1 e2 e3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma comb_surj {y : ℝ → ℝ} (h : y ∈ U) : ∃ a b c d, y = comb a b c d := by
  obtain ⟨e, hp, hq⟩ := halves h
  obtain ⟨f, ⟨r0, r1⟩, s0, s1⟩ := quarters hp
  obtain ⟨a, ha⟩ := exponential 1 r0 (by rw [one_smul]; exact r1)
  obtain ⟨b, hb⟩ := exponential (-1) s0 (by rw [neg_one_smul]; exact s1)
  refine ⟨a, b, minus y 0, deriv (minus y) 0, ?_⟩
  refine (e.trans (congrArg₂ (· + ·) (f.trans (congrArg₂ (· + ·) ha hb)) (oscillation hq))).trans ?_
  ext x
  simp [comb]; ring

/-- `e^x`, `e^(-x)`, `cos x`, `sin x`. -/
def four : Fin 4 → ℝ → ℝ := ![exp, fun x => exp (-x), cos, sin]

lemma four_mem (i : Fin 4) : four i ∈ U := by
  fin_cases i
  · convert comb_mem 1 0 0 0 using 1; ext x; simp [four, comb]
  · convert comb_mem 0 1 0 0 using 1; ext x; simp [four, comb]
  · convert comb_mem 0 0 1 0 using 1; ext x; simp [four, comb]
  · convert comb_mem 0 0 0 1 using 1; ext x; simp [four, comb]

lemma four_sum (c : Fin 4 → ℝ) :
    ((∑ i, c i • (⟨four i, four_mem i⟩ : U) : U) : ℝ → ℝ) = comb (c 0) (c 1) (c 2) (c 3) := by
  ext x; simp [Fin.sum_univ_four, four, comb]

lemma four_basis : ∃ b : Module.Basis (Fin 4) ℝ U, ∀ i, (b i : ℝ → ℝ) = four i := by
  have li : LinearIndependent ℝ (fun i => (⟨four i, four_mem i⟩ : U)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have := comb_zero ((four_sum c).symm.trans (congrArg Subtype.val hc))
    intro i
    fin_cases i
    exacts [this.1, this.2.1, this.2.2.1, this.2.2.2]
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range fun i => (⟨four i, four_mem i⟩ : U)) := by
    rintro ⟨y, hy⟩ -
    obtain ⟨a, b, c, d, rfl⟩ := comb_surj hy
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨![a, b, c, d], Subtype.ext (four_sum _)⟩
  exact ⟨Module.Basis.mk li sp, fun i => by rw [Module.Basis.mk_apply]⟩

/-- The two halves are the values at `y` of the two terms of `½(t²+1) - ½(t²-1)`, with `D` for `t`. -/
lemma halves_poly (y : U) :
    ((aeval D (C (1 / 2 : ℝ) * (X ^ 2 + 1)) y : U) : ℝ → ℝ) = plus y ∧
    ((aeval D (-(C (1 / 2 : ℝ) * (X ^ 2 - 1))) y : U) : ℝ → ℝ) = minus y := by
  constructor <;> ext x <;>
    simp [plus, minus, D, pow_two, Algebra.algebraMap_eq_smul_one] <;> ring

/-- lin.canonical.eg-fourth-derivative: the splitting of `U` by the coprime factors of `t⁴ - 1`,
the further splitting of the first part, and the basis, in the order of the text. -/
theorem fourthDerivative :
    (∀ y ∈ U, deriv y ∈ U) ∧
    (IsCoprime (X ^ 2 - 1 : ℝ[X]) (X ^ 2 + 1) ∧
      C (1 / 2 : ℝ) * (X ^ 2 + 1) - C (1 / 2 : ℝ) * (X ^ 2 - 1) = 1 ∧
      (X ^ 2 - 1 : ℝ[X]) * (X ^ 2 + 1) = X ^ 4 - 1) ∧
    (∀ y : U, ((aeval D (C (1 / 2 : ℝ) * (X ^ 2 + 1)) y : U) : ℝ → ℝ) = plus y ∧
      ((aeval D (-(C (1 / 2 : ℝ) * (X ^ 2 - 1))) y : U) : ℝ → ℝ) = minus y) ∧
    (∀ y ∈ U, y = plus y + minus y ∧ Second 1 (plus y) ∧ Second (-1) (minus y) ∧
      ∀ p q, Second 1 p → Second (-1) q → y = p + q → p = plus y ∧ q = minus y) ∧
    (∀ p, Second 1 p → p = rise p + fall p ∧ deriv (rise p) = rise p ∧
      deriv (fall p) = -fall p ∧ (∃ a : ℝ, rise p = fun x => a * exp x) ∧
      ∃ b : ℝ, fall p = fun x => b * exp (-x)) ∧
    (∀ x : ℝ, (X ^ 2 + 1 : ℝ[X]).eval x ≠ 0) ∧
    (∀ q ∈ U, Second (-1) q → q ≠ 0 → ∀ l : ℝ, deriv q ≠ l • q) ∧
    (∀ q, Second (-1) q → q = fun x => q 0 * cos x + deriv q 0 * sin x) ∧
    (∃ b : Module.Basis (Fin 4) ℝ U, ∀ i, (b i : ℝ → ℝ) = four i) ∧
    Module.finrank ℝ U = 4 := by
  have half : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : ℝ[X]) := by
    rw [← C_add, ← C_1]; norm_num
  have bez : C (1 / 2 : ℝ) * (X ^ 2 + 1) - C (1 / 2 : ℝ) * (X ^ 2 - 1) = 1 := by
    linear_combination half
  refine ⟨fun y => deriv_mem, ⟨⟨-C (1 / 2), C (1 / 2), by linear_combination bez⟩, bez, by ring⟩,
    halves_poly, fun y hy => ⟨(halves hy).1, (halves hy).2.1, (halves hy).2.2,
      fun p q hp hq h => halves_unique hp hq h⟩, fun p hp => ?_, fun x => ?_, ?_,
    fun q => oscillation, four_basis, ?_⟩
  · obtain ⟨f, ⟨r0, r1⟩, s0, s1⟩ := quarters hp
    obtain ⟨a, ha⟩ := exponential 1 r0 (by rw [one_smul]; exact r1)
    obtain ⟨b, hb⟩ := exponential (-1) s0 (by rw [neg_one_smul]; exact s1)
    exact ⟨f, r1, s1, ⟨a, by simpa using ha⟩, b, by simpa using hb⟩
  · simp only [eval_add, eval_pow, eval_X, eval_one]; positivity
  · intro q _ hq q0 l hl
    apply q0
    have h2 := hq.2.2
    rw [hl, d_smul l hq.1, hl] at h2
    funext x
    have := congrFun h2 x
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have : (l ^ 2 + 1) * q x = 0 := by linear_combination this
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  · obtain ⟨b, _⟩ := four_basis
    simpa using Module.finrank_eq_card_basis b

end Fourth

section Partial
open MvPolynomial Module
open Arche.Lessons.Operator (Chains.Idx Chains.tailRank Chains.lengths)
variable (K : Type*) [Field K]

/-- The polynomials in `x = X 0` and `y = X 1` of degree at most `n`. -/
abbrev V (n : ℕ) : Submodule K (MvPolynomial (Fin 2) K) := restrictTotalDegree (Fin 2) K n

variable {K}

/-- The product of powers `x^a y^b`. -/
abbrev mono (a b : ℕ) : MvPolynomial (Fin 2) K := X 0 ^ a * X 1 ^ b

lemma mono_eq (s : Fin 2 →₀ ℕ) : (monomial s (1 : K)) = mono (s 0) (s 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]; simp [mono]

lemma mono_mem {a b n : ℕ} (h : a + b ≤ n) : (mono a b : MvPolynomial (Fin 2) K) ∈ V K n := by
  rw [mem_restrictTotalDegree]
  refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans ?_)
  simpa using h

lemma sum_eq (s : Fin 2 →₀ ℕ) : (s.sum fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

lemma V_span (n : ℕ) : V K n = Submodule.span K {f | ∃ a b, a + b ≤ n ∧ f = mono a b} := by
  apply le_antisymm
  · rw [V, restrictTotalDegree, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact Submodule.subset_span ⟨s 0, s 1, by rw [← sum_eq]; exact hs, mono_eq s⟩
  · rw [Submodule.span_le]
    rintro _ ⟨a, b, h, rfl⟩
    exact mono_mem h

/-- A linear map that sends the products of powers of `V n` into `W` sends `V n` into `W`. -/
lemma V_maps {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M] (W : Submodule K M)
    (T : MvPolynomial (Fin 2) K →ₗ[K] M) (h : ∀ a b, a + b ≤ n → T (mono a b) ∈ W) :
    ∀ f ∈ V K n, T f ∈ W := by
  intro f hf
  rw [V_span] at hf
  refine (Submodule.span_le (p := W.comap T)).mpr ?_ hf
  rintro _ ⟨a, b, hab, rfl⟩
  exact h a b hab

/-- The derivatives with respect to `x` and to `y`, and their sum. -/
def dx : End K (MvPolynomial (Fin 2) K) := (pderiv 0).toLinearMap
def dy : End K (MvPolynomial (Fin 2) K) := (pderiv 1).toLinearMap

def de : End K (MvPolynomial (Fin 2) K) := dx + dy

lemma dx_mono (a b : ℕ) : dx (mono a b : MvPolynomial (Fin 2) K) = (a : K) • mono (a - 1) b := by
  simp [dx, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, MvPolynomial.smul_eq_C_mul]; ring

lemma dy_mono (a b : ℕ) : dy (mono a b : MvPolynomial (Fin 2) K) = (b : K) • mono a (b - 1) := by
  simp [dy, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, MvPolynomial.smul_eq_C_mul]; ring

lemma dx_mem (n : ℕ) : ∀ f ∈ V K n, dx f ∈ V K n :=
  V_maps _ _ fun a b h => by
    rw [dx_mono]; exact Submodule.smul_mem _ _ (mono_mem (by omega))

lemma dy_mem (n : ℕ) : ∀ f ∈ V K n, dy f ∈ V K n :=
  V_maps _ _ fun a b h => by
    rw [dy_mono]; exact Submodule.smul_mem _ _ (mono_mem (by omega))

/-- `D` and `E` on `V n`. -/
def Dx (n : ℕ) : End K (V K n) := dx.restrict (dx_mem n)
def Ex (n : ℕ) : End K (V K n) :=
  de.restrict fun f hf => (V K n).add_mem (dx_mem n f hf) (dy_mem n f hf)

lemma dx_pow (m b j : ℕ) : (dx ^ j) (mono m b : MvPolynomial (Fin 2) K) =
    (m.descFactorial j : K) • mono (m - j) b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, dx_mono, smul_smul,
      Nat.descFactorial_succ, Nat.sub_sub]
    congr 1; push_cast; ring

/-- The first vector `x^(n-k) y^k` of the chain with the number `k`, and the length of the chain. -/
def first (n : ℕ) (k : Fin (n + 1)) : V K n := ⟨mono (n - k) k, mono_mem (by omega)⟩
def len (n : ℕ) (k : Fin (n + 1)) : ℕ := n - k + 1

lemma Dx_pow (n : ℕ) (k : Fin (n + 1)) (j : ℕ) :
    (((Dx n ^ j) (first n k) : V K n) : MvPolynomial (Fin 2) K) =
      ((n - k : ℕ).descFactorial j : K) • mono (n - k - j) k := by
  rw [← dx_pow]
  have (f : V K n) : (((Dx n ^ j) f : V K n) : MvPolynomial (Fin 2) K) = (dx ^ j) f := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl
  exact this _

lemma Dx_end (n : ℕ) (k : Fin (n + 1)) : (Dx n ^ len n k) (first n k : V K n) = 0 := by
  apply Subtype.ext
  rw [Dx_pow, len, Nat.descFactorial_of_lt (Nat.lt_succ_self _)]; simp

/-- The place of `x^a y^b` in the chains. -/
def place (n : ℕ) : Chains.Idx (len n) ≃ {s : Fin 2 →₀ ℕ | (s.sum fun _ e => e) ≤ n} where
  toFun i := ⟨Finsupp.equivFunOnFinite.symm ![n - i.1 - i.2, i.1], by
    have := i.1.isLt
    have h : ((Finsupp.equivFunOnFinite.symm ![n - i.1 - i.2, i.1] : Fin 2 →₀ ℕ).sum fun _ e => e) =
      (n - i.1 - i.2) + i.1 := by rw [sum_eq]; simp
    rw [Set.mem_ofPred_eq, h]; omega⟩
  invFun s := ⟨⟨s.1 1, by have := s.2; rw [Set.mem_ofPred_eq, sum_eq] at this; omega⟩,
    ⟨n - s.1 1 - s.1 0, by simp only [len]; omega⟩⟩
  left_inv := by
    rintro ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
    simp only [len] at hj
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Sigma.mk.injEq, true_and]
    exact heq_of_eq (Fin.ext (show n - k - (n - k - j) = j by omega))
  right_inv := by
    rintro ⟨s, hs⟩
    rw [Set.mem_ofPred_eq, sum_eq] at hs
    apply Subtype.ext
    ext i
    fin_cases i
    · simp; omega
    · simp

lemma basis_apply (S : Set (Fin 2 →₀ ℕ)) (i : S) :
    (basisRestrictSupport K S i : MvPolynomial (Fin 2) K) = monomial i.1 1 := by
  have : basisRestrictSupport K S i =
      ⟨monomial i.1 1, (monomial_mem_restrictSupport K).mpr (.inl i.2)⟩ := by
    rw [Basis.apply_eq_iff]
    ext s
    change (monomial i.1 (1 : K)).coeff s.1 = _
    rw [coeff_monomial, Finsupp.single_apply]
    simp [Subtype.ext_iff]
  exact congrArg Subtype.val this

variable [CharZero K]

/-- The chains form a basis: up to nonzero factors they are the products of powers. -/
lemma chains (n : ℕ) : ∃ b : Basis (Chains.Idx (len n)) K (V K n),
    ∀ k j, b ⟨k, j⟩ = (Dx n ^ j.val) (first n k) := by
  let c : Basis (Chains.Idx (len n)) K (V K n) :=
    (basisRestrictSupport K {s : Fin 2 →₀ ℕ | (s.sum fun _ e => e) ≤ n}).reindex (place n).symm
  have hc (k : Fin (n + 1)) (j : Fin (len n k)) :
      (c ⟨k, j⟩ : MvPolynomial (Fin 2) K) = mono (n - k - j) k := by
    have : (c ⟨k, j⟩ : MvPolynomial (Fin 2) K) = monomial (place n ⟨k, j⟩).1 1 :=
      (congrArg Subtype.val (Basis.reindex_apply (basisRestrictSupport K _) (place n).symm ⟨k, j⟩)).trans
        (basis_apply _ (place n ⟨k, j⟩))
    rw [this, mono_eq]; simp [place]
  have nz (i : Chains.Idx (len n)) : ((n - i.1 : ℕ).descFactorial i.2 : K) ≠ 0 := by
    have : i.2.val < n - i.1 + 1 := i.2.isLt
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
  refine ⟨c.unitsSMul fun i => Units.mk0 _ (nz i), fun k j => ?_⟩
  apply Subtype.ext
  rw [Dx_pow, Basis.unitsSMul_apply, ← hc k j]
  rfl

omit [CharZero K] in
/-- `x ↦ x`, `y ↦ y + c x` maps `V n` into itself. -/
lemma shear_mem (c : K) (n : ℕ) : ∀ f ∈ V K n,
    (aeval ![X 0, X 1 + C c * X 0] : MvPolynomial (Fin 2) K →ₐ[K] _).toLinearMap f ∈ V K n :=
  V_maps _ _ fun a b h => by
    have h1 : (X 1 + C c * X 0 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
    rw [mem_restrictTotalDegree]
    simp only [mono, AlgHom.toLinearMap_apply, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    refine (totalDegree_mul _ _).trans
      ((add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans ?_)
    rw [totalDegree_X]
    nlinarith

omit [CharZero K] in
lemma shear_shear (c d : K) (h : d + c = 0) (f : MvPolynomial (Fin 2) K) :
    aeval ![X 0, X 1 + C c * X 0] (aeval ![X 0, X 1 + C d * X 0] f) = f := by
  rw [← AlgHom.comp_apply]
  refine DFunLike.congr_fun (algHom_ext (g := AlgHom.id K _) fun i => ?_) f
  fin_cases i
  · simp
  · simp only [Fin.mk_one, AlgHom.comp_apply, aeval_X, Matrix.cons_val_one, map_add, map_mul,
      Matrix.cons_val_zero, AlgHom.id_apply, algHom_C, algebraMap_eq]
    have := congrArg (C (σ := Fin 2)) h
    rw [map_add, map_zero] at this
    linear_combination X 0 * this

/-- The map `P` that replaces `y` by `y - x`. -/
def P (n : ℕ) : V K n ≃ₗ[K] V K n :=
  LinearEquiv.ofLinearMap
    ((aeval ![X 0, X 1 + C (-1) * X 0] : MvPolynomial (Fin 2) K →ₐ[K] _).toLinearMap.restrict
      (shear_mem (-1) n))
    ((aeval ![X 0, X 1 + C 1 * X 0] : MvPolynomial (Fin 2) K →ₐ[K] _).toLinearMap.restrict
      (shear_mem 1 n))
    (LinearMap.ext fun f => Subtype.ext (shear_shear (-1) 1 (by ring) f.1))
    (LinearMap.ext fun f => Subtype.ext (shear_shear 1 (-1) (by ring) f.1))

omit [CharZero K] in
lemma P_apply (n : ℕ) (f : V K n) :
    ((P n f : V K n) : MvPolynomial (Fin 2) K) = aeval ![X 0, X 1 - X 0] f.1 := by
  have : (X 1 - X 0 : MvPolynomial (Fin 2) K) = X 1 + C (-1) * X 0 := by simp [sub_eq_add_neg]
  rw [this]; rfl

omit [CharZero K] in
/-- `P` on all polynomials. -/
abbrev shear : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0]

omit [CharZero K] in
/-- `E` takes the derivative with respect to `x` when `z = y - x` is held fixed. -/
lemma chain_rule (f : MvPolynomial (Fin 2) K) :
    de (shear f) = shear (dx f) := by
  have x0 : de (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [de, dx, dy, pderiv_X]
  have z0 : de (X 1 - X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [de, dx, dy, pderiv_X]
  have leib (f g : MvPolynomial (Fin 2) K) :
      de (f * g) = f * de g + g * de f := by
    simp [de, dx, dy, Derivation.leibniz]; ring
  induction f using MvPolynomial.induction_on with
  | C a => simp [de, dx, dy]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have l : dx (p * X i) = p * dx (X i) + X i * dx p := by simp [dx, Derivation.leibniz]
    rw [map_mul, leib, hp, l, map_add, map_mul, map_mul]
    congr 1
    fin_cases i
    · simp only [Fin.zero_eta, aeval_X, Matrix.cons_val_zero, x0]; simp [dx, pderiv_X]
    · simp only [Fin.mk_one, aeval_X, Matrix.cons_val_one, dx]
      simp [pderiv_X]
      exact Or.inr ((map_sub de _ _).symm.trans z0)

omit [CharZero K] in
lemma E_P (n : ℕ) (f : V K n) : Ex n (P n f) = P n (Dx n f) := by
  apply Subtype.ext
  rw [P_apply]
  change de (P n f).1 = _
  rw [P_apply, chain_rule]; rfl

omit [CharZero K] in
lemma E_P_pow (n j : ℕ) (f : V K n) : (Ex n ^ j) (P n f) = P n ((Dx n ^ j) f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, E_P]

/-- `D` maps `V (n+1)` onto `V n`. -/
lemma onto (n : ℕ) : (V K (n + 1)).map (dx (K := K)) = V K n := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine V_maps (V K n) dx fun a b h => ?_
    rw [dx_mono]
    rcases a with _ | a
    · simp
    · exact Submodule.smul_mem _ _ (mono_mem (by omega))
  · nth_rw 1 [V_span]
    rw [Submodule.span_le]
    rintro _ ⟨a, b, h, rfl⟩
    refine ⟨((a + 1 : ℕ) : K)⁻¹ • mono (a + 1) b,
      Submodule.smul_mem _ _ (mono_mem (by omega)), ?_⟩
    rw [map_smul, dx_mono, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero a),
      one_smul, Nat.add_sub_cancel]

lemma dimension (n : ℕ) : finrank K (V K n) = ∑ i ∈ Finset.range (n + 1), (i + 1) := by
  obtain ⟨b, _⟩ := chains (K := K) n
  rw [finrank_eq_card_basis b, Fintype.card_sigma]
  have (k : Fin (n + 1)) : Fintype.card (Fin (len n k)) = n - k + 1 := Fintype.card_fin _
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun k => n - k + 1) (n + 1), ← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.mp hi; omega

lemma ranks (k : ℕ) : finrank K (LinearMap.range (Dx (K := K) 2 ^ k)) = ∑ i : Fin 3, (len 2 i - k) := by
  obtain ⟨b, hb⟩ := chains (K := K) 2
  exact Chains.tailRank _ _ _ (Dx_end 2) b hb k

/-- Chains of an operator: `T^(m i) v_i = 0`, and the vectors `T^j v_i` with `j < m i` are a basis. -/
def IsChains {W : Type*} [AddCommGroup W] [Module K W] {I : Type*} (T : End K W) (m : I → ℕ)
    (v : I → W) : Prop :=
  (∀ i, (T ^ m i) (v i) = 0) ∧
    ∃ b : Basis (Chains.Idx m) K W, ∀ i j, b ⟨i, j⟩ = (T ^ j.val) (v i)

/-- lin.canonical.eg-two-variables: the chains of `∂/∂x` on the polynomials of degree at most `n`,
the ranks for `n = 2`, and the derivative in the diagonal direction. -/
theorem twoVariables :
    (∀ n, finrank K (V K n) = ∑ i ∈ Finset.range (n + 1), (i + 1)) ∧
    (∀ n (k : Fin (n + 1)) (j : ℕ), (((Dx n ^ j) (first n k) : V K n) : MvPolynomial (Fin 2) K) =
      ((n - k : ℕ).descFactorial j : K) • mono (n - k - j) k ∧
      (j ≤ n - k → ((n - k : ℕ).descFactorial j : K) ≠ 0)) ∧
    (∀ n, IsChains (Dx (K := K) n) (len n) (first n) ∧
      ∀ l, 1 ≤ l → l ≤ n + 1 → ∃! k, len n k = l) ∧
    (∀ n, (V K (n + 1)).map (dx (K := K)) = V K n) ∧
    (fun k : Fin 4 => finrank K (LinearMap.range (Dx (K := K) 2 ^ k.val))) = ![6, 3, 1, 0] ∧
    (∀ (s : ℕ) (m : Fin s → ℕ) (v : Fin s → V K 2), (∀ i, 0 < m i) → IsChains (Dx 2) m v →
      s = 3 ∧ ∀ l, (∑ i, if l + 1 = m i then 1 else 0) = if l + 1 ≤ 3 then 1 else 0) ∧
    (de (X 0 * X 1 : MvPolynomial (Fin 2) K) = X 0 + X 1 ∧
      de (X 0 : MvPolynomial (Fin 2) K) = 1 ∧
      de (X 1 - X 0 : MvPolynomial (Fin 2) K) = 0) ∧
    (∀ n (f : V K n), ((P n f : V K n) : MvPolynomial (Fin 2) K) = shear f.1) ∧
    (∀ f : MvPolynomial (Fin 2) K,
      de (shear f) = shear (dx f)) ∧
    (∀ n, Ex (K := K) n = (P n).toLinearMap * Dx n * (P n).symm.toLinearMap) ∧
    (∀ n, IsChains (Ex (K := K) n) (len n) fun k => P n (first n k)) := by
  refine ⟨dimension, fun n k j => ⟨Dx_pow n k j, fun h => ?_⟩, fun n => ⟨⟨Dx_end n, chains n⟩, ?_⟩,
    onto, ?_, ?_, ⟨?_, ?_, ?_⟩, P_apply, chain_rule, fun n => ?_, fun n => ⟨fun k => ?_, ?_⟩⟩
  · exact_mod_cast (Nat.descFactorial_pos.mpr h).ne'
  · intro l h1 h2
    refine ⟨⟨n + 1 - l, by omega⟩, by simp only [len]; omega, fun k hk => Fin.ext ?_⟩
    simp only [len] at hk ⊢
    omega
  · funext k
    rw [ranks]
    fin_cases k <;> simp [Fin.sum_univ_three, len]
  · rintro s m v pos ⟨hv, b, hb⟩
    have r (k : ℕ) := (Chains.lengths _ m v hv b hb k)
    simp only [ranks, Fin.sum_univ_three, len] at r
    constructor
    · have := (r 0).1
      simpa [Arche.Lessons.Operator.Chains.count, Nat.one_le_iff_ne_zero, (pos _).ne'] using this
    · intro l
      rw [(r l).2]
      rcases l with _ | _ | _ | l <;> simp
  · simp [de, dx, dy, Derivation.leibniz, pderiv_X, add_comm]
  · simp [de, dx, dy, pderiv_X]
  · simp [de, dx, dy, pderiv_X]
  · refine LinearMap.ext fun f => ?_
    obtain ⟨g, rfl⟩ := (P n).surjective f
    change _ = P n (Dx n ((P n).symm (P n g)))
    rw [E_P, LinearEquiv.symm_apply_apply]
  · rw [E_P_pow, Dx_end, map_zero]
  · obtain ⟨b, hb⟩ := chains (K := K) n
    exact ⟨b.map (P n), fun k j => by rw [Basis.map_apply, hb, E_P_pow]⟩

end Partial

end Arche.Lessons.Next.LinCanonical.Derivatives
