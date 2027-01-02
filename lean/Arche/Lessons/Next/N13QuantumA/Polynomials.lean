import Arche.Lessons.Next.N13QuantumA.Methods
import Arche.Lessons.LowerBounds.Query
import Mathlib.Algebra.MvPolynomial.Degrees

/-! ana.quantum.polynomials.proof: few questions, low degree. A function on the tables is given by a
polynomial of degree at most `k` without squares of variables if it is `∑_S c_S ∏_{i ∈ S} x_i` with
`c_S = 0` for `|S| > k`. For real coefficients this is `Query.OfDegree`. -/

open scoped InnerProductSpace
open Finset
open Arche.Lessons.LowerBounds.Query (Cube bit value OfDegree deg)
open Arche.Lessons.Next.N13QuantumA.Methods

noncomputable section
namespace Arche.Lessons.Next.N13QuantumA.Polynomials

variable {n T : ℕ} {A : Type} [Fintype A]

/-- The value of a polynomial with complex coefficients at a table. -/
def at' (p : MvPolynomial (Fin n) ℂ) (x : Cube n) : ℂ := MvPolynomial.eval (fun i => (bit (x i) : ℂ)) p

/-- `g` is given by `∑_S c_S ∏_{i ∈ S} x_i` with complex `c_S` that are 0 for `|S| > k`. -/
def COfDegree (k : ℕ) (g : Cube n → ℂ) : Prop :=
  ∃ c : Finset (Fin n) → ℂ, (∀ S, c S ≠ 0 → S.card ≤ k) ∧
    ∀ x, ∑ S, c S * ∏ i ∈ S, (bit (x i) : ℂ) = g x

theorem bit_pow (b : Bool) {k : ℕ} (hk : k ≠ 0) : (bit b : ℂ) ^ k = bit b := by
  cases b <;> simp [bit, hk]

/-- Replace powers `x_i^k` with `k ≥ 2` by `x_i`. -/
theorem reduce {k : ℕ} (p : MvPolynomial (Fin n) ℂ) (hp : p.totalDegree ≤ k) :
    COfDegree k (at' p) := by
  classical
  refine ⟨fun S => ∑ m ∈ p.support with m.support = S, p.coeff m, fun S hS => ?_, fun x => ?_⟩
  · obtain ⟨m, hm, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨hm', rfl⟩ := Finset.mem_filter.1 hm
    refine le_trans ?_ ((MvPolynomial.le_totalDegree hm').trans hp)
    rw [Finset.card_eq_sum_ones, Finsupp.sum]
    exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  · rw [at', MvPolynomial.eval_eq, ← Finset.sum_fiberwise (s := p.support) (g := fun m => m.support)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← (Finset.mem_filter.1 hm).2]
    congr 1
    exact Finset.prod_congr rfl fun i hi => (bit_pow _ (Finsupp.mem_support_iff.1 hi)).symm

/-- `(-1)^{x_i} = 1 - 2 x_i`, and 1 at the idle place, as a polynomial. -/
def factor : Option (Fin n) → MvPolynomial (Fin n) ℂ
  | none => 1
  | some i => 1 - MvPolynomial.C 2 * MvPolynomial.X i

theorem factor_at (p : Option (Fin n)) (x : Cube n) : at' (factor p) x = sign x p := by
  cases p with
  | none => simp [factor, at', sign]
  | some i => cases h : x i <;> simp [factor, at', sign, bit, h]; norm_num

theorem factor_degree (p : Option (Fin n)) : (factor p).totalDegree ≤ 1 := by
  cases p with
  | none => simp [factor]
  | some i =>
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- An operator replaces the coordinates by linear combinations of them with fixed coefficients. -/
theorem coord {ι : Type} [Fintype ι] [DecidableEq ι] (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ ι) (p : ι) :
    L v p = ∑ q, L (EuclideanSpace.single q 1) p * v q := by
  have h : v = ∑ q, v q • (EuclideanSpace.single q 1 : EuclideanSpace ℂ ι) := by
    ext p; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp [map_sum, mul_comm]

/-- Such a combination does not raise the degree. -/
theorem combine {ι : Type} [Fintype ι] {k : ℕ} (a : ι → ℂ) (p : ι → MvPolynomial (Fin n) ℂ)
    (hp : ∀ q, (p q).totalDegree ≤ k) :
    (∑ q, MvPolynomial.C (a q) * p q).totalDegree ≤ k ∧
    ∀ x, at' (∑ q, MvPolynomial.C (a q) * p q) x = ∑ q, a q * at' (p q) x := by
  refine ⟨MvPolynomial.totalDegree_finsetSum_le fun q _ => ?_, fun x => by simp [at']⟩
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hp q)

/-- Step 1. After `t` questions the coordinates are polynomials of degree at most `t`. -/
theorem step1 (M : Method n T A) (t : ℕ) :
    ∃ P : Option (Fin n) × M.J → MvPolynomial (Fin n) ℂ,
      (∀ q, (P q).totalDegree ≤ t) ∧ ∀ x q, at' (P q) x = M.state x t q := by
  classical
  induction t with
  | zero =>
    exact ⟨fun q => MvPolynomial.C (M.U 0 M.φ q), fun q => by simp, fun x q => by
      simp [at', Method.state]⟩
  | succ t ih =>
    obtain ⟨P, hP, h⟩ := ih
    -- the question
    have hQ (q : Option (Fin n) × M.J) : (factor q.1 * P q).totalDegree ≤ t + 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by have := factor_degree q.1; have := hP q; omega)
    -- the operator that follows
    let u (p q : Option (Fin n) × M.J) : ℂ := M.U (t + 1) (EuclideanSpace.single q 1) p
    refine ⟨fun p => ∑ q, MvPolynomial.C (u p q) * (factor q.1 * P q),
      fun p => (combine (u p) _ hQ).1, fun x p => ?_⟩
    rw [(combine (u p) _ hQ).2, Method.state]
    refine Eq.trans ?_ (coord (M.U (t + 1)).toLinearEquiv.toLinearMap _ p).symm
    refine Finset.sum_congr rfl fun q _ => ?_
    have : at' (factor q.1 * P q) x = sign x q.1 * M.state x t q := by
      rw [← h, ← factor_at]; simp [at']
    rw [this, ask_apply]
    rfl

/-- A polynomial without squares whose values are real has real coefficients, since it and its
conjugate give the same function. -/
theorem real_coeff {k : ℕ} {g : Cube n → ℝ} (h : COfDegree k fun x => (g x : ℂ)) : OfDegree k g := by
  obtain ⟨c, hc, hv⟩ := h
  -- the conjugate polynomial minus the polynomial is `-2i` times the one with the coefficients `im c_S`
  have e (x : Cube n) (S : Finset (Fin n)) :
      ∏ i ∈ S, (bit (x i) : ℂ) = ((∏ i ∈ S, bit (x i) : ℝ) : ℂ) := by push_cast; rfl
  have him : (fun S => (c S).im) = 0 := by
    refine Arche.Lessons.LowerBounds.Query.unique_zero _ fun x => ?_
    have := congrArg Complex.im (hv x)
    simpa only [e, Complex.im_sum, Complex.im_mul_ofReal, Complex.ofReal_im, value] using this
  have hre (S : Finset (Fin n)) : c S = ((c S).re : ℂ) :=
    Complex.ext rfl (by simpa using congrFun him S)
  refine ⟨fun S => (c S).re, fun S hS => hc S fun h0 => hS (by simp [h0]), fun x => ?_⟩
  have := congrArg Complex.re (hv x)
  simpa only [e, Complex.re_sum, Complex.re_mul_ofReal, Complex.ofReal_re, value] using this

/-- The conjugate polynomial. -/
theorem conj_at (p : MvPolynomial (Fin n) ℂ) (x : Cube n) :
    at' (p.map (starRingEnd ℂ)) x = starRingEnd ℂ (at' p x) := by
  rw [at', at', MvPolynomial.eval_map, ← MvPolynomial.eval₂_id, MvPolynomial.hom_eval₂]
  simp

/-- Step 2. Part (b). -/
theorem step2 (M : Method n T A) (a : A) : OfDegree (2 * T) fun x => M.prob x a := by
  classical
  obtain ⟨P, hP, h⟩ := step1 M T
  let m (p q : Option (Fin n) × M.J) : ℂ := M.E a (EuclideanSpace.single q 1) p
  let F := ∑ r : (Option (Fin n) × M.J) × (Option (Fin n) × M.J),
    MvPolynomial.C (m r.1 r.2) * ((P r.1).map (starRingEnd ℂ) * P r.2)
  have hd (r : (Option (Fin n) × M.J) × (Option (Fin n) × M.J)) :
      ((P r.1).map (starRingEnd ℂ) * P r.2).totalDegree ≤ 2 * T := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : ((P r.1).map (starRingEnd ℂ)).totalDegree ≤ (P r.1).totalDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    have := hP r.1; have := hP r.2; omega
  have hF := combine (fun r => m r.1 r.2) _ hd
  have hv (x : Cube n) : at' F x = (M.prob x a : ℂ) := by
    rw [hF.2, M.prob_coe, PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coord (M.E a)]
    simp only [RCLike.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have : at' ((P p).map (starRingEnd ℂ) * P q) x =
        starRingEnd ℂ (M.state x T p) * M.state x T q := by
      rw [← h, ← h, ← conj_at]; simp [at']
    rw [this]
    simp only [m, Method.final]
    ring
  refine real_coeff ?_
  have := reduce F hF.1
  rwa [show at' F = fun x => (M.prob x a : ℂ) from funext hv] at this

/-- Step 3. Part (c). -/
theorem step3 (M : Method n T Bool) (f : Cube n → Bool) (h : M.Always f) : deg f ≤ 2 * T := by
  refine Arche.Lessons.LowerBounds.Query.deg_le ?_
  have e : (fun x => bit (f x)) = fun x => M.prob x true := by
    funext x
    have h1 := h x
    have h2 := M.prob_sum x
    rw [Fintype.sum_bool] at h2
    cases hf : f x <;> rw [hf] at h1 <;> simp only [bit] <;> simp <;> linarith
  rw [e]
  exact step2 M true

/-- ana.quantum.polynomials.proof. In (a) the polynomial has already no squares of variables; `deg` is
the degree of logic.lower-bounds.query. -/
theorem polynomials :
    (∀ (M : Method n T A) (p : Option (Fin n) × M.J), COfDegree T fun x => M.final x p) ∧
    (∀ (M : Method n T A) (a : A), OfDegree (2 * T) fun x => M.prob x a) ∧
    ∀ (M : Method n T A) (bits : Bool ↪ A) (f : Cube n → Bool), M.AlwaysBit bits f →
      deg f ≤ 2 * T := by
  refine ⟨fun M p => ?_, step2, fun M _ f h => step3 _ f (Method.toBit_always h)⟩
  obtain ⟨P, hP, h⟩ := step1 M T
  have := reduce (P p) (hP p)
  rwa [show at' (P p) = fun x => M.final x p from funext fun x => h x p] at this

end Arche.Lessons.Next.N13QuantumA.Polynomials
