import Arche.Lessons.Approximate.Pentagon
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# An eigenvalue limits every cut

The matrix of a graph with weights, its quadratic form, and the bound `nλ/4` for the largest cut
and for the best unit vectors, with the pentagon and the complete graphs as examples.
-/

noncomputable section
open scoped RealInnerProductSpace Classical Matrix
namespace Arche.Lessons.Next.N13NearlyBest.CutEigenvalue

open Finset Approximate.GoemansWilliamson

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)

/-- The matrix `L`: the sum of the weights at `x` in the place `(x, x)`, and `-w` for an edge. -/
def L : Matrix V V ℝ := fun x y =>
  if x = y then ∑ e ∈ G.edgeFinset.filter (x ∈ ·), w e else if G.Adj x y then -w s(x, y) else 0

/-- `λ` is the largest eigenvalue. -/
def IsLargest (A : Matrix V V ℝ) (l : ℝ) : Prop :=
  IsGreatest {μ | ∃ c : V → ℝ, c ≠ 0 ∧ A *ᵥ c = μ • c} l

/-- `(c_x - c_y)²`. -/
def sq (c : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => (c x - c y) ^ 2, fun x y => by ring⟩

variable {G w}

lemma L_symm : (L G w).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, star_trivial, L]
  by_cases h : x = y
  · rw [h]
  · simp [h, Ne.symm h, G.adj_comm, Sym2.eq_swap]

/-- The sum over the edges at `x`, as a sum over the other ends. -/
lemma sum_at (x : V) (f : Sym2 V → ℝ) : ∑ e ∈ G.edgeFinset.filter (x ∈ ·), f e =
    ∑ y, if G.Adj x y then f s(x, y) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun y _ => s(x, y)) (fun y hy => ?_) (fun y _ z _ e => ?_) (fun e he => ?_)
    fun _ _ => rfl
  · simpa using hy
  · exact Sym2.congr_right.mp e
  · rw [mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨y, rfl⟩ := he.2
    exact ⟨y, by simpa using he.1, rfl⟩

lemma mulVec_L (c : V → ℝ) (x : V) :
    (L G w *ᵥ c) x = ∑ y, if G.Adj x y then w s(x, y) * (c x - c y) else 0 := by
  have e (y : V) : L G w x y * c y = (if x = y then (∑ z, if G.Adj x z then w s(x, z) else 0) * c x
      else 0) + if G.Adj x y then -(w s(x, y) * c y) else 0 := by
    by_cases h : x = y
    · subst h; simp [L, sum_at]
    · by_cases h' : G.Adj x y <;> simp [L, h, h']
  rw [Matrix.mulVec, dotProduct, sum_congr rfl fun y _ => e y, sum_add_distrib, sum_ite_eq,
    ite_eq_left (mem_univ x), sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- Step 1: the quadratic form is a sum over the edges. -/
lemma form (c : V → ℝ) : c ⬝ᵥ (L G w *ᵥ c) = ∑ e ∈ G.edgeFinset, w e * sq c e := by
  -- count each edge from both ends
  have twice (f : Sym2 V → ℝ) :
      ∑ x, ∑ y, (if G.Adj x y then f s(x, y) else 0) = 2 * ∑ e ∈ G.edgeFinset, f e := by
    simp only [← sum_at, sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e he => ?_
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ne : a ≠ b := (SimpleGraph.mem_edgeFinset.mp he).ne
      have : (univ.filter fun x => x ∈ s(a, b)) = {a, b} := by ext x; simp
      rw [← sum_filter, this, sum_pair ne]; ring
  have h1 : c ⬝ᵥ (L G w *ᵥ c) =
      ∑ x, ∑ y, if G.Adj x y then w s(x, y) * (c x * (c x - c y)) else 0 := by
    simp only [dotProduct, mulVec_L, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have h2 : c ⬝ᵥ (L G w *ᵥ c) =
      ∑ x, ∑ y, if G.Adj x y then w s(x, y) * (c y * (c y - c x)) else 0 := by
    rw [h1, sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm y x, Sym2.eq_swap (a := y)]
  have h3 := twice fun e => w e * sq c e
  have h4 : c ⬝ᵥ (L G w *ᵥ c) + c ⬝ᵥ (L G w *ᵥ c) =
      ∑ x, ∑ y, if G.Adj x y then w s(x, y) * sq c s(x, y) else 0 := by
    nth_rewrite 1 [h1]
    rw [h2, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [sq, Sym2.lift_mk]
    split_ifs <;> ring
  linarith

/-- Step 1: a symmetric form is bounded by the largest eigenvalue, by an orthonormal basis of
eigenvectors. -/
lemma form_le {A : Matrix V V ℝ} (hA : A.IsHermitian) {l : ℝ} (hl : IsLargest A l) (c : V → ℝ) :
    c ⬝ᵥ (A *ᵥ c) ≤ l * ∑ x, c x ^ 2 := by
  let b := hA.eigenvectorBasis
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 c
  have ev (i : V) : hA.eigenvalues i ≤ l := by
    refine hl.2 ⟨b i, fun h => ?_, hA.mulVec_eigenvectorBasis i⟩
    exact b.orthonormal.ne_zero i (by ext x; exact congrFun h x)
  have in1 (x y : EuclideanSpace ℝ V) : ⟪x, y⟫ = (x : V → ℝ) ⬝ᵥ (y : V → ℝ) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  -- the coordinates of `A c` in this basis
  have co (i : V) : ⟪b i, WithLp.toLp 2 (A *ᵥ c)⟫ = hA.eigenvalues i * ⟪b i, u⟫ := by
    rw [in1, in1]
    change (b i : V → ℝ) ⬝ᵥ (A *ᵥ c) = _ * ((b i : V → ℝ) ⬝ᵥ c)
    have s : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, s,
      show A *ᵥ (b i : V → ℝ) = _ from hA.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
  have h1 : c ⬝ᵥ (A *ᵥ c) = ∑ i, hA.eigenvalues i * ⟪b i, u⟫ ^ 2 := by
    rw [show c ⬝ᵥ (A *ᵥ c) = ⟪u, WithLp.toLp 2 (A *ᵥ c)⟫ from (in1 u (WithLp.toLp 2 (A *ᵥ c))).symm,
      ← b.sum_inner_mul_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [co, real_inner_comm]; ring
  have h2 : ∑ x, c x ^ 2 = ∑ i, ⟪b i, u⟫ ^ 2 := by
    have : ∑ x, c x ^ 2 = ⟪u, u⟫ := by
      rw [in1]; simp [dotProduct, u, pow_two]
    rw [this, ← b.sum_inner_mul_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]; ring
  rw [h1, h2, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ev i) (sq_nonneg _)

/-- There is a largest eigenvalue. -/
lemma exists_largest [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∃ l, IsLargest A l := by
  let S : Set ℝ := {μ | ∃ c : V → ℝ, c ≠ 0 ∧ A *ᵥ c = μ • c}
  have fin : S.Finite := by
    refine (Module.End.finite_hasEigenvalue (Matrix.toLin' A)).subset ?_
    rintro μ ⟨c, hc, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using h), hc⟩)
  have ne : S.Nonempty := by
    let i : V := Classical.arbitrary V
    refine ⟨hA.eigenvalues i, hA.eigenvectorBasis i, fun h => ?_, hA.mulVec_eigenvectorBasis i⟩
    exact hA.eigenvectorBasis.orthonormal.ne_zero i (by ext x; exact congrFun h x)
  exact ⟨_, fin.isCompact.isGreatest_sSup ne⟩

omit [Fintype V] in
/-- `(1 - ⟨v_x, v_y⟩)/2 = |v_x - v_y|²/4`, coordinate by coordinate. -/
lemma term_eq {ι : Type*} [Fintype ι] {v : V → EuclideanSpace ℝ ι} (hv : ∀ x, ‖v x‖ = 1)
    (e : Sym2 V) : term v e = 1 / 4 * ∑ i, sq (fun x => v x i) e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h : ‖v x - v y‖ ^ 2 = 2 - 2 * ⟪v x, v y⟫ := by
      rw [norm_sub_sq_real, hv, hv]; ring
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [term, sq, Sym2.lift_mk]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at h
    rw [h]; ring

/-- Step 2, for unit vectors in any `ℝ^ι`. -/
lemma W_le {l : ℝ} (hl : IsLargest (L G w) l) {ι : Type*} [Fintype ι]
    {v : V → EuclideanSpace ℝ ι} (hv : ∀ x, ‖v x‖ = 1) : W G w v ≤ Fintype.card V * l / 4 := by
  have h1 : W G w v = 1 / 4 * ∑ i, ∑ e ∈ G.edgeFinset, w e * sq (fun x => v x i) e := by
    rw [W, sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [term_eq hv, mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, ∑ x, v x i ^ 2 = Fintype.card V := by
    rw [sum_comm]
    have (x : V) : ∑ i, v x i ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq (v x)
      rw [hv] at this
      simpa using this.symm
    simp [this]
  calc W G w v = 1 / 4 * ∑ i, (fun x => v x i) ⬝ᵥ (L G w *ᵥ fun x => v x i) := by
        rw [h1]; simp only [form]
    _ ≤ 1 / 4 * ∑ i, l * ∑ x, v x i ^ 2 := by
        gcongr with i; exact form_le L_symm hl _
    _ = _ := by rw [← mul_sum, h2]; ring

lemma sigma_le {l σ : ℝ} (hl : IsLargest (L G w) l) (hσ : IsSigma G w σ) :
    σ ≤ Fintype.card V * l / 4 := by
  obtain ⟨v, hv, rfl⟩ := hσ.1
  exact W_le hl hv

/-! ### Step 3: the pentagon -/

section
open Real Approximate

lemma mulVec_pentagon (c : Fin 5 → ℝ) (x : Fin 5) :
    (L Pentagon.G Pentagon.one *ᵥ c) x = 2 * c x - c (x + 1) - c (x - 1) := by
  rw [mulVec_L]
  have adj : ∀ x y : Fin 5, Pentagon.G.Adj x y ↔ y = x + 1 ∨ y = x - 1 := by decide
  have ne : ∀ x : Fin 5, x + 1 ≠ x - 1 := by decide
  refine (sum_congr rfl fun y _ => (?_ : _ =
    if y ∈ ({x + 1, x - 1} : Finset (Fin 5)) then c x - c y else 0)).trans ?_
  · simp [adj, Pentagon.one]
  · rw [sum_ite_mem, univ_inter, sum_pair (ne x)]; ring

/-- The number `ζ^k` with `ζ = e^(2πi/5)`. -/
def z (k : Fin 5) : ℂ := Complex.exp (2 * π * Complex.I / 5) ^ (k : ℕ)

lemma prim : IsPrimitiveRoot (Complex.exp (2 * π * Complex.I / 5)) 5 := by
  exact_mod_cast Complex.isPrimitiveRoot_exp 5 (by norm_num)

lemma z_pow (k : Fin 5) : z k ^ 5 = 1 := by
  rw [z, ← pow_mul, mul_comm (k : ℕ), pow_mul, prim.pow_eq_one, one_pow]

lemma z_re (k : Fin 5) : z k + z k ^ 4 = 2 * cos (2 * π * (k : ℕ) / 5) := by
  have h : z k = Complex.exp ((2 * π * (k : ℕ) / 5 : ℝ) * Complex.I) := by
    rw [z, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have h4 : z k ^ 4 = Complex.exp (-(2 * π * (k : ℕ) / 5 : ℝ) * Complex.I) := by
    have : z k ≠ 0 := by rw [h]; exact Complex.exp_ne_zero _
    have e : z k ^ 4 = (z k)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ]; exact z_pow k
    rw [e, h, ← Complex.exp_neg]; congr 1; ring
  rw [h4, h, Complex.ofReal_cos, Complex.two_cos]

/-- The eigenvalues are `2 - 2 cos (2πk/5)`: the five vectors `(1, ζ, …, ζ⁴)` form a basis. -/
lemma pentagon_eigenvalue {c : Fin 5 → ℝ} (hc : c ≠ 0) {μ : ℝ}
    (h : L Pentagon.G Pentagon.one *ᵥ c = μ • c) :
    ∃ k : Fin 5, μ = 2 - 2 * cos (2 * π * (k : ℕ) / 5) := by
  -- some of these vectors is not orthogonal to `c`
  obtain ⟨k, hk⟩ : ∃ k, ∑ x : Fin 5, z k ^ (x : ℕ) * (c x : ℂ) ≠ 0 := by
    by_contra no
    push Not at no
    have inj : Function.Injective z := fun i j e => Fin.ext (prim.pow_inj i.2 j.2 e)
    have det : (Matrix.vandermonde z).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr inj
    have zero := Matrix.eq_zero_of_mulVec_eq_zero det (v := fun x => (c x : ℂ)) (by
      funext k; exact no k)
    exact hc (funext fun x => Complex.ofReal_eq_zero.mp (congrFun zero x))
  refine ⟨k, ?_⟩
  have row (x : Fin 5) : (2 * c x - c (x + 1) - c (x - 1) : ℂ) = μ * c x := by
    have := congrFun h x
    rw [mulVec_pentagon] at this
    exact_mod_cast this
  have e : (μ : ℂ) * ∑ x : Fin 5, z k ^ (x : ℕ) * (c x : ℂ) =
      (2 - (z k + z k ^ 4)) * ∑ x : Fin 5, z k ^ (x : ℕ) * (c x : ℂ) := by
    have r0 := row 0
    have r1 := row 1
    have r2 := row 2
    have r3 := row 3
    have r4 := row 4
    have p := z_pow k
    simp only [show (0 : Fin 5) + 1 = 1 from rfl, show (0 : Fin 5) - 1 = 4 from rfl,
      show (1 : Fin 5) + 1 = 2 from rfl, show (1 : Fin 5) - 1 = 0 from rfl,
      show (2 : Fin 5) + 1 = 3 from rfl, show (2 : Fin 5) - 1 = 1 from rfl,
      show (3 : Fin 5) + 1 = 4 from rfl, show (3 : Fin 5) - 1 = 2 from rfl,
      show (4 : Fin 5) + 1 = 0 from rfl, show (4 : Fin 5) - 1 = 3 from rfl] at r0 r1 r2 r3 r4
    rw [Fin.sum_univ_five]
    simp only [show ((0 : Fin 5) : ℕ) = 0 from rfl, show ((1 : Fin 5) : ℕ) = 1 from rfl,
      show ((2 : Fin 5) : ℕ) = 2 from rfl, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show ((4 : Fin 5) : ℕ) = 4 from rfl]
    linear_combination (-1 : ℂ) * r0 - z k * r1 - z k ^ 2 * r2 - z k ^ 3 * r3 - z k ^ 4 * r4 +
      ((c 4 : ℂ) + c 1 + c 2 * z k + c 3 * z k ^ 2 + c 4 * z k ^ 3) * p
  have := mul_right_cancel₀ hk e
  rw [z_re] at this
  exact_mod_cast this

lemma cos_ge (k : Fin 5) : -cos (π / 5) ≤ cos (2 * π * (k : ℕ) / 5) := by
  have p := pi_pos
  have pos : 0 ≤ cos (π / 5) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h1 : 0 ≤ cos (2 * π / 5) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  fin_cases k
  · rw [show 2 * π * ((0 : ℕ) : ℝ) / 5 = 0 by simp, cos_zero]; linarith
  · rw [show 2 * π * ((1 : ℕ) : ℝ) / 5 = 2 * π / 5 by simp]; linarith
  · simp only [Nat.cast_ofNat]
    rw [show 2 * π * 2 / 5 = π - π / 5 by ring, cos_pi_sub]
  · simp only [Nat.cast_ofNat]
    rw [show 2 * π * 3 / 5 = π / 5 + π by ring, cos_add_pi]
  · simp only [Nat.cast_ofNat]
    rw [show 2 * π * 4 / 5 = 2 * π - 2 * π / 5 by ring, cos_two_pi_sub]; linarith

/-- The largest eigenvalue for the pentagon, with the real part of an eigenvector. -/
lemma pentagon_largest : IsLargest (L Pentagon.G Pentagon.one) ((5 + √5) / 2) := by
  have val : 2 + 2 * cos (π / 5) = (5 + √5) / 2 := by rw [cos_pi_div_five]; ring
  constructor
  · refine ⟨fun x => cos (4 * π / 5 * (x : ℕ)), fun h => by simpa using congrFun h 0, ?_⟩
    funext x
    rw [mulVec_pentagon, Pi.smul_apply, smul_eq_mul, ← val]
    have c1 : cos (4 * π / 5) = -cos (π / 5) := by
      rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub]
    -- the values at the places modulo 5
    have per (m n : ℕ) (h : m = n + 5) : cos (4 * π / 5 * m) = cos (4 * π / 5 * n) := by
      rw [h, show 4 * π / 5 * ((n + 5 : ℕ) : ℝ) = 4 * π / 5 * n + (2 : ℕ) * (2 * π) by
        push_cast; ring, cos_add_nat_mul_two_pi]
    have add (m : ℕ) : cos (4 * π / 5 * (m + 2 : ℕ)) + cos (4 * π / 5 * m) =
        -(2 * cos (π / 5)) * cos (4 * π / 5 * (m + 1 : ℕ)) := by
      have a := cos_add (4 * π / 5 * (m + 1 : ℕ)) (4 * π / 5)
      have b := cos_sub (4 * π / 5 * (m + 1 : ℕ)) (4 * π / 5)
      rw [c1] at a b
      rw [show 4 * π / 5 * ((m + 2 : ℕ) : ℝ) = 4 * π / 5 * (m + 1 : ℕ) + 4 * π / 5 by
          push_cast; ring,
        show 4 * π / 5 * (m : ℝ) = 4 * π / 5 * (m + 1 : ℕ) - 4 * π / 5 by push_cast; ring, a, b]
      ring
    have p0 := per 5 0 rfl
    have p1 := per 6 1 rfl
    have a0 := add 0
    have a1 := add 1
    have a2 := add 2
    have a3 := add 3
    have a4 := add 4
    simp only [Nat.reduceAdd] at a0 a1 a2 a3 a4
    fin_cases x
    · change 2 * cos (4 * π / 5 * (0 : ℕ)) - cos (4 * π / 5 * (1 : ℕ)) -
        cos (4 * π / 5 * (4 : ℕ)) = (2 + 2 * cos (π / 5)) * cos (4 * π / 5 * (0 : ℕ))
      rw [p1, p0] at a4; linarith
    · change 2 * cos (4 * π / 5 * (1 : ℕ)) - cos (4 * π / 5 * (2 : ℕ)) -
        cos (4 * π / 5 * (0 : ℕ)) = (2 + 2 * cos (π / 5)) * cos (4 * π / 5 * (1 : ℕ))
      linarith
    · change 2 * cos (4 * π / 5 * (2 : ℕ)) - cos (4 * π / 5 * (3 : ℕ)) -
        cos (4 * π / 5 * (1 : ℕ)) = (2 + 2 * cos (π / 5)) * cos (4 * π / 5 * (2 : ℕ))
      linarith
    · change 2 * cos (4 * π / 5 * (3 : ℕ)) - cos (4 * π / 5 * (4 : ℕ)) -
        cos (4 * π / 5 * (2 : ℕ)) = (2 + 2 * cos (π / 5)) * cos (4 * π / 5 * (3 : ℕ))
      linarith
    · change 2 * cos (4 * π / 5 * (4 : ℕ)) - cos (4 * π / 5 * (0 : ℕ)) -
        cos (4 * π / 5 * (3 : ℕ)) = (2 + 2 * cos (π / 5)) * cos (4 * π / 5 * (4 : ℕ))
      rw [p0] at a3; linarith
  · rintro μ ⟨c, hc, h⟩
    obtain ⟨k, rfl⟩ := pentagon_eigenvalue hc h
    have := cos_ge k
    linarith

lemma pentagon_sigma : IsSigma Pentagon.G Pentagon.one ((25 + 5 * √5) / 8) := by
  constructor
  · -- five unit vectors in a plane, with three coordinates `0`
    have key : ∀ n, n = 5 → ∃ u : Fin 5 → EuclideanSpace ℝ (Fin n),
        (∀ x, ‖u x‖ = 1) ∧ W Pentagon.G Pentagon.one u = (25 + 5 * √5) / 8 := by
      rintro _ rfl; exact ⟨Pentagon.v, Pentagon.norm_v, Pentagon.value'⟩
    exact key _ (Fintype.card_fin 5)
  · rintro _ ⟨v, hv, rfl⟩
    refine (W_le pentagon_largest hv).trans_eq ?_
    rw [Fintype.card_fin]; push_cast; ring
end

/-! ### Step 4: all pairs are joined -/

lemma mulVec_complete (c : V → ℝ) (x : V) :
    (L (⊤ : SimpleGraph V) (fun _ => 1) *ᵥ c) x = Fintype.card V * c x - ∑ y, c y := by
  rw [mulVec_L, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · simp [h]
  · simp [h]

lemma complete_largest (hn : 2 ≤ Fintype.card V) :
    IsLargest (L (⊤ : SimpleGraph V) fun _ => 1) (Fintype.card V) := by
  constructor
  · -- a vector with the sum `0`
    obtain ⟨a, b, ne⟩ := Fintype.one_lt_card_iff.mp hn
    refine ⟨Pi.single a 1 - Pi.single b 1, fun h => ?_, ?_⟩
    · simpa [ne] using congrFun h a
    · funext x
      rw [mulVec_complete]; simp
  · rintro μ ⟨c, hc, h⟩
    have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
    have row (x : V) : Fintype.card V * c x - ∑ y, c y = μ * c x := by
      rw [← mulVec_complete, h]; rfl
    by_cases s : ∑ y, c y = 0
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp hc
      have := row x
      rw [s, sub_zero] at this
      exact (mul_right_cancel₀ hx this).symm.le
    · -- the sum of all rows
      have := sum_congr rfl fun x (_ : x ∈ univ) => row x
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sub_self] at this
      rcases mul_eq_zero.mp this.symm with h0 | h0
      · rw [h0]; exact n0.le
      · exact absurd h0 s

/-- The number of the separated edges is `|A| · (n - |A|)`. -/
lemma complete_cut (A : Finset V) :
    cutWeight (⊤ : SimpleGraph V) (fun _ => 1) (A : Set V) = #A * #Aᶜ := by
  rw [cutWeight, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_mul, ← card_product]
  congr 1
  symm
  refine card_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp q hq e => ?_) fun e he => ?_
  · obtain ⟨h1, h2⟩ := mem_product.mp hp
    rw [mem_compl] at h2
    simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
      separated_mk, mem_coe, h1, h2]
    exact ⟨fun e => h2 (e ▸ h1), by simp⟩
  · obtain ⟨h1, h2⟩ := mem_product.mp hp
    obtain ⟨h3, h4⟩ := mem_product.mp hq
    rw [mem_compl] at h2 h4
    rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext e1 e2
    · exact absurd (e1 ▸ h1) h4
  · induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_filter, separated_mk, mem_coe] at he
      by_cases hx : x ∈ A
      · have hy : y ∉ A := fun hy => he.2 (by simp [hx, hy])
        exact ⟨(x, y), mem_product.mpr ⟨hx, mem_compl.mpr hy⟩, rfl⟩
      · have hy : y ∈ A := by by_contra hy; exact he.2 (by simp [hx, hy])
        exact ⟨(y, x), mem_product.mpr ⟨hy, mem_compl.mpr hx⟩, Sym2.eq_swap⟩

/-- comb.approx.cut-eigenvalue.proof. The bound for all weights `≥ 0`; the two numbers and the
largest eigenvalue exist. (a) The pentagon. (b) All pairs joined with the weight `1`. -/
theorem cut_eigenvalue :
    (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (w : Sym2 V → ℝ),
      (∀ e ∈ G.edgeSet, 0 ≤ w e) → ∃ mc σ l, IsMc G w mc ∧ IsSigma G w σ ∧ IsLargest (L G w) l ∧
        mc ≤ σ ∧ σ ≤ Fintype.card V * l / 4) ∧
    (IsLargest (L Approximate.Pentagon.G Approximate.Pentagon.one) ((5 + √5) / 2) ∧
      IsSigma Approximate.Pentagon.G Approximate.Pentagon.one ((25 + 5 * √5) / 8) ∧
      (25 + 5 * √5) / 8 = 5 * ((5 + √5) / 2) / 4 ∧ |(25 + 5 * √5) / 8 - 4.52| < 0.005) ∧
    (∀ (V : Type) [Fintype V], 2 ≤ Fintype.card V →
      IsLargest (L (⊤ : SimpleGraph V) fun _ => 1) (Fintype.card V) ∧
      #(⊤ : SimpleGraph V).edgeFinset = Fintype.card V * (Fintype.card V - 1) / 2 ∧
      (∀ A : Set V, cutWeight ⊤ (fun _ => 1) A ≤ (Fintype.card V : ℝ) ^ 2 / 4) ∧
      (Even (Fintype.card V) → ∃ A : Finset V, 2 * #A = Fintype.card V ∧
        cutWeight ⊤ (fun _ => 1) (A : Set V) = (Fintype.card V : ℝ) ^ 2 / 4)) := by
  refine ⟨fun V _ _ G w _ => ?_, ⟨pentagon_largest, pentagon_sigma, by ring, ?_⟩,
    fun V _ hn => ⟨complete_largest hn, ?_, fun A => ?_, fun ev => ?_⟩⟩
  · obtain ⟨mc, hm⟩ := exists_mc (G := G) (w := w)
    obtain ⟨σ, hs⟩ := exists_sigma (G := G) (w := w)
    obtain ⟨l, hl⟩ := exists_largest (L_symm (G := G) (w := w))
    exact ⟨mc, σ, l, hm, hs, hl, mc_le_sigma hm hs, sigma_le hl hs⟩
  · have r1 : 2.236 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have r2 : √5 < 2.237 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]; norm_num at r1 r2 ⊢; constructor <;> linarith
  · rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨e, he⟩ := exists_unit V
    rw [← cut_vectors (w := fun _ => 1) he A]
    refine (W_le (complete_largest hn) fun x => ?_).trans_eq (by ring)
    split_ifs <;> simp [he]
  · obtain ⟨m, hm⟩ := ev
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := m)
      (by rw [card_univ]; omega)
    refine ⟨A, by omega, ?_⟩
    rw [complete_cut, card_compl, hA, hm]
    push_cast [Nat.add_sub_cancel]; ring

end Arche.Lessons.Next.N13NearlyBest.CutEigenvalue
