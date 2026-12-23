import Arche.Lessons.Varieties.ProjectiveNull
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Projections from projective space are closed: solvability of a system of forms is a condition
on the rank of a matrix for each degree. -/

namespace Arche.Lessons.Varieties.Complete

open MvPolynomial LinearAlgebra.Projectivization
open Arche.Lessons.Varieties.Shared Arche.Lessons.Varieties.SharedA
open Arche.Lessons.Varieties.ProjectiveNull

variable {K σ τ ι : Type*} [Field K]

/-- The polynomial `f(x, t)` in `x` for a fixed parameter `t`. -/
noncomputable def spec (t : τ → K) (f : MvPolynomial (σ ⊕ τ) K) : MvPolynomial σ K :=
  map (eval t) (sumAlgEquiv K σ τ f)

theorem spec_eq (t : τ → K) (f : MvPolynomial (σ ⊕ τ) K) :
    spec t f = aeval (Sum.elim X fun j => C (t j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [spec, sumAlgEquiv_C_inl, algebraMap_eq]
  | add p q hp hq => rw [map_add, ← hp, ← hq]; simp [spec]
  | mul_X p i hp =>
    rw [map_mul, ← hp]
    rcases i with i | i
    · simp [spec, sumAlgEquiv_X_inl]
    · simp [spec, sumAlgEquiv_X_inr]

theorem eval_spec (t : τ → K) (f : MvPolynomial (σ ⊕ τ) K) (x : σ → K) :
    eval x (spec t f) = eval (Sum.elim x t) f := by
  rw [spec_eq, ← aeval_eq_eval, ← aeval_eq_eval]
  refine (congrArg (fun h : MvPolynomial (σ ⊕ τ) K →ₐ[K] K => h f)
    (comp_aeval (Sum.elim X fun j => C (t j)) (aeval x))).trans ?_
  congr 2
  funext i
  rcases i with i | i <;> simp

theorem spec_form {t : τ → K} {f : MvPolynomial (σ ⊕ τ) K} {a : ℕ} (hf : FormX a f) :
    (spec t f).IsHomogeneous a := by
  rw [spec_eq, aeval_def, eval₂_eq]
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h1 := IsHomogeneous.prod e.support (fun i => (Sum.elim X (fun j => C (t j)) i :
    MvPolynomial σ K) ^ e i) (fun i => Sum.elim (fun _ => 1) (fun _ => 0) i * e i) fun i _ => by
      rcases i with i | i
      · simpa using (isHomogeneous_X K i).pow (e (Sum.inl i))
      · simpa using (isHomogeneous_C σ (t i)).pow (e (Sum.inr i))
  have h2 : ∑ i ∈ e.support, Sum.elim (fun _ => 1) (fun _ => 0) i * e i = a := by
    rw [← hf (mem_support_iff.1 he), Finsupp.weight_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [h2] at h1
  exact h1.C_mul _

/-! ### The matrix of `(g_i) ↦ ∑ g_i f_i(x, t)` in degree `d` -/

/-- The basis of `⨁ S_{d - d_i}` over the `i` with `d_i ≤ d`: an index `i` and a monomial. -/
abbrev Col (σ : Type*) (a : ι → ℕ) (d : ℕ) : Type _ := Σ i : {i // a i ≤ d}, Expo σ (d - a i.1)

/-- The matrix, with polynomials in `t` as entries. -/
noncomputable def mat (F : ι → MvPolynomial (σ ⊕ τ) K) (a : ι → ℕ) (d : ℕ) :
    Matrix (Expo σ d) (Col σ a d) (MvPolynomial τ K) :=
  .of fun α c => (monomial c.2.1 1 * sumAlgEquiv K σ τ (F c.1.1)).coeff α.1

theorem mat_eval (F : ι → MvPolynomial (σ ⊕ τ) K) (a : ι → ℕ) (d : ℕ) (t : τ → K) (α c) :
    ((mat F a d).map (eval t)) α c = (monomial c.2.1 1 * spec t (F c.1.1)).coeff α.1 := by
  rw [Matrix.map_apply, mat, Matrix.of_apply, ← coeff_map, map_mul, map_monomial, map_one]
  rfl

/-- The combination `∑ c_{i,β} x^β f_i(x, t)`. -/
noncomputable def comb [Finite σ] [Fintype ι] (F : ι → MvPolynomial (σ ⊕ τ) K) (a : ι → ℕ) (d : ℕ)
    (t : τ → K) (c : Col σ a d → K) : MvPolynomial σ K :=
  ∑ k, C (c k) * (monomial k.2.1 1 * spec t (F k.1.1))

theorem mulVec_eq [Finite σ] [Fintype ι] (F : ι → MvPolynomial (σ ⊕ τ) K) (a : ι → ℕ) (d : ℕ)
    (t : τ → K) (c : Col σ a d → K) (α : Expo σ d) :
    ((mat F a d).map (eval t)).mulVec c α = (comb F a d t c).coeff α.1 := by
  rw [comb, coeff_sum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [mat_eval, coeff_C_mul, mul_comm]

/-- The part of degree `d` of `h q`, where `q` is a form of degree `a`. -/
theorem coeff_mul_form {h q : MvPolynomial σ K} {a d : ℕ} (hq : q.IsHomogeneous a) (α : Expo σ d) :
    (h * q).coeff α.1 = if a ≤ d then (homogeneousComponent (d - a) h * q).coeff α.1 else 0 := by
  have h1 : (h * q).coeff α.1 = ∑ e ∈ Finset.range (h.totalDegree + 1),
      (homogeneousComponent e h * q).coeff α.1 := by
    conv_lhs => rw [← sum_homogeneousComponent h, Finset.sum_mul, coeff_sum]
  have h2 : ∀ e, e + a ≠ d → (homogeneousComponent e h * q).coeff α.1 = 0 := fun e he =>
    ((homogeneousComponent_isHomogeneous e h).mul hq).coeff_eq_zero (by rw [α.2]; exact he.symm)
  rw [h1]
  split_ifs with had
  · by_cases hr : d - a ∈ Finset.range (h.totalDegree + 1)
    · exact Finset.sum_eq_single_of_mem _ hr fun e _ he => h2 e (by omega)
    · rw [homogeneousComponent_eq_zero _ _ (by
        rw [Finset.mem_range] at hr; omega), zero_mul]
      change _ = (0 : K)
      refine Finset.sum_eq_zero fun e he => h2 e fun h => hr ?_
      rwa [← h, Nat.add_sub_cancel]
  · exact Finset.sum_eq_zero fun e _ => h2 e (by omega)

theorem component_sum [Finite σ] (e : ℕ) (h : MvPolynomial σ K) :
    homogeneousComponent e h = ∑ β : Expo σ e, C (h.coeff β.1) * monomial β.1 1 := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_sum]
  simp only [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  split_ifs with hm
  · rw [Finset.sum_eq_single_of_mem (⟨m, hm⟩ : Expo σ e) (Finset.mem_univ _)
      fun β _ hβ => ite_eq_right fun h => hβ (Subtype.ext h.symm)]
    simp
  · exact (Finset.sum_eq_zero fun β _ => ite_eq_right fun h => hm (by rw [h, β.2])).symm

/-- The matrix is surjective exactly if all forms of degree `d` are in the ideal `J_t`. -/
theorem surjective_iff [Finite σ] [Fintype ι] {F : ι → MvPolynomial (σ ⊕ τ) K} {a : ι → ℕ}
    (hF : ∀ i, FormX (a i) (F i)) (d : ℕ) (t : τ → K) :
    Function.Surjective ((mat F a d).map (eval t)).mulVec ↔
      ∀ g : MvPolynomial σ K, g.IsHomogeneous d →
        g ∈ Ideal.span (Set.range fun i => spec t (F i)) := by
  constructor
  · intro hs g hg
    obtain ⟨c, hc⟩ := hs fun α => g.coeff α.1
    have : g = comb F a d t c := by
      ext m
      by_cases hm : m.degree = d
      · rw [← mulVec_eq F a d t c ⟨m, hm⟩, hc]
      · rw [hg.coeff_eq_zero hm, IsHomogeneous.coeff_eq_zero (n := d) _ hm]
        refine IsHomogeneous.sum _ _ _ fun k _ => IsHomogeneous.C_mul ?_ _
        have := (isHomogeneous_monomial (1 : K) k.2.2).mul (spec_form (t := t) (hF k.1.1))
        rwa [Nat.sub_add_cancel k.1.2] at this
    rw [this, comb]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k.1.1, rfl⟩))
  · intro h v
    obtain ⟨g, hg, hv⟩ : ∃ g : MvPolynomial σ K, g.IsHomogeneous d ∧
        ∀ α : Expo σ d, g.coeff α.1 = v α := by
      classical
      refine ⟨∑ α : Expo σ d, monomial α.1 (v α), IsHomogeneous.sum _ _ _ fun α _ =>
        isHomogeneous_monomial _ α.2, fun α => ?_⟩
      rw [coeff_sum, Finset.sum_eq_single_of_mem α (Finset.mem_univ _) fun β _ hβ => ?_]
      · simp
      · rw [coeff_monomial, ite_eq_right fun h => hβ (Subtype.ext h.symm)]
    obtain ⟨h', hh⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h g hg)
    refine ⟨fun k => (h' k.1.1).coeff k.2.1, funext fun α => ?_⟩
    rw [mulVec_eq, ← hv, ← hh, coeff_sum, comb, Fintype.sum_sigma, coeff_sum]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => a i ≤ d)]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ a i ≤ d})) fun i _ => by
      rw [coeff_mul_form (spec_form (hF i.1)), ite_eq_right i.2], add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul_form (spec_form (hF i.1)), ite_eq_left i.2, component_sum, Finset.sum_mul]
    simp only [mul_assoc]

/-- A matrix over a field is surjective exactly if some minor of full size is not zero. -/
theorem surjective_iff_minor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n K) :
    Function.Surjective A.mulVec ↔ ∃ g : m → n, (A.submatrix id g).det ≠ 0 := by
  classical
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    choose B hB using fun j : m => h (Pi.single j 1)
    -- the unit matrix has columns that are combinations of the columns of `A`
    have h1 : (1 : Matrix m m K) = fun j => ∑ k, B j k • fun i => A i k := by
      funext j i
      have := congrFun (hB j) i
      rw [Matrix.mulVec, dotProduct] at this
      rw [Finset.sum_apply, Matrix.one_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm (B j _), this, Pi.single_apply, eq_comm]
    have h2 : (1 : Matrix m m K).det = 0 := by
      rw [h1]
      change Matrix.detRowAlternating.toMultilinearMap
        (fun j => ∑ k, B j k • fun i => A i k) = 0
      rw [MultilinearMap.map_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [MultilinearMap.map_smul_univ]
      have : (A.submatrix id r).transpose.det = 0 := by rw [Matrix.det_transpose, hcon r]
      exact (congrArg _ this).trans (smul_zero _)
    rw [Matrix.det_one] at h2
    exact one_ne_zero h2
  · rintro ⟨g, hg⟩ v
    have hu : IsUnit (A.submatrix id g).det := isUnit_iff_ne_zero.2 hg
    set w := (A.submatrix id g)⁻¹.mulVec v with hw
    have h1 : (A.submatrix id g).mulVec w = v := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    refine ⟨∑ j, w j • Pi.single (g j) 1, ?_⟩
    rw [← h1, Matrix.mulVec_sum]
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]

/-! ### Step 1: affine parameters -/

theorem projection_affine [IsAlgClosed K] [Finite σ] [Nonempty σ] [Finite τ]
    {Z : Set (ℙ K (σ → K) × (τ → K))} (hZ : MixClosed Z) : Closed (Prod.snd '' Z) := by
  classical
  obtain ⟨J, hJ, rfl⟩ := hZ
  -- finitely many of the equations suffice
  obtain ⟨J', hJ', hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset J).1
    (IsNoetherian.noetherian (Ideal.span J))
  let F : J' → MvPolynomial (σ ⊕ τ) K := fun i => i.1
  choose a ha using fun i : J' => hJ i.1 (hJ' i.2)
  have hzero : ∀ v, (∀ f ∈ J, eval v f = 0) ↔ ∀ i, eval v (F i) = 0 := fun v => by
    refine ⟨fun h i => h _ (hJ' i.2), fun h f hf => ?_⟩
    have h1 : Ideal.span (J' : Set (MvPolynomial (σ ⊕ τ) K)) ≤ RingHom.ker (eval v) :=
      Ideal.span_le.2 fun f hf => h ⟨f, hf⟩
    exact h1 ((show Ideal.span J = Ideal.span _ from hspan) ▸ Ideal.subset_span hf)
  -- `t` is in the image exactly if no `S_d` is contained in `J_t`
  have himage : ∀ t, t ∈ Prod.snd '' {P : ℙ K (σ → K) × (τ → K) | ∀ f ∈ J,
      eval (Sum.elim P.1.rep P.2) f = 0} ↔ ∀ d, ∀ g : Expo σ d → Col σ a d,
        eval t ((mat F a d).submatrix id g).det = 0 := fun t => by
    have hhom : HomIdeal (Ideal.span (Set.range fun i => spec t (F i))) :=
      ⟨_, by rintro _ ⟨i, rfl⟩; exact ⟨a i, spec_form (ha i)⟩, rfl⟩
    have h1 : t ∈ Prod.snd '' {P : ℙ K (σ → K) × (τ → K) | ∀ f ∈ J,
        eval (Sum.elim P.1.rep P.2) f = 0} ↔
        ¬ projZeros (Ideal.span (Set.range fun i => spec t (F i)) :
          Set (MvPolynomial σ K)) = ∅ := by
      rw [projZeros_span, ← ne_eq, Set.ne_empty_iff_nonempty]
      constructor
      · rintro ⟨⟨P, t'⟩, hP, rfl⟩
        refine ⟨P, ?_⟩
        rintro _ ⟨i, rfl⟩
        exact (eval_spec _ _ _).trans ((hzero _).1 hP i)
      · rintro ⟨P, hP⟩
        exact ⟨(P, t), (hzero _).2 fun i => (eval_spec _ _ _).symm.trans (hP _ ⟨i, rfl⟩), rfl⟩
    rw [h1, partA hhom]
    push Not
    refine forall_congr' fun d => ?_
    have h2 := (surjective_iff ha d t).symm.trans (surjective_iff_minor _)
    have h3 := not_congr h2
    push Not at h3
    refine h3.trans (forall_congr' fun g => ?_)
    rw [RingHom.map_det]
    rfl
  refine ⟨{p | ∃ d, ∃ g : Expo σ d → Col σ a d, p = ((mat F a d).submatrix id g).det}, ?_⟩
  ext t
  rw [himage]
  exact ⟨by rintro h _ ⟨d, g, rfl⟩; exact h d g, fun h d g => h _ ⟨d, g, rfl⟩⟩

/-! ### Step 2: projective parameters -/

theorem projection_projective [IsAlgClosed K] [Finite σ] [Nonempty σ] [Finite τ]
    {Z : Set (ℙ K (σ → K) × ℙ K (τ → K))} (hZ : BiClosed Z) : ProjClosed (Prod.snd '' Z) := by
  have : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨J, hJ, rfl⟩ := hZ
  -- the set `T` of all vectors `t` for which there is a solution is closed
  set T : Set (τ → K) := Prod.snd '' {P : ℙ K (σ → K) × (τ → K) | ∀ f ∈ J,
    eval (Sum.elim P.1.rep P.2) f = 0} with hT
  have hTc : Closed T := projection_affine ⟨J, fun f hf => by
    obtain ⟨a, b, h, -⟩ := hJ f hf; exact ⟨a, h⟩, rfl⟩
  -- it contains with `t` all multiples
  have hmul : ∀ t ∈ T, ∀ c : K, c • t ∈ T := by
    rintro _ ⟨⟨P, t⟩, hP, rfl⟩ c
    refine ⟨(P, c • t), fun f hf => ?_, rfl⟩
    obtain ⟨a, b, -, h⟩ := hJ f hf
    exact (eval_formY h c _ _).trans (by rw [hP f hf, mul_zero])
  have himage : ∀ Q : ℙ K (τ → K), Q ∈ Prod.snd '' {P : ℙ K (σ → K) × ℙ K (τ → K) | ∀ f ∈ J,
      eval (Sum.elim P.1.rep P.2.rep) f = 0} ↔ Q.rep ∈ T := fun Q => by
    constructor
    · rintro ⟨⟨P, Q⟩, hP, rfl⟩
      exact ⟨(P, Q.rep), hP, rfl⟩
    · rintro ⟨⟨P, t⟩, hP, ht⟩
      have ht : t = Q.rep := ht
      subst ht
      exact ⟨(P, Q), hP, rfl⟩
  -- so it is given by forms
  obtain ⟨L, hL⟩ := hTc
  refine ⟨{g | ∃ f ∈ L, ∃ d, g = homogeneousComponent d f}, ?_, ?_⟩
  · rintro _ ⟨f, -, d, rfl⟩
    exact ⟨d, homogeneousComponent_isHomogeneous d f⟩
  · ext Q
    rw [himage]
    constructor
    · rintro hQ _ ⟨f, hf, d, rfl⟩
      exact component_zero (fun c => (hL ▸ hmul _ hQ c : c • Q.rep ∈ zeros L) f hf) d
    · intro hQ
      rw [hL]
      intro f hf
      rw [← sum_homogeneousComponent f, map_sum]
      exact Finset.sum_eq_zero fun d _ => hQ _ ⟨f, hf, d, rfl⟩

/-! ### The example: the resultant -/

/-- The value at `(s, t)` of the binary form `∑ a_i s^i t^(p-i)`. -/
def binary {p : ℕ} (a : Fin (p + 1) → K) (v : Fin 2 → K) : K :=
  ∑ i, a i * v 0 ^ i.1 * v 1 ^ (p - i.1)

/-- The polynomial `∑ a_i X^i`. -/
noncomputable def dehom {R : Type*} [CommRing R] {p : ℕ} (a : Fin (p + 1) → R) : Polynomial R :=
  ∑ i, Polynomial.C (a i) * Polynomial.X ^ i.1

theorem dehom_degree {R : Type*} [CommRing R] {p : ℕ} (a : Fin (p + 1) → R) :
    (dehom a).natDegree ≤ p :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2)

theorem dehom_top {R : Type*} [CommRing R] {p : ℕ} (a : Fin (p + 1) → R) :
    (dehom a).coeff p = a (Fin.last p) := by
  rw [dehom, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem (Fin.last p)
    (Finset.mem_univ _) fun i _ hi => ?_]
  · simp
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right, mul_zero]
    exact fun h => hi (Fin.ext h.symm)

theorem binary_affine {p : ℕ} (a : Fin (p + 1) → K) (v : Fin 2 → K) (h : v 1 ≠ 0) :
    binary a v = v 1 ^ p * (dehom a).eval (v 0 / v 1) := by
  rw [binary, dehom, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : v 1 ^ p = v 1 ^ (p - i.1) * v 1 ^ i.1 := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hp, div_pow]
  field_simp

theorem binary_infinity {p : ℕ} (a : Fin (p + 1) → K) (v : Fin 2 → K) (h : v 1 = 0) :
    binary a v = a (Fin.last p) * v 0 ^ p := by
  rw [binary, Finset.sum_eq_single_of_mem (Fin.last p) (Finset.mem_univ _) fun i _ hi => ?_]
  · simp
  · have : p - i.1 ≠ 0 := fun h0 => hi (Fin.ext (by have := i.2; simp; omega))
    rw [h, zero_pow this, mul_zero]

/-- If the first polynomial has full degree, a zero resultant gives a common root. -/
theorem root_of_resultant [IsAlgClosed K] {f g : Polynomial K} {p q : ℕ} (hf : f.natDegree = p)
    (hf0 : f.coeff p ≠ 0) (hg : g.natDegree ≤ q) (h : f.resultant g p q = 0) :
    ∃ r, f.eval r = 0 ∧ g.eval r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [Polynomial.resultant_add_right_deg _ _ _ _ k le_rfl, mul_eq_zero] at h
  have h := h.resolve_left (pow_ne_zero _ hf0)
  subst hf
  have hn : ¬ IsCoprime f g := fun hc => Polynomial.resultant_ne_zero f g hc h
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K] at hn
  push Not at hn
  simpa using hn

/-- Two binary forms of positive degree have a common zero in `ℙ^1` exactly if one polynomial in
the coefficients, the resultant, is zero. -/
theorem resultant_example [IsAlgClosed K] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : Fin (p + 1) → K) (b : Fin (q + 1) → K) :
    (∃ P : ℙ K (Fin 2 → K), binary a P.rep = 0 ∧ binary b P.rep = 0) ↔
      (dehom a).resultant (dehom b) p q = 0 := by
  have da := dehom_degree a
  have db := dehom_degree b
  have finish : (∃ r, (dehom a).eval r = 0 ∧ (dehom b).eval r = 0) →
      ∃ P : ℙ K (Fin 2 → K), binary a P.rep = 0 ∧ binary b P.rep = 0 := by
    rintro ⟨r, h1, h2⟩
    have hv : (![r, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K ![r, 1] hv
    refine ⟨Projectivization.mk K _ hv, ?_⟩
    rw [← hc]
    have e0 : (c • ![r, 1] : Fin 2 → K) 0 = c * r := by simp [Units.smul_def]
    have e1 : (c • ![r, 1] : Fin 2 → K) 1 = c := by simp [Units.smul_def]
    have hne : (c • ![r, 1] : Fin 2 → K) 1 ≠ 0 := by rw [e1]; exact c.ne_zero
    rw [binary_affine a _ hne, binary_affine b _ hne, e0, e1, mul_div_cancel_left₀ _ c.ne_zero,
      h1, h2, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨P, h1, h2⟩
    by_cases hv : P.rep 1 = 0
    · -- a common zero at infinity: both leading coefficients are zero
      have hv0 : P.rep 0 ≠ 0 := fun h => P.rep_ne_zero (by funext i; fin_cases i <;> simp [h, hv])
      rw [binary_infinity a _ hv] at h1
      rw [binary_infinity b _ hv] at h2
      have ha := (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hv0)
      have hb := (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hv0)
      rw [← dehom_top a] at ha
      rw [← dehom_top b] at hb
      have lt : ∀ {f : Polynomial K} {n : ℕ}, 1 ≤ n → f.natDegree ≤ n → f.coeff n = 0 →
          f.natDegree < n := fun {f n} hn hle h0 => by
        refine lt_of_le_of_ne hle fun h => ?_
        rw [← h] at h0
        rw [Polynomial.leadingCoeff_eq_zero.1 h0, Polynomial.natDegree_zero] at h
        omega
      exact Polynomial.resultant_eq_zero_of_lt_lt _ _ _ _ (lt hp da ha) (lt hq db hb)
    · rw [binary_affine a _ hv] at h1
      rw [binary_affine b _ hv] at h2
      have h1 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hv)
      have h2 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hv)
      obtain ⟨u, w, -, -, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (dehom a) (dehom b)
        da db (Or.inl (by omega : p ≠ 0))
      have := congrArg (Polynomial.eval (P.rep 0 / P.rep 1)) h
      simpa [h1, h2] using this.symm
  · intro h
    by_cases ha : (dehom a).coeff p = 0
    · by_cases hb : (dehom b).coeff q = 0
      · -- the point `[1 : 0]`
        have hv : (![1, 0] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K ![1, 0] hv
        refine ⟨Projectivization.mk K _ hv, ?_⟩
        have e1 : (Projectivization.mk K _ hv).rep 1 = 0 := by rw [← hc]; simp
        rw [binary_infinity a _ e1, binary_infinity b _ e1, ← dehom_top a, ← dehom_top b, ha, hb,
          zero_mul, zero_mul]
        exact ⟨rfl, rfl⟩
      · rw [Polynomial.resultant_comm, mul_eq_zero] at h
        have h := h.resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        obtain ⟨r, h1, h2⟩ := root_of_resultant
          (le_antisymm db (Polynomial.le_natDegree_of_ne_zero hb)) hb da h
        exact finish ⟨r, h2, h1⟩
    · exact finish (root_of_resultant
        (le_antisymm da (Polynomial.le_natDegree_of_ne_zero ha)) ha db h)

/-- The resultant is one polynomial in the coefficients. -/
theorem resultant_polynomial (K : Type*) [Field K] (p q : ℕ) :
    ∃ R : MvPolynomial (Fin (p + 1) ⊕ Fin (q + 1)) K, ∀ a b,
      eval (Sum.elim a b) R = (dehom a).resultant (dehom b) p q := by
  refine ⟨(dehom fun i => X (Sum.inl i)).resultant (dehom fun i => X (Sum.inr i)) p q,
    fun a b => ?_⟩
  have ha : (dehom fun i => X (Sum.inl i) : Polynomial (MvPolynomial (Fin (p + 1) ⊕ Fin (q + 1))
      K)).map (eval (Sum.elim a b)) = dehom a := by simp [dehom, Polynomial.map_sum]
  have hb : (dehom fun i => X (Sum.inr i) : Polynomial (MvPolynomial (Fin (p + 1) ⊕ Fin (q + 1))
      K)).map (eval (Sum.elim a b)) = dehom b := by simp [dehom, Polynomial.map_sum]
  rw [← Polynomial.resultant_map_map, ha, hb]

/-- `geo.varieties.complete.proof`. (a) for the parameters `K^n` and `ℙ^n`; (b) for a closed `V` in
`ℙ^m` and a map `f : V → ℙ^n` with a closed graph; and the example: for binary forms of the degrees
`p, q ≥ 1` there is one polynomial `R` in the coefficients that is zero exactly if the forms have a
common zero in `ℙ^1`. -/
theorem projections_closed (K : Type*) [Field K] [IsAlgClosed K] :
    (∀ m n : ℕ, (∀ Z : Set (ℙ K (Fin (m + 1) → K) × (Fin n → K)), MixClosed Z →
        Closed (Prod.snd '' Z)) ∧
      ∀ Z : Set (ℙ K (Fin (m + 1) → K) × ℙ K (Fin (n + 1) → K)), BiClosed Z →
        ProjClosed (Prod.snd '' Z)) ∧
    (∀ (m n : ℕ) (V : Set (ℙ K (Fin (m + 1) → K))) (f : V → ℙ K (Fin (n + 1) → K)),
      ProjClosed V → BiClosed {P | ∃ h : P.1 ∈ V, f ⟨P.1, h⟩ = P.2} → ProjClosed (Set.range f)) ∧
    ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → ∃ R : MvPolynomial (Fin (p + 1) ⊕ Fin (q + 1)) K, ∀ a b,
      (∃ P : ℙ K (Fin 2 → K), binary a P.rep = 0 ∧ binary b P.rep = 0) ↔
        eval (Sum.elim a b) R = 0 := by
  refine ⟨fun m n => ⟨fun Z => projection_affine, fun Z => projection_projective⟩, ?_, ?_⟩
  · -- the image is the projection of the graph
    intro m n V f _ hf
    convert projection_projective hf using 1
    ext Q
    constructor
    · rintro ⟨⟨P, hP⟩, rfl⟩
      exact ⟨(P, f ⟨P, hP⟩), ⟨hP, rfl⟩, rfl⟩
    · rintro ⟨⟨P, Q⟩, ⟨hP, h⟩, rfl⟩
      exact ⟨⟨P, hP⟩, h⟩
  · intro p q hp hq
    obtain ⟨R, hR⟩ := resultant_polynomial K p q
    exact ⟨R, fun a b => by rw [hR, resultant_example hp hq]⟩

end Arche.Lessons.Varieties.Complete
