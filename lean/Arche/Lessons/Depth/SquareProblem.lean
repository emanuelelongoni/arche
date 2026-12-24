import Arche.Lessons.Depth.HilbertBurch
import Arche.Lessons.Depth.Gorenstein
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.KrullDimension.Zero

namespace Arche.Lessons.Depth.SquareProblem
open MvPolynomial Arche.Lessons.Depth.HilbertBurch IsLocalRing
universe u
variable (K : Type u) [Field K]

/-- `S = K[x, y]`. -/
abbrev S := MvPolynomial (Fin 2) K

/-- `I = (x², xy, y²)`. -/
noncomputable def I : Ideal (S K) := Ideal.span {X 0 ^ 2, X 0 * X 1, X 1 ^ 2}

/-- The two relations `y·x² - x·xy` and `y·xy - x·y²` are the columns. -/
noncomputable def φ : Matrix (Fin 3) (Fin 2) (S K) := !![X 1, 0; -X 0, X 1; 0, -X 0]

/-- The generators. -/
noncomputable def ψ : (Fin 3 → S K) →ₗ[S K] S K :=
  Fintype.linearCombination (S K) ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2]

-- Step 1. The minors.
lemma minors : minor (φ K) = ![-X 0 ^ 2, -(X 0 * X 1), -X 1 ^ 2] := by
  ext1 i
  fin_cases i <;> simp [minor, φ, Matrix.det_fin_two, Fin.succAbove] <;> ring

lemma delta_eq : delta (φ K) = -ψ K := by
  refine LinearMap.ext fun u => ?_
  rw [delta_apply, minors, LinearMap.neg_apply]
  simp [ψ, Fintype.linearCombination_apply, Fin.sum_univ_three]
  ring

lemma range_ψ : LinearMap.range (ψ K) = I K := by
  rw [ψ, Fintype.range_linearCombination, I]
  congr 1
  ext z; simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

lemma ideal_eq : minorIdeal (φ K) = I K := by
  rw [← range_delta, delta_eq, LinearMap.range_neg, range_ψ]

-- Step 1. The ideal has grade at least two.
lemma grade : GradeTwo (I K) := by
  refine ⟨X 0 ^ 2, Ideal.subset_span (by simp), X 1 ^ 2, Ideal.subset_span (by simp), ?_, ?_⟩
  · intro f g h
    exact mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero 0)) h
  · rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro v hv
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h : (X 0 ^ 2 : S K) ∣ X 1 ^ 2 * f := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]; exact hv
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine (MvPolynomial.prime_X (R := K) (i := (0 : Fin 2))).pow_dvd_of_dvd_mul_left 2 (fun d => ?_) h
    have := (MvPolynomial.prime_X (R := K) (i := (0 : Fin 2))).dvd_of_dvd_pow d
    simp [X_dvd_X] at this

/-- Step 1. The free resolution of `S/I`, by the theorem of Hilbert and Burch. -/
theorem resolution : Function.Injective (φ K).mulVecLin ∧ Function.Exact (φ K).mulVecLin (ψ K) ∧
    Function.Exact (ψ K) (I K).mkQ ∧ Function.Surjective (I K).mkQ := by
  obtain ⟨a, b, -, -⟩ := exactMinors (φ K) ((ideal_eq K).symm ▸ grade K)
  refine ⟨a, fun u => ?_, ?_, Submodule.mkQ_surjective _⟩
  · rw [← b u, delta_eq, LinearMap.neg_apply, neg_eq_zero]
  · rw [LinearMap.exact_iff, Submodule.ker_mkQ, range_ψ]

/-- The ring `S/I`. -/
abbrev Q := S K ⧸ I K

noncomputable def x : Q K := Ideal.Quotient.mk _ (X 0)
noncomputable def y : Q K := Ideal.Quotient.mk _ (X 1)

lemma xx : x K * x K = 0 := by
  rw [x, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]; exact Ideal.subset_span (by simp)
lemma xy : x K * y K = 0 := by
  rw [x, y, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
lemma yy : y K * y K = 0 := by
  rw [y, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]; exact Ideal.subset_span (by simp)

lemma scalar (a : K) (q : Q K) : algebraMap K (Q K) a * q = a • q := (Algebra.smul_def a q).symm

lemma mul_x (a b c : K) :
    (algebraMap K (Q K) a + b • x K + c • y K) * x K = a • x K := by
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, xx, mul_comm (y K), xy, scalar]; simp

lemma mul_y (a b c : K) :
    (algebraMap K (Q K) a + b • x K + c • y K) * y K = a • y K := by
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, yy, xy, scalar]; simp

-- Step 2. The images of `1, x, y` span `S/I`.
lemma normal (q : Q K) : ∃ a b c : K, q = algebraMap K _ a + b • x K + c • y K := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, 0, by simp; rfl⟩
  | add f g hf hg =>
    obtain ⟨a, b, c, h⟩ := hf
    obtain ⟨a', b', c', h'⟩ := hg
    exact ⟨a + a', b + b', c + c', by rw [map_add, h, h', map_add, add_smul, add_smul]; ring⟩
  | mul_X f i hf =>
    obtain ⟨a, b, c, h⟩ := hf
    rw [map_mul, h]
    fin_cases i
    · exact ⟨0, a, 0, (mul_x K a b c).trans (by simp)⟩
    · exact ⟨0, 0, a, (mul_y K a b c).trans (by simp)⟩

-- Step 2. The coefficients of the terms of degree less than two, as a homomorphism to `K ⊕ K²`
-- with `(K²)² = 0`; it is zero on `I`.
noncomputable def coeffsPoly : S K →ₐ[K] TrivSqZeroExt K (K × K) :=
  aeval ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1)]

lemma coeffsPoly_zero (f : S K) (hf : f ∈ I K) : coeffsPoly K f = 0 := by
  have : I K ≤ RingHom.ker (coeffsPoly K).toRingHom := by
    rw [I, Ideal.span_le]
    rintro _ (rfl | rfl | rfl) <;>
      (change coeffsPoly K _ = 0; simp [coeffsPoly, pow_two])
  exact this hf

noncomputable def coeffs : Q K →ₐ[K] TrivSqZeroExt K (K × K) :=
  Ideal.Quotient.liftₐ (I K) (coeffsPoly K) (coeffsPoly_zero K)

lemma coeffs_normal (a b c : K) : coeffs K (algebraMap K _ a + b • x K + c • y K) =
    TrivSqZeroExt.inl a + TrivSqZeroExt.inr (b, c) := by
  have hx : coeffs K (x K) = TrivSqZeroExt.inr (1, 0) :=
    (Ideal.Quotient.lift_mk (I K) _ _).trans ((aeval_X _ _).trans rfl)
  have hy : coeffs K (y K) = TrivSqZeroExt.inr (0, 1) :=
    (Ideal.Quotient.lift_mk (I K) _ _).trans ((aeval_X _ _).trans rfl)
  rw [map_add, map_add, map_smul, map_smul, hx, hy, AlgHom.commutes, add_assoc,
    ← TrivSqZeroExt.inr_smul, ← TrivSqZeroExt.inr_smul, ← TrivSqZeroExt.inr_add]
  simp; rfl

lemma coeffs_unique {a b c a' b' c' : K} (h : algebraMap K (Q K) a + b • x K + c • y K =
    algebraMap K _ a' + b' • x K + c' • y K) : a = a' ∧ b = b' ∧ c = c' := by
  have h := congrArg (coeffs K) h
  rw [coeffs_normal, coeffs_normal] at h
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- The socle `{c : xc = yc = 0}`, as a vector space over `K`. -/
noncomputable def soc : Submodule K (Q K) :=
  LinearMap.ker (LinearMap.mulLeft K (x K)) ⊓ LinearMap.ker (LinearMap.mulLeft K (y K))

-- Step 2. Multiplication by `x` leaves only the constant term.
lemma mem_soc (a b c : K) : algebraMap K (Q K) a + b • x K + c • y K ∈ soc K ↔ a = 0 := by
  have hx := (mul_comm (x K) _).trans (mul_x K a b c)
  have hy := (mul_comm (y K) _).trans (mul_y K a b c)
  simp only [soc, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mulLeft_apply, hx, hy]
  refine ⟨fun ⟨h, _⟩ => ?_, fun h => by simp [h]⟩
  exact (coeffs_unique K (a := 0) (b := a) (c := 0) (a' := 0) (b' := 0) (c' := 0)
    (by simpa using h)).2.1

/-- Step 2. The socle has the basis `x, y`. -/
theorem socle_dim : Module.finrank K (soc K) = 2 := by
  let f : (K × K) →ₗ[K] Q K :=
    (LinearMap.toSpanSingleton K _ (x K)).coprod (LinearMap.toSpanSingleton K _ (y K))
  have f_apply (p) : f p = p.1 • x K + p.2 • y K := by simp [f]
  have inj : Function.Injective f := fun p q h => by
    rw [f_apply, f_apply] at h
    have := coeffs_unique K (a := 0) (a' := 0) (by simpa using h)
    exact Prod.ext this.2.1 this.2.2
  have rg : LinearMap.range f = soc K := by
    ext q
    obtain ⟨a, b, c, rfl⟩ := normal K q
    rw [mem_soc]
    constructor
    · rintro ⟨p, hp⟩
      rw [f_apply] at hp
      exact (coeffs_unique K (a' := 0) (b' := p.1) (c' := p.2) (by rw [← hp]; simp)).1
    · rintro rfl
      exact ⟨(b, c), by rw [f_apply]; simp⟩
  rw [← rg, LinearMap.finrank_range_of_inj inj]
  simp

/-- The constant term, a homomorphism `S/I → K`. -/
noncomputable def const : Q K →+* K := (TrivSqZeroExt.fstHom K K (K × K)).toRingHom.comp (coeffs K)

lemma const_normal (a b c : K) : const K (algebraMap K _ a + b • x K + c • y K) = a := by
  change TrivSqZeroExt.fst (coeffs K _) = a
  rw [coeffs_normal]; simp

lemma const_scalar (a : K) : const K (algebraMap K _ a) = a := by
  simpa using const_normal K a 0 0

/-- An element without constant term has the square zero. -/
lemma square_zero {q : Q K} (h : const K q = 0) : q * q = 0 := by
  obtain ⟨a, b, c, rfl⟩ := normal K q
  rw [const_normal] at h
  subst h
  rw [mul_add, mul_smul_comm, mul_y, mul_add, mul_smul_comm, mul_x]
  simp

instance : IsLocalHom (const K) where
  map_nonunit q hq := by
    have nil : IsNilpotent (q - algebraMap K _ (const K q)) :=
      ⟨2, by rw [pow_two]; exact square_zero K (by rw [map_sub, const_scalar, sub_self])⟩
    have := nil.isUnit_add_left_of_commute (hq.map (algebraMap K (Q K))) (Commute.all _ _)
    simpa using this

/-- Step 2. `S/I` is a local ring, and its maximal ideal consists of the elements without
constant term. -/
instance : IsLocalRing (Q K) := RingHom.domain_isLocalRing (const K)

lemma mem_max {q : Q K} : q ∈ maximalIdeal (Q K) ↔ const K q = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff (const K) q, isUnit_iff_ne_zero, not_not]

/-- Step 2. It has the dimension zero: each prime ideal contains the squares `x² = y² = 0`. -/
lemma dim_zero : ringKrullDim (Q K) = 0 := by
  have : Ring.KrullDimLE 0 (Q K) := .mk₀ fun P hP => by
    have : P = maximalIdeal (Q K) := le_antisymm (le_maximalIdeal hP.ne_top) fun q hq =>
      (hP.mul_mem_iff_mem_or_mem.mp (by
        rw [square_zero K ((mem_max K).mp hq)]; exact zero_mem P)).elim id id
    rw [this]; infer_instance
  exact le_antisymm (Order.krullDimLE_iff 0 _ |>.mp this) ringKrullDim_nonneg_of_nontrivial

/-- Step 2. `S/I` is not Gorenstein: the four conditions of ring.depth.gorenstein fail, because
the first one does. -/
theorem notGorenstein :
    Module.finrank (ResidueField (Q K)) (Gorenstein.socle (Q K)) ≠ 1 ∧
      ¬ Module.Injective (Q K) (Q K) := by
  have first : Module.finrank (ResidueField (Q K)) (Gorenstein.socle (Q K)) ≠ 1 := by
    intro h
    obtain ⟨s, hs, -, line⟩ := Gorenstein.line_iff.mp h
    have hx : x K ∈ maximalIdeal (Q K) := (mem_max K).mpr (by simpa using const_normal K 0 1 0)
    have hy : y K ∈ maximalIdeal (Q K) := (mem_max K).mpr (by simpa using const_normal K 0 0 1)
    have mem {t : Q K} (ht : const K t = 0) : t ∈ Gorenstein.socle (Q K) := by
      refine Gorenstein.mem_socle.mpr fun q hq => ?_
      obtain ⟨a, b, c, rfl⟩ := normal K t
      obtain ⟨a', b', c', rfl⟩ := normal K q
      rw [const_normal] at ht
      have hq := (mem_max K).mp hq
      rw [const_normal] at hq
      subst ht hq
      rw [mul_add, mul_smul_comm, mul_y, mul_add, mul_smul_comm, mul_x]
      simp
    -- All elements of the socle are multiples of `s = bx + cy` by scalars.
    obtain ⟨a, b, c, rfl⟩ := normal K s
    have a0 : a = 0 := by
      have h1 := Gorenstein.mem_socle.mp hs _ hx
      have h2 := Gorenstein.mem_socle.mp hs _ hy
      refine (mem_soc K a b c).mp ⟨?_, ?_⟩
      · exact h1
      · exact h2
    subst a0
    have multiple (q : Q K) : ∃ r : K, q * (algebraMap K _ 0 + b • x K + c • y K) =
        algebraMap K _ 0 + (r * b) • x K + (r * c) • y K := by
      obtain ⟨r, b', c', rfl⟩ := normal K q
      refine ⟨r, ?_⟩
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_x, mul_y, smul_smul, smul_smul,
        mul_comm b, mul_comm c]
      simp
    obtain ⟨p, hp⟩ := line _ (mem (t := x K) ((mem_max K).mp hx))
    obtain ⟨q, hq⟩ := line _ (mem (t := y K) ((mem_max K).mp hy))
    obtain ⟨r, hr⟩ := multiple p
    obtain ⟨t, ht⟩ := multiple q
    have ex := coeffs_unique K (a' := 0) (b' := 1) (c' := 0) ((hr.symm.trans hp).trans (by simp))
    have ey := coeffs_unique K (a' := 0) (b' := 0) (c' := 1) ((ht.symm.trans hq).trans (by simp))
    have b0 : b ≠ 0 := fun z => by simp [z] at ex
    have t0 : t ≠ 0 := fun z => by simp [z] at ey
    exact mul_ne_zero t0 b0 ey.2.1
  exact ⟨first, fun h => first (((Gorenstein.gorenstein (dim_zero K)).out 1 2).mpr h)⟩

/-- x.ring.depth.square.solution, both steps. The minors of `φ` with two rows generate `I`; the
sequence `0 → S² → S³ → S → S/I → 0` is exact; the socle of `S/I` has dimension 2; `S/I` is a
local ring of dimension zero and not Gorenstein. -/
theorem square :
    (minorIdeal (φ K) = I K ∧ delta (φ K) = -ψ K) ∧
    (Function.Injective (φ K).mulVecLin ∧ Function.Exact (φ K).mulVecLin (ψ K) ∧
      Function.Exact (ψ K) (I K).mkQ ∧ Function.Surjective (I K).mkQ) ∧
    Module.finrank K (soc K) = 2 ∧ ringKrullDim (Q K) = 0 ∧
    Module.finrank (ResidueField (Q K)) (Gorenstein.socle (Q K)) ≠ 1 ∧
      ¬ Module.Injective (Q K) (Q K) :=
  ⟨⟨ideal_eq K, delta_eq K⟩, resolution K, socle_dim K, dim_zero K, notGorenstein K⟩

end Arche.Lessons.Depth.SquareProblem
