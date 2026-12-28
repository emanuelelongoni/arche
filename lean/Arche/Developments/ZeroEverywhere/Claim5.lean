import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ZeroEverywhere.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.spec.radical.zero-everywhere`, the problem "The points of a
matrix". The rows and columns are numbered by a finite set `n` that is not empty, and `f(T)` is
`aeval T f`.
-/

open Polynomial Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The ring of all `f(T)` with a complex polynomial `f`. -/
noncomputable abbrev R (T : Matrix n n ℂ) : Subalgebra ℂ (Matrix n n ℂ) := (aeval (R := ℂ) T).range

/-- It is commutative, since `f(T) g(T) = (fg)(T) = (gf)(T)`. -/
noncomputable instance (T : Matrix n n ℂ) : CommRing (R T) where
  mul_comm := by
    rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
    refine Subtype.ext ?_
    change aeval T f * aeval T g = aeval T g * aeval T f
    rw [← map_mul, mul_comm, map_mul]

/-- `f(T)` as an element of this ring. -/
noncomputable def at' (T : Matrix n n ℂ) : ℂ[X] →+* R T := (aeval (R := ℂ) T).rangeRestrict.toRingHom

theorem at'_val (T : Matrix n n ℂ) (f : ℂ[X]) : (at' T f : Matrix n n ℂ) = aeval T f := rfl

theorem at'_surjective (T : Matrix n n ℂ) : Function.Surjective (at' T) := by
  rintro ⟨_, f, rfl⟩
  exact ⟨f, rfl⟩

/-- `μ` is an eigenvalue of `T`: `Tv = μv` for some `v ≠ 0`. -/
def Eigenvalue (T : Matrix n n ℂ) (μ : ℂ) : Prop := ∃ v : n → ℂ, v ≠ 0 ∧ T *ᵥ v = μ • v

/-- If `Tv = μv`, then `f(T)v = f(μ)v`. -/
theorem apply_vec {T : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ} (h : T *ᵥ v = μ • v) (f : ℂ[X]) :
    aeval T f *ᵥ v = f.eval μ • v := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, add_mulVec, hf, hg, eval_add, add_smul]
  | monomial k c =>
    have hk : (T ^ k) *ᵥ v = μ ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
    rw [aeval_monomial, eval_monomial, ← Algebra.smul_def, smul_mulVec, hk, smul_smul]

/-- So `f(T) = 0` implies `f(μ) = 0`, and `f(μ)` depends only on `f(T)`. -/
theorem eval_eq {T : Matrix n n ℂ} {μ : ℂ} (h : Eigenvalue T μ) {f g : ℂ[X]} (hf : at' T f = at' T g) :
    f.eval μ = g.eval μ := by
  obtain ⟨v, hv, hT⟩ := h
  have h1 := apply_vec hT f
  rw [← at'_val, hf, at'_val, apply_vec hT g] at h1
  exact (smul_left_injective ℂ hv h1).symm

/-- A zero of the minimal polynomial is an eigenvalue. -/
theorem eigenvalue_of_root {T : Matrix n n ℂ} {μ : ℂ} (h : (minpoly ℂ T).IsRoot μ) :
    Eigenvalue T μ := by
  have int : IsIntegral ℂ T := Matrix.isIntegral T
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 h
  have m0 := minpoly.ne_zero int
  have g0 : g ≠ 0 := by rintro rfl; exact m0 (by rw [hg, mul_zero])
  have hgT : aeval T g ≠ 0 := fun h0 => by
    have hle := minpoly.degree_le_of_ne_zero ℂ T g0 h0
    rw [hg, degree_mul, degree_X_sub_C, degree_eq_natDegree g0] at hle
    norm_cast at hle
    omega
  obtain ⟨w, hw⟩ : ∃ w, aeval T g *ᵥ w ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hgT (Matrix.toLin'.injective (LinearMap.ext fun w => by simpa using hn w))
  refine ⟨_, hw, ?_⟩
  have h0 : (T - algebraMap ℂ _ μ) * aeval T g = 0 := by
    have := minpoly.aeval ℂ T
    rwa [hg, map_mul, map_sub, aeval_X, aeval_C] at this
  have h1 := congrArg (fun A => A *ᵥ w) h0
  simp only [← mulVec_mulVec, zero_mulVec, sub_mulVec, sub_eq_zero] at h1
  rw [h1, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]

/-- Every prime ideal contains `T - μ` for an eigenvalue `μ`, because a product of such factors is
`0`. -/
theorem exists_factor {T : Matrix n n ℂ} (P : Ideal (R T)) (hP : P.IsPrime) :
    ∃ μ, Eigenvalue T μ ∧ at' T (X - C μ) ∈ P := by
  have int : IsIntegral ℂ T := Matrix.isIntegral T
  have h0 : at' T (minpoly ℂ T) = 0 := Subtype.ext (minpoly.aeval ℂ T)
  have hs := (IsAlgClosed.splits (minpoly ℂ T)).eq_prod_roots_of_monic (minpoly.monic int)
  have hm : ((minpoly ℂ T).roots.map fun μ => at' T (X - C μ)).prod ∈ P := by
    have : ((minpoly ℂ T).roots.map fun μ => at' T (X - C μ)).prod = at' T (minpoly ℂ T) := by
      conv_rhs => rw [hs, map_multiset_prod, Multiset.map_map]
      rfl
    rw [this, h0]
    exact P.zero_mem
  obtain ⟨_, hx, h⟩ := (hP.multiset_prod_mem_iff_exists_mem _).1 hm
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hx
  exact ⟨μ, eigenvalue_of_root (isRoot_of_mem_roots hμ), h⟩

/-- The set of all `f(T)` with `f(μ) = 0`. -/
def zerosAt (T : Matrix n n ℂ) (μ : ℂ) : Set (R T) := {x | ∃ f : ℂ[X], f.eval μ = 0 ∧ x = at' T f}

theorem mem_zerosAt {T : Matrix n n ℂ} {μ : ℂ} (h : Eigenvalue T μ) (f : ℂ[X]) :
    at' T f ∈ zerosAt T μ ↔ f.eval μ = 0 :=
  ⟨fun ⟨_, hg, he⟩ => (eval_eq h he).trans hg, fun hf => ⟨f, hf, rfl⟩⟩

/-- The prime ideals are the sets `zerosAt T μ` for the eigenvalues `μ`. -/
theorem prime_iff (T : Matrix n n ℂ) (P : Set (R T)) :
    (∃ I : Ideal (R T), I.IsPrime ∧ (I : Set (R T)) = P) ↔
      ∃ μ, Eigenvalue T μ ∧ P = zerosAt T μ := by
  constructor
  · rintro ⟨I, hI, rfl⟩
    obtain ⟨μ, hμ, hf⟩ := exists_factor I hI
    refine ⟨μ, hμ, Set.ext fun x => ?_⟩
    obtain ⟨f, rfl⟩ := at'_surjective T x
    rw [mem_zerosAt hμ]
    obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (a := μ) (p := f)
    have hd : at' T f - at' T (C (f.eval μ)) ∈ I := by
      rw [← map_sub, hg, map_mul]
      exact I.mul_mem_right _ hf
    constructor
    · intro hx
      by_contra hne
      have hc : at' T (C (f.eval μ)) ∈ I := by simpa using I.sub_mem hx hd
      refine hI.ne_top (I.eq_top_of_isUnit_mem hc ?_)
      exact ((isUnit_iff_ne_zero.2 hne).map C).map (at' T)
    · intro h0
      simpa [h0] using hd
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨{ carrier := zerosAt T μ, zero_mem' := ⟨0, eval_zero, (map_zero _).symm⟩,
              add_mem' := ?_, smul_mem' := ?_ }, ⟨fun h => ?_, fun {x y} hxy => ?_⟩, rfl⟩
    · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨f + g, by rw [eval_add, hf, hg, add_zero], (map_add _ _ _).symm⟩
    · rintro r _ ⟨f, hf, rfl⟩
      obtain ⟨g, rfl⟩ := at'_surjective T r
      exact ⟨g * f, by rw [eval_mul, hf, mul_zero], (map_mul _ _ _).symm⟩
    · have h1 : at' T 1 ∈ zerosAt T μ := by
        have := (Ideal.eq_top_iff_one _).1 h
        rwa [← map_one (at' T)] at this
      rw [mem_zerosAt hμ, eval_one] at h1
      exact one_ne_zero h1
    · obtain ⟨f, rfl⟩ := at'_surjective T x
      obtain ⟨g, rfl⟩ := at'_surjective T y
      have h : at' T (f * g) ∈ zerosAt T μ := by rw [map_mul]; exact hxy
      rw [mem_zerosAt hμ, eval_mul, mul_eq_zero] at h
      exact h.imp (mem_zerosAt hμ f).2 (mem_zerosAt hμ g).2

/-- `f(T)` is nilpotent exactly if `f` is `0` at every eigenvalue. -/
theorem nilpotent_iff (T : Matrix n n ℂ) (f : ℂ[X]) :
    (∃ k : ℕ, 1 ≤ k ∧ aeval T f ^ k = 0) ↔ ∀ μ, Eigenvalue T μ → f.eval μ = 0 := by
  constructor
  · rintro ⟨k, _, hk⟩ μ hμ
    have h : at' T (f ^ k) = at' T 0 := Subtype.ext (by rw [at'_val, map_pow, hk, map_zero]; rfl)
    have := eval_eq hμ h
    rw [eval_pow, eval_zero] at this
    exact eq_zero_of_pow_eq_zero this
  · intro h
    have hnil : IsNilpotent (at' T f) := nilpotent_iff_mem_prime.2 fun P hP => by
      obtain ⟨μ, hμ, he⟩ := (prime_iff T P).1 ⟨P, hP, rfl⟩
      have : at' T f ∈ (P : Set (R T)) := he ▸ (mem_zerosAt hμ f).2 (h μ hμ)
      exact this
    obtain ⟨k, hk⟩ := hnil
    have hk' : aeval T f ^ k = 0 := congrArg Subtype.val hk
    exact ⟨k + 1, by omega, by rw [pow_succ, hk', zero_mul]⟩

/-- The claim `m5`. -/
theorem certificate {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (T : Matrix n n ℂ) :
    -- the ring consists of the f(T)
    (∀ A : Matrix n n ℂ, A ∈ R T ↔ ∃ f : ℂ[X], aeval T f = A) ∧
    -- its prime ideals are exactly the sets of all f(T) with f(μ) = 0, for the eigenvalues μ
    (∀ P : Set (R T), (∃ I : Ideal (R T), I.IsPrime ∧ (I : Set (R T)) = P) ↔
      ∃ μ, Eigenvalue T μ ∧ P = zerosAt T μ) ∧
    -- for an eigenvalue μ the number f(μ) depends only on f(T)
    (∀ μ, Eigenvalue T μ → ∀ f g : ℂ[X], aeval T f = aeval T g → f.eval μ = g.eval μ) ∧
    -- f(T) is nilpotent if and only if f is 0 at every eigenvalue
    (∀ f : ℂ[X], (∃ k : ℕ, 1 ≤ k ∧ aeval T f ^ k = 0) ↔ ∀ μ, Eigenvalue T μ → f.eval μ = 0) ∧
    -- T is nilpotent if and only if 0 is its only eigenvalue
    ((∃ k : ℕ, 1 ≤ k ∧ T ^ k = 0) ↔ ∀ μ, Eigenvalue T μ ↔ μ = 0) := by
  refine ⟨fun A => Iff.rfl, prime_iff T, fun μ hμ f g h => eval_eq hμ (Subtype.ext h),
    nilpotent_iff T, ?_⟩
  have hX := nilpotent_iff T X
  simp only [aeval_X, eval_X] at hX
  rw [hX]
  refine ⟨fun h μ => ⟨h μ, ?_⟩, fun h μ => (h μ).1⟩
  rintro rfl
  -- there is an eigenvalue, since the ring has a maximal ideal
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (R T)
  obtain ⟨μ, hμ, _⟩ := exists_factor M hM.isPrime
  exact h μ hμ ▸ hμ

end Arche.Developments.ZeroEverywhere.Claim5
