import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Arche.Lessons.First.L2Nearest.Projection
import Arche.Lessons.Linear.Channels

/-! A self-adjoint or normal operator as a sum of orthogonal projections.
The bracket `br` is linear in the first argument, as in the prose. The existence of an orthonormal
basis of eigenvectors is the only input about `T`; everything else is computed on that basis. -/

namespace Arche.Lessons.First.L2Spectral.Decomposition
open Module Polynomial Submodule
open Arche.Lessons.First.L2Nearest.Projection

section Definitions
variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]

/-- `Q` is the orthogonal projection onto `U`: `Qv` lies in `U` and `v - Qv` lies in `U^⊥`. -/
def IsProjOnto (Q : End K V) (U : Submodule K V) : Prop := ∀ v, Q v ∈ U ∧ v - Q v ∈ perp U

/-- `λ₁, …, λ_r` are the different eigenvalues of `T`. -/
def AreEigenvalues (T : End K V) {r : ℕ} (lam : Fin r → K) : Prop :=
  Function.Injective lam ∧ ∀ z, T.HasEigenvalue z ↔ ∃ i, lam i = z

/-- The conclusion of lin.spectral.decomposition for the operator `T`. The first part says that the
eigenvalues form a finite list and that the projections exist, as the statement presupposes. -/
def Decomposes (T : End K V) : Prop :=
  (∃ (r : ℕ) (lam : Fin r → K) (P : Fin r → End K V),
    AreEigenvalues T lam ∧ ∀ i, IsProjOnto (P i) (End.eigenspace T (lam i))) ∧
  ∀ (r : ℕ) (lam : Fin r → K) (P : Fin r → End K V), AreEigenvalues T lam →
    (∀ i, IsProjOnto (P i) (End.eigenspace T (lam i))) →
    -- (a)
    (∑ i, P i = 1 ∧ (∀ i j, i ≠ j → P i * P j = 0) ∧ T = ∑ i, lam i • P i) ∧
    -- (b)
    ((∀ p : K[X], aeval T p = ∑ i, p.eval (lam i) • P i) ∧
      ∀ i, ∃ p : K[X], P i = aeval T p) ∧
    -- (c)
    ∀ (s : ℕ) (mu : Fin s → K) (Q : Fin s → End K V),
      (∀ j, ∃ U, IsProjOnto (Q j) U) → (∀ j, Q j ≠ 0) → ∑ j, Q j = 1 →
      (∀ i j, i ≠ j → Q i * Q j = 0) → Function.Injective mu → T = ∑ j, mu j • Q j →
      s = r ∧ ∃ σ : Fin s ≃ Fin r, ∀ j, mu j = lam (σ j) ∧ Q j = P (σ j)

/-- The projection of `v` is the only point `x` of `U` with `v - x` perpendicular to `U`. -/
lemma IsProjOnto.eq {Q : End K V} {U : Submodule K V} (h : IsProjOnto Q U) {v x : V}
    (hx : x ∈ U) (hv : v - x ∈ perp U) : Q v = x :=
  (foot_nearest hx hv).2 _ (h v).1 ((foot_nearest (h v).1 (h v).2).1 x hx)

/-- This is the projection of lin.nearest.projection: `Qv = ∑ ⟨v, e_i⟩ e_i` for every orthonormal
basis `e₁, …, e_k` of `U`. -/
lemma isProjOnto_iff {Q : End K V} {U : Submodule K V} {k : ℕ} {e : Fin k → V}
    (h : IsOrthonormalBasis U e) : IsProjOnto Q U ↔ ∀ v, Q v = P K e v :=
  ⟨fun hQ v => hQ.eq (P_mem h v) (sub_P_mem h v),
    fun hQ v => by rw [hQ v]; exact ⟨P_mem h v, sub_P_mem h v⟩⟩

lemma IsProjOnto.fix {Q : End K V} {U : Submodule K V} (h : IsProjOnto Q U) {u : V} (hu : u ∈ U) :
    Q u = u := h.eq hu (by rw [sub_self]; exact zero_mem _)

lemma exists_proj [FiniteDimensional K V] (U : Submodule K V) :
    ∃ Q : End K V, IsProjOnto Q U := by
  obtain ⟨e, he⟩ := exists_basis U
  exact ⟨PLin K e, (isProjOnto_iff he).mpr fun _ => rfl⟩

end Definitions

section Basis
variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
  {ι : Type*} [Fintype ι] {T : End K V} (b : OrthonormalBasis ι K V) {c : ι → K}
  (hb : ∀ e, T (b e) = c e • b e)
include hb

/-- Step 1: comparing coefficients in `Tv = zv`. -/
lemma coefficient {z : K} {v : V} (hv : T v = z • v) {e : ι} (he : c e ≠ z) :
    b.toBasis.repr v e = 0 := by
  have h1 : T v = ∑ i, (b.toBasis.repr v i * c i) • b.toBasis i := by
    conv_lhs => rw [← b.toBasis.sum_repr v, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, b.coe_toBasis, hb, smul_smul]
  have h2 : b.toBasis.repr (T v) e = b.toBasis.repr v e * c e := by
    rw [h1, b.toBasis.repr_sum_self]
  rw [hv, map_smul, smul_apply, smul_eq_mul, mul_comm] at h2
  have h3 : b.toBasis.repr v e * (c e - z) = 0 := by rw [mul_sub, ← h2, sub_self]
  exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr he)

/-- Step 1: the vectors of the basis with the eigenvalue `z` span the eigenspace. -/
lemma eigenspace_eq_span (z : K) : End.eigenspace T z = span K (b '' {e | c e = z}) := by
  refine le_antisymm (fun v hv => ?_) (span_le.mpr ?_)
  · rw [← b.toBasis.sum_repr v]
    refine sum_mem fun e _ => ?_
    by_cases he : c e = z
    · exact smul_mem _ _ (subset_span ⟨e, he, by rw [b.coe_toBasis]⟩)
    · rw [coefficient b hb (End.mem_eigenspace_iff.mp hv) he, zero_smul]
      exact zero_mem _
  · rintro _ ⟨e, rfl, rfl⟩
    exact End.mem_eigenspace_iff.mpr (hb e)

/-- Step 1: the projection keeps the basis vectors with its eigenvalue and sends the others to `0`,
because they are perpendicular to the eigenspace. -/
lemma proj_basis [DecidableEq K] {Q : End K V} {z : K} (hQ : IsProjOnto Q (End.eigenspace T z))
    (e : ι) : Q (b e) = if c e = z then b e else 0 := by
  split_ifs with he
  · exact hQ.fix (End.mem_eigenspace_iff.mpr (he ▸ hb e))
  · refine hQ.eq (zero_mem _) ?_
    rw [sub_zero, eigenspace_eq_span b hb]
    intro u hu
    refine br_swap ?_
    induction hu using span_induction with
    | mem x hx =>
      obtain ⟨e', he', rfl⟩ := hx
      exact b.orthonormal.2 fun h => he (h ▸ he')
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [br_add, hx, hy, add_zero]
    | smul a x _ hx => rw [br_smul, hx, mul_zero]

lemma eigenvalue_basis (e : ι) : T.HasEigenvalue (c e) :=
  End.hasEigenvalue_of_hasEigenvector
    ⟨End.mem_eigenspace_iff.mpr (hb e), b.orthonormal.ne_zero e⟩

/-- Every eigenvalue belongs to a vector of the basis. -/
lemma eigenvalue_iff (z : K) : T.HasEigenvalue z ↔ ∃ e, c e = z := by
  refine ⟨fun h => ?_, fun ⟨e, he⟩ => he ▸ eigenvalue_basis b hb e⟩
  obtain ⟨v, hv, hv0⟩ := h.exists_hasEigenvector
  by_contra hne
  push Not at hne
  refine hv0 (b.toBasis.repr.map_eq_zero_iff.mp (Finsupp.ext fun e => ?_))
  exact coefficient b hb (End.mem_eigenspace_iff.mp hv) (hne e)

variable {r : ℕ} {lam : Fin r → K} {P : Fin r → End K V} (hl : AreEigenvalues T lam)
  (hP : ∀ i, IsProjOnto (P i) (End.eigenspace T (lam i)))
include hl hP

/-- Step 1: for `Te = λ_j e` we have `P_j e = e`, and `P_i e = 0` for `i ≠ j`. -/
lemma on_basis (e : ι) : ∃ j, c e = lam j ∧ P j (b e) = b e ∧ ∀ i, i ≠ j → P i (b e) = 0 := by
  classical
  obtain ⟨j, hj⟩ := (hl.2 _).mp (eigenvalue_basis b hb e)
  refine ⟨j, hj.symm, ?_, fun i hi => ?_⟩
  · rw [proj_basis b hb (hP j), ite_eq_left hj.symm]
  · rw [proj_basis b hb (hP i), ite_eq_right fun h => hi (hl.1 (h.symm.trans hj.symm))]

omit hb hl hP in
/-- A combination of the `P_i` sends `e` to the multiple with the coefficient of its `P_j`. -/
lemma combination (a : Fin r → K) {e : ι} {j : Fin r} (h1 : P j (b e) = b e)
    (h2 : ∀ i, i ≠ j → P i (b e) = 0) : (∑ i, a i • P i) (b e) = a j • b e := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [LinearMap.smul_apply, h1]
  · intro i _ hi
    rw [LinearMap.smul_apply, h2 i hi, smul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- Step 2: the equations in (a), checked on the basis. -/
lemma sums : ∑ i, P i = 1 ∧ (∀ i j, i ≠ j → P i * P j = 0) ∧ T = ∑ i, lam i • P i := by
  refine ⟨b.toBasis.ext fun e => ?_, fun i k hik => b.toBasis.ext fun e => ?_,
    b.toBasis.ext fun e => ?_⟩ <;> rw [b.coe_toBasis] <;>
    obtain ⟨j, hj, h1, h2⟩ := on_basis b hb hl hP e
  · simpa using combination b (fun _ => 1) h1 h2
  · rw [mul_apply_eq_comp, LinearMap.zero_apply]
    by_cases hk : k = j
    · rw [hk, h1, h2 i (hk ▸ hik)]
    · rw [h2 k hk, map_zero]
  · rw [combination b lam h1 h2, hb, hj]

/-- Step 3: `p(T)e = p(λ_j)e`. -/
lemma polynomial (p : K[X]) : aeval T p = ∑ i, p.eval (lam i) • P i := by
  refine b.toBasis.ext fun e => ?_
  rw [b.coe_toBasis]
  obtain ⟨j, hj, h1, h2⟩ := on_basis b hb hl hP e
  rw [combination b _ h1 h2, ← hj]
  exact End.aeval_apply_of_hasEigenvector
    ⟨End.mem_eigenspace_iff.mpr (hb e), b.orthonormal.ne_zero e⟩

/-- Step 3: the product of the factors `(t - λ_k)/(λ_i - λ_k)` over `k ≠ i` gives `P_i`. -/
lemma projection_polynomial (i : Fin r) :
    P i = aeval T (∏ k ∈ Finset.univ.erase i, C (lam i - lam k)⁻¹ * (X - C (lam k))) := by
  rw [polynomial b hb hl hP, Finset.sum_eq_single i]
  · rw [eval_prod, Finset.prod_eq_one, one_smul]
    intro k hk
    rw [eval_mul, eval_C, eval_sub, eval_X, eval_C]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hk (hl.1 h).symm)
  · intro m _ hm
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩), zero_smul]
    simp
  · exact fun h => absurd (Finset.mem_univ i) h

end Basis

section Uniqueness
variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V] {T : End K V}
  {s : ℕ} {mu : Fin s → K} {Q : Fin s → End K V} (hQ : ∀ j, ∃ U, IsProjOnto (Q j) U)
  (one : ∑ j, Q j = 1) (zero : ∀ i j, i ≠ j → Q i * Q j = 0) (hT : T = ∑ j, mu j • Q j)
include hQ zero hT

omit hT zero in
lemma idempotent (j : Fin s) (v : V) : Q j (Q j v) = Q j v := by
  obtain ⟨U, hU⟩ := hQ j
  exact hU.fix (hU v).1

/-- Step 4: `Q_j T = μ_j Q_j`. -/
lemma left_mul (j : Fin s) (v : V) : Q j (T v) = mu j • Q j v := by
  rw [hT, LinearMap.sum_apply, map_sum, Finset.sum_eq_single j]
  · rw [LinearMap.smul_apply, map_smul, idempotent hQ]
  · intro i _ hi
    rw [LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp, zero j i hi.symm, LinearMap.zero_apply,
      smul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- Step 4: `T Q_j = μ_j Q_j`. -/
lemma right_mul (j : Fin s) (v : V) : T (Q j v) = mu j • Q j v := by
  rw [hT, LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [LinearMap.smul_apply, idempotent hQ]
  · intro i _ hi
    rw [LinearMap.smul_apply, ← mul_apply_eq_comp, zero i j hi, LinearMap.zero_apply, smul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

variable (inj : Function.Injective mu)
include one inj

/-- Step 4: if `v ≠ 0` and `Tv = zv`, then `z` is some `μ_j`, and `v = Q_j v`. -/
lemma eigenvector {z : K} {v : V} (hv0 : v ≠ 0) (hv : T v = z • v) :
    ∃ j, mu j = z ∧ v = Q j v := by
  have total : ∑ k, Q k v = v := by rw [← LinearMap.sum_apply, one, one_apply_eq_self]
  have num (k) (hk : Q k v ≠ 0) : mu k = z := by
    have h := left_mul hQ zero hT k v
    rw [hv, map_smul] at h
    exact (smul_left_injective K hk h).symm
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (total.trans_ne hv0)
  refine ⟨j, num j hj, ?_⟩
  conv_lhs => rw [← total]
  refine Finset.sum_eq_single j (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ j) h
  by_contra hne
  exact hk (inj ((num k hne).trans (num j hj).symm))

/-- Step 4: the `μ_j` are the eigenvalues. -/
lemma mu_eigenvalues (ne : ∀ j, Q j ≠ 0) : AreEigenvalues T mu := by
  refine ⟨inj, fun z => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨v, hv, hv0⟩ := h.exists_hasEigenvector
    obtain ⟨j, hj, -⟩ := eigenvector hQ one zero hT inj hv0 (End.mem_eigenspace_iff.mp hv)
    exact ⟨j, hj⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, Q j v ≠ 0 := by
      by_contra h
      push Not at h
      exact ne j (LinearMap.ext h)
    exact End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.mpr (right_mul hQ zero hT j v), hv⟩

/-- Step 4: `Q_j` is the orthogonal projection onto the eigenspace of `μ_j`. -/
lemma Q_onto (j : Fin s) : IsProjOnto (Q j) (End.eigenspace T (mu j)) := by
  intro v
  refine ⟨End.mem_eigenspace_iff.mpr (right_mul hQ zero hT j v), fun w hw => ?_⟩
  obtain ⟨U, hU⟩ := hQ j
  refine (hU v).2 w ?_
  by_cases hw0 : w = 0
  · rw [hw0]; exact zero_mem _
  · obtain ⟨k, hk, hkw⟩ := eigenvector hQ one zero hT inj hw0 (End.mem_eigenspace_iff.mp hw)
    rw [inj hk] at hkw
    rw [hkw]
    exact (hU w).1

end Uniqueness

/-- Two lists of the same different numbers differ by a renumbering. -/
lemma renumber {K : Type*} {r s : ℕ} {lam : Fin r → K} {mu : Fin s → K}
    (hl : Function.Injective lam) (hm : Function.Injective mu)
    (h : ∀ z, (∃ j, mu j = z) ↔ ∃ i, lam i = z) :
    s = r ∧ ∃ σ : Fin s ≃ Fin r, ∀ j, mu j = lam (σ j) := by
  choose f hf using fun j => (h (mu j)).mp ⟨j, rfl⟩
  choose g hg using fun i => (h (lam i)).mpr ⟨i, rfl⟩
  let σ : Fin s ≃ Fin r := ⟨f, g, fun j => hm (by rw [hg, hf]), fun i => hl (by rw [hf, hg])⟩
  exact ⟨by simpa using Fintype.card_congr σ, σ, fun j => (hf j).symm⟩

/-- Steps 1 to 4 for an operator with an orthonormal basis of eigenvectors. -/
theorem of_basis {K V : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
    [FiniteDimensional K V] {n : ℕ} (T : End K V)
    (h : ∃ b : OrthonormalBasis (Fin n) K V, ∀ e, ∃ z : K, T (b e) = z • b e) :
    Decomposes T := by
  classical
  obtain ⟨b, h⟩ := h
  choose c hb using h
  constructor
  · let S := Finset.univ.image c
    choose P hP using fun i : Fin S.card =>
      exists_proj (End.eigenspace T (S.equivFin.symm i : K))
    refine ⟨S.card, fun i => S.equivFin.symm i, P, ⟨?_, fun z => ?_⟩, hP⟩
    · exact Subtype.val_injective.comp S.equivFin.symm.injective
    · rw [eigenvalue_iff b hb]
      constructor
      · intro ⟨e, he⟩
        exact ⟨S.equivFin ⟨z, Finset.mem_image.mpr ⟨e, Finset.mem_univ e, he⟩⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨e, -, he⟩ := Finset.mem_image.mp (S.equivFin.symm i).2
        exact ⟨e, he⟩
  · intro r lam P hl hP
    refine ⟨sums b hb hl hP, ⟨polynomial b hb hl hP,
      fun i => ⟨_, projection_polynomial b hb hl hP i⟩⟩, ?_⟩
    intro s mu Q hQ ne one zero inj hT
    have hm := mu_eigenvalues hQ one zero hT inj ne
    obtain ⟨hsr, σ, hσ⟩ := renumber hl.1 inj fun z => (hm.2 z).symm.trans (hl.2 z)
    refine ⟨hsr, σ, fun j => ⟨hσ j, LinearMap.ext fun v => ?_⟩⟩
    have h1 := hP (σ j) v
    rw [← hσ j] at h1
    exact (Q_onto hQ one zero hT inj j).eq h1.1 h1.2

/-- lin.spectral.decomposition.proof: parts (a), (b), (c), first for a self-adjoint operator over
`ℝ` or `ℂ`, then for a normal operator over `ℂ`, on a space of finite dimension. -/
theorem decomposition :
    (∀ (K V : Type*) [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
      [FiniteDimensional K V] (T : End K V),
      (∀ v w, br K (T v) w = br K v (T w)) → Decomposes T) ∧
    (∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (T : End ℂ V), LinearMap.adjoint T * T = T * LinearMap.adjoint T → Decomposes T) := by
  refine ⟨fun K V _ _ _ _ T hT => ?_, fun V _ _ _ T hT => ?_⟩
  · have hs : T.IsSymmetric := fun v w => (hT w v).symm
    exact of_basis T ⟨hs.eigenvectorBasis rfl, fun e => ⟨_, hs.apply_eigenvectorBasis rfl e⟩⟩
  · exact of_basis T (Arche.Channels.orthonormal T hT)

end Arche.Lessons.First.L2Spectral.Decomposition
