import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Tactic

/-! Eigenvectors and small invariant subspaces from the first relation between the images of a vector,
and two refuted claims. -/

namespace Arche.Lessons.First.L2Invariant.Existence
open Polynomial Module Module.End

section Relation
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Step 1 of both proofs. The `n + 1` vectors `v, Tv, …, Tⁿv` are dependent, and the relation is a
polynomial that is not constant. -/
lemma relation [FiniteDimensional K V] (T : End K V) {v : V} (hv : v ≠ 0) :
    ∃ f : K[X], 1 ≤ f.natDegree ∧ aeval T f v = 0 := by
  have dependent : ¬LinearIndependent K fun i : Fin (finrank K V + 1) => (T ^ (i : ℕ)) v := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨a, sum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp dependent
  let f : K[X] := ∑ j : Fin (finrank K V + 1), monomial (j : ℕ) (a j)
  have value : aeval T f v = 0 := by
    rw [← sum]
    simp [f, aeval_monomial, LinearMap.sum_apply]
  have nonzero : f ≠ 0 := by
    intro h
    apply hi
    have := congrArg (fun g : K[X] => g.coeff i) h
    simpa [f, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj] using this
  refine ⟨f, ?_, value⟩
  by_contra constant
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (by omega : f.natDegree = 0)
  rw [← hc, aeval_C, algebraMap_end_apply] at value
  rcases smul_eq_zero.mp value with h | h
  · exact nonzero (by rw [← hc, h, C_0])
  · exact hv h

/-- Take the factors off one at a time, beginning with the last. One of them sends a nonzero vector
to zero. -/
lemma last_nonzero (L : List K[X]) {v : V} (T : End K V) (hv : v ≠ 0)
    (h : (L.map (aeval T)).prod v = 0) : ∃ p ∈ L, ∃ w : V, w ≠ 0 ∧ aeval T p w = 0 := by
  induction L with
  | nil => exact absurd (by simpa using h) hv
  | cons p L ih =>
    by_cases rest : (L.map (aeval T)).prod v = 0
    · obtain ⟨q, hq, w, hw⟩ := ih rest
      exact ⟨q, List.mem_cons_of_mem _ hq, w, hw⟩
    · exact ⟨p, List.mem_cons_self, _, rest, by simpa using h⟩

/-- Putting `T` into a product with a constant in front, and dropping the constant. -/
lemma drop_constant (T : End K V) {f : K[X]} {c : K} (hc : c ≠ 0) {L : List K[X]}
    (hf : f = C c * L.prod) {v : V} (h : aeval T f v = 0) : (L.map (aeval T)).prod v = 0 := by
  rw [hf, map_mul, aeval_C, map_list_prod, mul_apply_eq_comp, algebraMap_end_apply] at h
  exact (smul_eq_zero.mp h).resolve_left hc

/-- Certifies grp.linear.eigenvalue-over-algebraically-closed-field.proof-first-relation. -/
theorem first_relation [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V] (T : End K V) :
    ∃ μ : K, T.HasEigenvalue μ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  -- Step 1
  obtain ⟨f, degree, value⟩ := relation T hv
  -- Step 2
  let L : List K[X] := f.roots.toList.map fun a => X - C a
  have factors : f = C f.leadingCoeff * L.prod := by
    have h := (IsAlgClosed.splits f).eq_prod_roots
    rwa [← Multiset.coe_toList f.roots, Multiset.map_coe, Multiset.prod_coe] at h
  have hc : f.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_ne_zero]
    rintro rfl
    simp at degree
  -- Step 3
  obtain ⟨p, hp, w, hw, zero⟩ := last_nonzero L T hv (drop_constant T hc factors value)
  obtain ⟨μ, -, rfl⟩ := List.mem_map.mp hp
  refine ⟨μ, hasEigenvalue_of_hasEigenvector (x := w) ⟨mem_eigenspace_iff.mpr ?_, hw⟩⟩
  simpa [sub_eq_zero] using zero

end Relation

section Real

/-- Over the real numbers a nonzero polynomial is a constant times a product of monic factors of
degree 1 and 2. A complex root gives the factor: a real root `z` gives `t - z`, and a root that is not
real gives `(t - z)(t - z̄)`. -/
lemma real_factors (d : ℕ) : ∀ f : ℝ[X], f ≠ 0 → f.natDegree = d → ∃ (c : ℝ) (L : List ℝ[X]), c ≠ 0 ∧
    (∀ p ∈ L, p.Monic ∧ (p.natDegree = 1 ∨ p.natDegree = 2)) ∧ f = C c * L.prod := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro f hf hd
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hd
      exact ⟨c, [], by simpa using hf, by simp, by simp⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f (by
      rw [degree_eq_natDegree hf]; exact_mod_cast (by omega : f.natDegree ≠ 0))
    have factor : ∃ p : ℝ[X], p.Monic ∧ (p.natDegree = 1 ∨ p.natDegree = 2) ∧ p ∣ f := by
      by_cases real : z.im = 0
      · refine ⟨X - C z.re, monic_X_sub_C _, .inl (natDegree_X_sub_C _), dvd_iff_isRoot.mpr ?_⟩
        have hre : z = algebraMap ℝ ℂ z.re := Complex.ext (by simp) (by simp [real])
        rw [hre, aeval_algebraMap_apply] at hz
        simpa using hz
      · let q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
        have deg : q.natDegree = 2 := by simp only [q]; compute_degree!
        refine ⟨q, ?_, .inr deg, ?_⟩
        · rw [Monic, leadingCoeff, deg]; simp only [q, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
        · have pair : q.map (algebraMap ℝ ℂ) =
              (X - C z) * (X - C ((starRingEnd ℂ) z)) := by
            have s : z + (starRingEnd ℂ) z = ((2 * z.re : ℝ) : ℂ) := Complex.add_conj z
            have m : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have expand : (X - C z) * (X - C ((starRingEnd ℂ) z)) =
                X ^ 2 - C (z + (starRingEnd ℂ) z) * X + C (z * (starRingEnd ℂ) z) := by
              simp only [map_add, map_mul]; ring
            rw [expand, s, m]
            simp [q]
          have conj_root : aeval ((starRingEnd ℂ) z) f = 0 := by rw [aeval_conj, hz, map_zero]
          rw [← map_dvd_map' (algebraMap ℝ ℂ), pair]
          refine IsCoprime.mul_dvd (isCoprime_X_sub_C_of_isUnit_sub ?_) ?_ ?_
          · refine (sub_ne_zero.mpr fun h => real ?_).isUnit
            exact Complex.conj_eq_iff_im.mp h.symm
          · exact dvd_iff_isRoot.mpr (by simpa [IsRoot, eval_map_algebraMap] using hz)
          · exact dvd_iff_isRoot.mpr (by simpa [IsRoot, eval_map_algebraMap] using conj_root)
    obtain ⟨p, monic, degree, g, rfl⟩ := factor
    have hg : g ≠ 0 := right_ne_zero_of_mul hf
    rw [natDegree_mul monic.ne_zero hg] at hd
    obtain ⟨c, L, hc, hL, hgL⟩ := ih g.natDegree (by omega) g hg rfl
    refine ⟨c, p :: L, hc, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨monic, degree⟩
      · exact hL q hq
    · rw [hgL, List.prod_cons]; ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Step 3. A factor of degree 1 or 2 that kills `w ≠ 0` gives an invariant line or plane. -/
lemma line_or_plane (T : End ℝ V) {p : ℝ[X]} (monic : p.Monic)
    (degree : p.natDegree = 1 ∨ p.natDegree = 2) {w : V} (hw : w ≠ 0) (h : aeval T p w = 0) :
    ∃ U : Submodule ℝ V, U ≤ Submodule.span ℝ {w, T w} ∧ (∀ u ∈ U, T u ∈ U) ∧
      (finrank ℝ U = 1 ∨ finrank ℝ U = 2) := by
  rcases degree with degree | degree
  · have form : p = X + C (p.coeff 0) := monic.eq_X_add_C degree
    have eigen : T w = (-p.coeff 0) • w := by
      rw [form] at h
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      simpa using h
    refine ⟨Submodule.span ℝ {w}, Submodule.span_mono (by simp), ?_, .inl (finrank_span_singleton hw)⟩
    intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, eigen]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
  · have form : p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
      have lead : p.coeff 2 = 1 := by rw [← degree]; exact monic
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow, degree]
      simp [Finset.sum_range_succ, lead]
      ring
    have second : T (T w) = -p.coeff 1 • T w - p.coeff 0 • w := by
      rw [form] at h
      have h' : T (T w) + p.coeff 1 • T w + p.coeff 0 • w = 0 := by simpa [pow_two] using h
      rw [← sub_eq_zero, ← h']
      module
    refine ⟨Submodule.span ℝ {w, T w}, le_rfl, ?_, ?_⟩
    · intro u hu
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
      refine Submodule.mem_span_pair.mpr ⟨-(b * p.coeff 0), a - b * p.coeff 1, ?_⟩
      rw [map_add, map_smul, map_smul, second]
      module
    · have upper : finrank ℝ (Submodule.span ℝ {w, T w}) ≤ 2 := by
        classical
        refine (finrank_span_le_card _).trans ?_
        simpa using Finset.card_le_two (a := w) (b := T w)
      have lower : 0 < finrank ℝ (Submodule.span ℝ {w, T w}) := by
        have : Nontrivial (Submodule.span ℝ {w, T w}) :=
          ⟨⟨w, Submodule.subset_span (by simp)⟩, 0, fun e => hw (congrArg Subtype.val e)⟩
        exact finrank_pos
      omega

/-- Step 4, the analysis: a monic real polynomial of odd degree is positive far to the right and
negative far to the left, so it has a root. -/
lemma odd_root {f : ℝ[X]} (monic : f.Monic) (odd : Odd f.natDegree) : ∃ x, f.IsRoot x := by
  have right : ∃ x, 0 ≤ f.eval x :=
    ((f.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp odd.pos)
      (by rw [monic.leadingCoeff]; exact zero_le_one)).eventually_ge_atTop 0).exists
  have left : ∃ x, f.eval x ≤ 0 := by
    let g : ℝ[X] := -f.comp (-X)
    have deg : g.natDegree = f.natDegree := by simp [g, natDegree_comp]
    have lead : g.leadingCoeff = 1 := by
      simp only [g, leadingCoeff_neg]
      rw [leadingCoeff_comp (by simp)]
      simp [monic.leadingCoeff, odd.neg_one_pow]
    obtain ⟨x, hx⟩ := ((g.tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.mp (deg ▸ odd.pos))
      (by rw [lead]; exact zero_le_one)).eventually_ge_atTop 0).exists
    exact ⟨-x, by simpa [g] using hx⟩
  exact mem_range_of_exists_le_of_exists_ge f.continuous left right

/-- Certifies lin.invariant.real.proof: parts (a) and (b). -/
theorem real [Nontrivial V] (T : End ℝ V) :
    (∃ U : Submodule ℝ V, (finrank ℝ U = 1 ∨ finrank ℝ U = 2) ∧ ∀ u ∈ U, T u ∈ U) ∧
    (Odd (finrank ℝ V) → (∃ μ : ℝ, T.HasEigenvalue μ) ∧
      ∃ U : Submodule ℝ V, finrank ℝ U = 1 ∧ ∀ u ∈ U, T u ∈ U) := by
  constructor
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    -- Step 1
    obtain ⟨f, degree, value⟩ := relation T hv
    have hf : f ≠ 0 := by rintro rfl; simp at degree
    obtain ⟨c, L, hc, hL, factors⟩ := real_factors _ f hf rfl
    -- Step 2
    obtain ⟨p, hp, w, hw, zero⟩ := last_nonzero L T hv (drop_constant T hc factors value)
    -- Step 3
    obtain ⟨U, -, invariant, dim⟩ := line_or_plane T (hL p hp).1 (hL p hp).2 hw zero
    exact ⟨U, dim, invariant⟩
  · -- Step 4
    intro odd
    obtain ⟨μ, root⟩ := odd_root T.charpoly_monic (by rwa [T.charpoly_natDegree])
    have eigenvalue : T.HasEigenvalue μ := (hasEigenvalue_iff_isRoot_charpoly T μ).mpr root
    obtain ⟨w, hw⟩ := eigenvalue.exists_hasEigenvector
    refine ⟨⟨μ, eigenvalue⟩, Submodule.span ℝ {w}, finrank_span_singleton hw.2, ?_⟩
    intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, hw.apply_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))

end Real

/-- `T(f) = t f` on the complex polynomials. -/
noncomputable def timesVariable : End ℂ ℂ[X] := LinearMap.mulLeft ℂ X

/-- Certifies lin.invariant.false-everywhere.witness, with the claim refuted, the reason why the
argument breaks, and the claim that is true. -/
theorem false_everywhere :
    (∀ (f : ℂ[X]) (μ : ℂ), f ≠ 0 → timesVariable f ≠ μ • f) ∧
    (¬∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Nontrivial V] (T : End ℂ V),
      ∃ (μ : ℂ) (v : V), T.HasEigenvector μ v) ∧
    LinearIndependent ℂ (fun i : ℕ => (timesVariable ^ i) 1) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : End ℂ V) (v : V),
      ¬LinearIndependent ℂ fun i : ℕ => (T ^ i) v) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (T : End ℂ V),
      ∃ (μ : ℂ) (v : V), T.HasEigenvector μ v := by
  have never : ∀ (f : ℂ[X]) (μ : ℂ), f ≠ 0 → timesVariable f ≠ μ • f := by
    intro f μ hf h
    have greater : f.natDegree < (timesVariable f).natDegree := by
      change _ < (X * f).natDegree
      rw [natDegree_X_mul hf]
      exact Nat.lt_succ_self _
    rw [h] at greater
    exact absurd (natDegree_smul_le μ f) (not_le.mpr greater)
  refine ⟨never, ?_, ?_, ?_, ?_⟩
  · intro claim
    obtain ⟨μ, f, hf⟩ := claim ℂ[X] timesVariable
    exact never f μ hf.2 hf.apply_eq_smul
  · have powers : (fun i : ℕ => (timesVariable ^ i) 1) = fun i => (X : ℂ[X]) ^ i := by
      funext i
      simp [timesVariable, LinearMap.pow_mulLeft]
    rw [powers]
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using
      (basisMonomials ℂ).linearIndependent
  · intro V _ _ _ T v h
    exact Module.Finite.not_linearIndependent_of_infinite _ h
  · intro V _ _ _ _ T
    obtain ⟨μ, h⟩ := first_relation T
    exact ⟨μ, h.exists_hasEigenvector⟩

section Sum
variable (K : Type*) [Field K]

/-- `S(x, y) = (y, 0)`. -/
def S : End K (K × K) := (LinearMap.snd K K K).prod 0
/-- `T(x, y) = (0, x)`. -/
def T : End K (K × K) := LinearMap.prod 0 (LinearMap.fst K K K)

/-- Certifies lin.invariant.false-sum.witness over any field, with the claim refuted and the passage
"What is true". -/
theorem false_sum :
    (∀ x y : K, S K (x, y) = (y, 0) ∧ T K (x, y) = (0, x) ∧ (S K + T K) (x, y) = (y, x)) ∧
    (S K).HasEigenvector 0 (1, 0) ∧ (T K).HasEigenvector 0 (0, 1) ∧
    Function.Injective (S K + T K) ∧ ¬(S K + T K).HasEigenvalue (0 + 0) ∧
    (¬∀ (A B : End K (K × K)) (a b : K), A.HasEigenvalue a → B.HasEigenvalue b →
      (A + B).HasEigenvalue (a + b)) ∧
    -- a common eigenvector
    (∀ (V : Type*) [AddCommGroup V] [Module K V] (A B : End K V) (a b : K) (v : V),
      A.HasEigenvector a v → B.HasEigenvector b v → (A + B) v = (a + b) • v) ∧
    -- a common basis of eigenvectors
    (∀ (V ι : Type*) [AddCommGroup V] [Module K V] (A B : End K V) (e : Basis ι K V),
      (∀ i, (∃ a, A.HasEigenvector a (e i)) ∧ ∃ b, B.HasEigenvector b (e i)) →
      ∀ c, (A + B).HasEigenvalue c → ∃ a b, A.HasEigenvalue a ∧ B.HasEigenvalue b ∧ c = a + b) ∧
    -- even then not every sum occurs
    (∃ (A B : End K (K × K)) (e : Basis (Fin 2) K (K × K)),
      (∀ i, (∃ a, A.HasEigenvector a (e i)) ∧ ∃ b, B.HasEigenvector b (e i)) ∧
      ∃ a b, A.HasEigenvalue a ∧ B.HasEigenvalue b ∧ ¬(A + B).HasEigenvalue (a + b)) ∧
    -- traces
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (A B : End K V),
      LinearMap.trace K V (A + B) = LinearMap.trace K V A + LinearMap.trace K V B := by
  have hS : (S K).HasEigenvector 0 (1, 0) := ⟨mem_eigenspace_iff.mpr (by simp [S]), by simp⟩
  have hT : (T K).HasEigenvector 0 (0, 1) := ⟨mem_eigenspace_iff.mpr (by simp [T]), by simp⟩
  have swap : ∀ x y : K, (S K + T K) (x, y) = (y, x) := by simp [S, T]
  have injective : Function.Injective (S K + T K) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    rw [swap, swap] at h
    simp only [Prod.mk.injEq] at h ⊢
    exact h.symm
  have none : ¬(S K + T K).HasEigenvalue (0 + 0) := by
    intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine hv.2 (injective ?_)
    rw [hv.apply_eq_smul, map_zero, add_zero, zero_smul]
  refine ⟨fun x y => ⟨by simp [S], by simp [T], swap x y⟩, hS, hT, injective, none, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun claim => none (claim _ _ _ _ (hasEigenvalue_of_hasEigenvector hS)
      (hasEigenvalue_of_hasEigenvector hT))
  · intro V _ _ A B a b v ha hb
    rw [LinearMap.add_apply, ha.apply_eq_smul, hb.apply_eq_smul, add_smul]
  · intro V ι _ _ A B e he c hc
    choose a ha using fun i => (he i).1
    choose b hb using fun i => (he i).2
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    -- the coordinates of `(A + B) v` are those of `v` times the sums
    have coordinates : ∀ i, e.repr ((A + B) v) i = (a i + b i) * e.repr v i := by
      intro i
      have maps : (e.coord i) ∘ₗ (A + B) = (a i + b i : K) • e.coord i := by
        refine e.ext fun j => ?_
        rw [LinearMap.comp_apply, LinearMap.add_apply, (ha j).apply_eq_smul, (hb j).apply_eq_smul,
          ← add_smul]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij]
      simpa using LinearMap.congr_fun maps v
    obtain ⟨i, hi⟩ : ∃ i, e.repr v i ≠ 0 := by
      by_contra all
      push Not at all
      exact hv.2 (e.repr.map_eq_zero_iff.mp (Finsupp.ext all))
    refine ⟨a i, b i, hasEigenvalue_of_hasEigenvector (ha i), hasEigenvalue_of_hasEigenvector (hb i), ?_⟩
    have := coordinates i
    rw [hv.apply_eq_smul, map_smul, smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hi this
  · -- the two projections to the axes; their sum is the identity
    let A : End K (K × K) := (LinearMap.fst K K K).prod 0
    let B : End K (K × K) := LinearMap.prod 0 (LinearMap.snd K K K)
    have a₀ : A.HasEigenvector 1 (1, 0) := ⟨mem_eigenspace_iff.mpr (by simp [A]), by simp⟩
    have a₁ : A.HasEigenvector 0 (0, 1) := ⟨mem_eigenspace_iff.mpr (by simp [A]), by simp⟩
    have b₀ : B.HasEigenvector 0 (1, 0) := ⟨mem_eigenspace_iff.mpr (by simp [B]), by simp⟩
    have b₁ : B.HasEigenvector 1 (0, 1) := ⟨mem_eigenspace_iff.mpr (by simp [B]), by simp⟩
    refine ⟨A, B, Basis.finTwoProd K, ?_, 0, 0, hasEigenvalue_of_hasEigenvector a₁,
      hasEigenvalue_of_hasEigenvector b₀, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨⟨1, by simpa using a₀⟩, 0, by simpa using b₀⟩
      · exact ⟨⟨0, by simpa using a₁⟩, 1, by simpa using b₁⟩
    · intro h
      obtain ⟨v, hv⟩ := h.exists_hasEigenvector
      have identity : (A + B) v = v := by simp [A, B]
      exact hv.2 (by rw [← identity, hv.apply_eq_smul, add_zero, zero_smul])
  · intro V _ _ _ A B
    exact map_add _ A B

end Sum
end Arche.Lessons.First.L2Invariant.Existence
