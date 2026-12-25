import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.PointLinePlane.Claim2

open Polynomial Module

/-!
Certificate for the claim `m2` of `dev.lin.invariant.flag.point-line-plane`, stated in the section
"One step at a time".

The proof goes from the top of the flag down: an operator with an eigenvalue `c` maps the space
into itself with `T - c` not onto, a hyperplane that contains the image of `T - c` is invariant,
and any vector outside it can be the last vector of the basis.
-/

/-- In the basis `b` the matrix of `T` has only zeros below the diagonal. -/
def Triangular {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (T : V →ₗ[K] V) (b : Basis (Fin n) K V) : Prop :=
  ∀ i j : Fin n, j < i → LinearMap.toMatrix b b T i j = 0

/-- An operator that is sent to 0 by a product of linear factors has a triangular matrix in some
basis. -/
theorem exists_triangular {K : Type*} [Field K] {p : K[X]} (hp : p.Splits) (hp0 : p ≠ 0) (n : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : V →ₗ[K] V),
      finrank K V = n → aeval T p = 0 → ∃ b : Basis (Fin n) K V, Triangular T b := by
  induction n with
  | zero =>
    intro V _ _ _ T hn _
    exact ⟨finBasisOfFinrankEq K V hn, fun i => i.elim0⟩
  | succ n ih =>
    intro V _ _ _ T hn hT
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    -- an eigenvalue
    have hm : (minpoly K T).Splits := hp.of_dvd hp0 (minpoly.dvd K T hT)
    obtain ⟨c, hc⟩ := hm.exists_eval_eq_zero
      (minpoly.degree_pos (Algebra.IsIntegral.isIntegral T)).ne'
    have hev : Module.End.HasEigenvalue T c := Module.End.hasEigenvalue_of_isRoot hc
    -- the image of `T - c` is not the whole space
    have hr : LinearMap.range (T - algebraMap K (Module.End K V) c) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      have hk := (LinearMap.ker_eq_bot_iff_range_eq_top).2 h
      obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
      have : v ∈ LinearMap.ker (T - algebraMap K (Module.End K V) c) := by
        simp [LinearMap.mem_ker, hv.apply_eq_smul]
      rw [hk] at this
      exact hv.2 (by simpa using this)
    -- a hyperplane that contains it
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hr
    let W := LinearMap.ker φ
    have hTW : ∀ w ∈ W, T w ∈ W := by
      intro w hw
      have h1 : (T - algebraMap K (Module.End K V) c) w ∈ W := hφ ⟨w, rfl⟩
      have h2 := W.add_mem h1 (W.smul_mem c hw)
      simpa using h2
    have hWn : finrank K W = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective hφ0), finrank_top, finrank_self] at h1
      change 1 + finrank K W = _ at h1
      omega
    have hTr : aeval (T.restrict hTW) p = 0 := by
      ext w
      have h1 : ∀ q : K[X], ((aeval (T.restrict hTW) q w : W) : V) = aeval T q w := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q r hq hr => simp [hq, hr]
        | monomial k a =>
          simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
            Submodule.coe_smul]
          rw [Module.End.pow_restrict _ ]
          rfl
      rw [h1, hT]
      rfl
    obtain ⟨b, hb⟩ := ih (T.restrict hTW) hWn hTr
    obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ0 (LinearMap.ext h)
    let b' : Basis (Fin (n + 1)) K V := Basis.mkFinSnoc b y
      (fun a x hx h => by
        have h1 := congrArg φ h
        have h2 : φ x = 0 := hx
        simpa [h2, hy] using h1)
      (fun z => ⟨-(φ z / φ y), by
        change φ _ = 0
        simp [hy]⟩)
    have hb' : (b' : Fin (n + 1) → V) = Fin.snoc (Subtype.val ∘ b) y := Basis.coe_mkFinSnoc _ _ _ _
    refine ⟨b', fun i j hij => ?_⟩
    have hj : j ≠ Fin.last n := (lt_of_lt_of_le hij (Fin.le_last i)).ne
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    -- the column of a vector of the hyperplane
    have hcol : T (b' j.castSucc) =
        ∑ k, LinearMap.toMatrix b b (T.restrict hTW) k j • b' k.castSucc := by
      have h1 : ((T.restrict hTW (b j) : W) : V) = T (b j) := rfl
      have h2 := congrArg W.subtype (b.sum_repr (T.restrict hTW (b j)))
      rw [map_sum] at h2
      simp only [hb', Fin.snoc_castSucc, Function.comp_apply, LinearMap.toMatrix_apply]
      rw [← h1]
      exact h2.symm
    rw [LinearMap.toMatrix_apply, hcol]
    change b'.coord i _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hk
    · subst hk
      rw [hb k j (by simpa using hij), zero_mul]
    · exact mul_zero _

/-- There is a basis with a triangular matrix exactly if the characteristic polynomial is a product
of factors `t - c` with `c` in the field. -/
theorem triangular_iff (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) :
    (∃ b : Basis (Fin (finrank K V)) K V, Triangular T b) ↔
      ∃ c : Multiset K, T.charpoly = (c.map fun a => X - C a).prod := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨Finset.univ.val.map fun i => LinearMap.toMatrix b b T i i, ?_⟩
    rw [← LinearMap.charpoly_toMatrix T b,
      Matrix.charpoly_of_isUpperTriangular _ (fun i j hij => hb i j hij), Multiset.map_map]
    rfl
  · rintro ⟨c, hc⟩
    refine exists_triangular (p := T.charpoly) ?_ T.charpoly_monic.ne_zero _ T rfl
      T.aeval_self_charpoly
    rw [splits_iff_exists_multiset]
    exact ⟨c, by rw [T.charpoly_monic.leadingCoeff, C_1, one_mul, hc]⟩

/-- The quarter turn of the real plane, `(x, y) ↦ (y, -x)`. -/
def quarterTurn : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (v.2, -v.1)
  map_add' v w := by ext <;> simp [add_comm]
  map_smul' c v := by ext <;> simp

/-- The claim `m2`. -/
theorem certificate :
    -- a triangular matrix exists exactly if the characteristic polynomial is a product of factors
    -- `t - c` with `c` in the field
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T : V →ₗ[K] V),
      (∃ b : Basis (Fin (finrank K V)) K V, Triangular T b) ↔
        ∃ c : Multiset K, T.charpoly = (c.map fun a => X - C a).prod) ∧
    -- the quarter turn has no such basis, and its polynomial `t^2 + 1` is no such product
    (¬ ∃ b : Basis (Fin 2) ℝ (ℝ × ℝ), Triangular quarterTurn b) ∧
    quarterTurn.charpoly = X ^ 2 + 1 ∧
    ¬ ∃ c : Multiset ℝ, quarterTurn.charpoly = (c.map fun a => X - C a).prod := by
  have hturn : ¬ ∃ b : Basis (Fin 2) ℝ (ℝ × ℝ), Triangular quarterTurn b := by
    rintro ⟨b, hb⟩
    have h := b.sum_repr (quarterTurn (b 0))
    have h10 := hb 1 0 (by decide)
    rw [LinearMap.toMatrix_apply] at h10
    rw [Fin.sum_univ_two, h10, zero_smul, add_zero] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [quarterTurn, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h1 h2
    set c := b.repr ((b 0).2, -(b 0).1) 0
    have h3 : (b 0).1 ^ 2 + (b 0).2 ^ 2 = 0 := by linear_combination (b 0).1 * h2 - (b 0).2 * h1
    apply b.ne_zero 0
    ext
    · change (b 0).1 = 0
      nlinarith [sq_nonneg (b 0).1, sq_nonneg (b 0).2]
    · change (b 0).2 = 0
      nlinarith [sq_nonneg (b 0).1, sq_nonneg (b 0).2]
  have hfin : finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine ⟨triangular_iff, hturn, ?_, fun h => ?_⟩
  · rw [← LinearMap.charpoly_toMatrix quarterTurn (Basis.finTwoProd ℝ)]
    have : LinearMap.toMatrix (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) quarterTurn =
        !![0, 1; -1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, quarterTurn]
    rw [this, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    simp
    ring
  · have h1 := (triangular_iff ℝ (ℝ × ℝ) quarterTurn).2 h
    rw [hfin] at h1
    exact hturn h1

end Arche.Developments.PointLinePlane.Claim2
