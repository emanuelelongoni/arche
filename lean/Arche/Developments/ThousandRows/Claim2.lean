import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

namespace Arche.Developments.ThousandRows.Claim2

open Matrix Module

/-!
Certificate for the claim `m2` of `dev.lin.rank.rows.thousand-rows`, stated in the section
"The rows as measurements".

`A.mulVecLin` is the map `T(v) = A v`, and `T.dualMap` is the map that sends a functional `y` to the
functional `v ↦ y (T v)`.
-/

variable {K : Type*} [Field K] {m n : ℕ}

/-- A list `w` of `n` numbers, read as the functional `v ↦ w 1 * v 1 + ... + w n * v n`. -/
def functional (w : Fin n → K) : Dual K (Fin n → K) where
  toFun v := ∑ j, w j * v j
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- The dual map sends the functional with the coefficients `y` to the combination of the rows of
`A` with the coefficients `y`. -/
theorem dualMap_functional (A : Matrix (Fin m) (Fin n) K) (y : Fin m → K) :
    A.mulVecLin.dualMap (functional y) = ∑ i, y i • functional (A i) := by
  refine LinearMap.ext fun v => ?_
  simp [functional, Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- Every functional on `K ^ m` is given by its values on the standard basis. -/
theorem functional_surjective : Function.Surjective (functional (K := K) (n := m)) := by
  intro f
  refine ⟨fun i => f (Pi.single i 1), ?_⟩
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  simp [functional, Pi.single_apply]

/-- The rows span the image of the dual map. -/
theorem span_rows (A : Matrix (Fin m) (Fin n) K) :
    Submodule.span K (Set.range fun i => functional (A i)) =
      LinearMap.range A.mulVecLin.dualMap := by
  ext f
  rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨functional y, dualMap_functional A y⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨y, rfl⟩ := functional_surjective g
    exact ⟨y, (dualMap_functional A y).symm⟩

/-- The claim `m2`. -/
theorem certificate {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    -- the row `i`, read as a functional, sends `v` to the entry `i` of `A v`
    (∀ i v, functional (A i) v = (A *ᵥ v) i) ∧
    -- the rows span the image of the dual map of `T(v) = A v`
    Submodule.span K (Set.range fun i => functional (A i)) =
      LinearMap.range A.mulVecLin.dualMap ∧
    -- this is the space of all functionals that vanish on the kernel of `T`
    (∀ f : Dual K (Fin n → K),
      f ∈ Submodule.span K (Set.range fun i => functional (A i)) ↔
        ∀ v, A *ᵥ v = 0 → f v = 0) ∧
    -- its dimension is `n` minus the dimension of the kernel (which is at most `n`)
    finrank K (LinearMap.ker A.mulVecLin) ≤ n ∧
    finrank K (Submodule.span K (Set.range fun i => functional (A i))) =
      n - finrank K (LinearMap.ker A.mulVecLin) := by
  have hd := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [finrank_fin_fun] at hd
  refine ⟨fun i v => rfl, span_rows A, fun f => ?_, by omega, ?_⟩
  · rw [span_rows, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      Submodule.mem_dualAnnihilator]
    rfl
  · rw [span_rows, LinearMap.finrank_range_dualMap_eq_finrank_range]
    omega

end Arche.Developments.ThousandRows.Claim2
