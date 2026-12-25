import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.ThreeHeights.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.dual.basis.three-heights`: a dual vector depends on the
other vectors of the basis.

For a basis `b` the dual vector of `b i` is `b.coord i`, the functional with the value 1 at `b i`
and 0 at the other members (`dual_vector_unique`).
-/

open Module

universe u v

/-- `b.coord i` is the dual vector: the only functional with the value 1 at `b i` and 0 at the
other members of the basis. -/
theorem dual_vector_unique {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis ι K V) (i : ι) (f : Dual K V) :
    (f (b i) = 1 ∧ ∀ j, j ≠ i → f (b j) = 0) ↔ f = b.coord i := by
  classical
  constructor
  · rintro ⟨h1, h0⟩
    refine b.ext fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp [h1]
    · simp [h0 j hj, hj]
  · rintro rfl
    exact ⟨by simp, fun j hj => by simp [hj]⟩

/-- Adding to each vector `x` the multiple `f x • v` is invertible if `f v = 0`. -/
def shear {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (f : Dual K V) (v : V)
    (h : f v = 0) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap (LinearMap.id + f.smulRight v) (LinearMap.id - f.smulRight v)
    (by ext x; simp [h]) (by ext x; simp [h])

/-- In dimension at least 2 each vector other than 0 has different dual vectors in two bases. -/
theorem exists_two_bases {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (hV : 2 ≤ Module.rank K V) {v : V} (hv : v ≠ 0) :
    ∃ (ι : Type v) (b b' : Basis ι K V) (i : ι),
      b i = v ∧ b' i = v ∧ b.coord i ≠ b'.coord i := by
  classical
  have hs : LinearIndepOn K id ({v} : Set V) := LinearIndepOn.singleton hv
  let b := Basis.extend hs
  let i : hs.extend (Set.subset_univ _) := ⟨v, Basis.subset_extend hs rfl⟩
  have hi : b i = v := Basis.extend_apply_self hs i
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    by_contra hcon
    push Not at hcon
    have : Subsingleton (hs.extend (Set.subset_univ _)) :=
      ⟨fun x y => (hcon x).trans (hcon y).symm⟩
    have h1 := Cardinal.le_one_iff_subsingleton.2 this
    rw [b.mk_eq_rank''] at h1
    exact absurd (hV.trans h1) (by simp)
  have h0 : b.coord j v = 0 := by
    have h := ((dual_vector_unique b j _).2 rfl).2 i hj.symm
    rwa [hi] at h
  refine ⟨_, b, b.map (shear (b.coord j) v h0), i, hi, ?_, fun h => ?_⟩
  · rw [Basis.map_apply, hi]
    change v + b.coord j v • v = v
    rw [h0, zero_smul, add_zero]
  · have hb' : b.map (shear (b.coord j) v h0) j = b j + b i := by
      rw [Basis.map_apply]
      change b j + b.coord j (b j) • v = _
      simp [hi]
    have h1 := LinearMap.congr_fun h (b.map (shear (b.coord j) v h0) j)
    rw [((dual_vector_unique _ i _).2 rfl).2 j hj, hb', map_add,
      ((dual_vector_unique b i _).2 rfl).2 j hj, ((dual_vector_unique b i _).2 rfl).1] at h1
    simp at h1

/-- The vectors `(1, 0)` and `(t, 1)` form a basis of the plane. -/
theorem exists_basis_plane {K : Type*} [Field K] (t : K) :
    ∃ b : Basis (Fin 2) K (K × K), b 0 = (1, 0) ∧ b 1 = (t, 1) := by
  let e : (K × K) ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun x => ![x.1 - t * x.2, x.2]
      invFun := fun c => (c 0 + t * c 1, c 1)
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, Prod.fst_add, Prod.snd_add]
          ring
        · simp
      map_smul' := fun a x => by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring
        · simp
      left_inv := fun x => by simp
      right_inv := fun c => by
        ext i
        fin_cases i <;> simp }
  refine ⟨Basis.ofEquivFun e, ?_, ?_⟩ <;> rw [Basis.coe_ofEquivFun] <;> simp [e]

/-- The claim `m3`. -/
theorem certificate :
    -- in the plane over any field, `(1, 0)` and `(t, 1)` are a basis,
    (∀ (K : Type*) [Field K] (t : K),
      ∃ b : Basis (Fin 2) K (K × K), b 0 = (1, 0) ∧ b 1 = (t, 1)) ∧
    -- with the dual vectors `x - t y` and `y`
    (∀ (K : Type*) [Field K] (t : K) (b : Basis (Fin 2) K (K × K)),
      b 0 = (1, 0) → b 1 = (t, 1) →
      ∀ x y : K, b.coord 0 (x, y) = x - t * y ∧ b.coord 1 (x, y) = y) ∧
    -- in dimension at least 2, finite or infinite, every `v ≠ 0` lies in two bases in which its
    -- dual vectors are different
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V], 2 ≤ Module.rank K V →
      ∀ v : V, v ≠ 0 → ∃ (ι : Type v) (b b' : Basis ι K V) (i : ι),
        b i = v ∧ b' i = v ∧ b.coord i ≠ b'.coord i) := by
  refine ⟨fun K _ t => exists_basis_plane t, fun K _ t b h0 h1 x y => ?_,
    fun K V _ _ _ hV v hv => exists_two_bases hV hv⟩
  have h : (x, y) = (x - t * y) • b 0 + y • b 1 := by
    rw [h0, h1]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp
  rw [h]
  constructor <;> simp

end Arche.Developments.ThreeHeights.Claim3
