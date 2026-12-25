import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Nonzero groups whose tensor product is zero -/

namespace Arche.Lessons.First.L2Tensors.NonzeroGroups
open Module TensorProduct

/-- The products generate, so the tensor product is zero if every product is zero. -/
lemma subsingleton_of_products {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (h : ∀ (m : M) (n : N), m ⊗ₜ[ℤ] n = 0) (t : M ⊗[ℤ] N) : t = 0 := by
  induction t with
  | tmul m n => exact h m n
  | add s t hs ht => rw [hs, ht, add_zero]

lemma two_smul_eq (m : ZMod 2) : (2 : ℤ) • m = 0 := by revert m; decide
lemma three_smul_eq (n : ZMod 3) : (3 : ℤ) • n = 0 := by revert n; decide

/-- The chain of equations for `m ⊗ n`. -/
lemma chain (m : ZMod 2) (n : ZMod 3) :
    m ⊗ₜ[ℤ] n = (3 : ℤ) • (m ⊗ₜ[ℤ] n) - (2 : ℤ) • (m ⊗ₜ[ℤ] n) ∧
    (3 : ℤ) • (m ⊗ₜ[ℤ] n) - (2 : ℤ) • (m ⊗ₜ[ℤ] n) =
      m ⊗ₜ[ℤ] ((3 : ℤ) • n) - ((2 : ℤ) • m) ⊗ₜ[ℤ] n ∧
    m ⊗ₜ[ℤ] ((3 : ℤ) • n) - ((2 : ℤ) • m) ⊗ₜ[ℤ] n = m ⊗ₜ[ℤ] 0 - 0 ⊗ₜ[ℤ] n ∧
    m ⊗ₜ[ℤ] n = 0 := by
  have h₁ : m ⊗ₜ[ℤ] n = (3 : ℤ) • (m ⊗ₜ[ℤ] n) - (2 : ℤ) • (m ⊗ₜ[ℤ] n) := by
    rw [← sub_smul]; norm_num
  have h₂ : (3 : ℤ) • (m ⊗ₜ[ℤ] n) - (2 : ℤ) • (m ⊗ₜ[ℤ] n) =
      m ⊗ₜ[ℤ] ((3 : ℤ) • n) - ((2 : ℤ) • m) ⊗ₜ[ℤ] n := by rw [tmul_smul, ← smul_tmul']
  have h₃ : m ⊗ₜ[ℤ] ((3 : ℤ) • n) - ((2 : ℤ) • m) ⊗ₜ[ℤ] n = m ⊗ₜ[ℤ] 0 - 0 ⊗ₜ[ℤ] n := by
    rw [two_smul_eq, three_smul_eq]
  exact ⟨h₁, h₂, h₃, by rw [h₁, h₂, h₃, tmul_zero, zero_tmul, sub_zero]⟩

/-- The second example: `x ⊗ m = (x/n) n ⊗ m = (x/n) ⊗ nm = 0`. -/
lemma rational (n : ℕ) (hn : 1 ≤ n) (x : ℚ) (m : ZMod n) : x ⊗ₜ[ℤ] m = 0 := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hx : x = (n : ℤ) • (x / n) := by
    rw [zsmul_eq_mul]; push_cast; field_simp
  have hm : (n : ℤ) • m = 0 := by simp
  rw [hx, smul_tmul, hm, tmul_zero]

/-- What it means: a map that is additive in each argument factors through the tensor product. -/
lemma biadditive {A : Type*} [AddCommGroup A] (f : ZMod 2 → ZMod 3 → A)
    (h₁ : ∀ m m' n, f (m + m') n = f m n + f m' n)
    (h₂ : ∀ m n n', f m (n + n') = f m n + f m n') (m : ZMod 2) (n : ZMod 3) : f m n = 0 := by
  let F : ZMod 2 →ₗ[ℤ] ZMod 3 →ₗ[ℤ] A :=
    (AddMonoidHom.mk' (fun m => (AddMonoidHom.mk' (f m) (h₂ m)).toIntLinearMap)
      (fun m m' => LinearMap.ext (h₁ m m'))).toIntLinearMap
  have : TensorProduct.lift F (m ⊗ₜ n) = f m n := rfl
  rw [← this, (chain m n).2.2.2, map_zero]

/-- `ℤ/2` has no basis over `ℤ`. -/
lemma no_basis (ι : Type*) : IsEmpty (Basis ι ℤ (ZMod 2)) := by
  refine ⟨fun b => ?_⟩
  obtain ⟨i⟩ := b.index_nonempty
  have h := congrArg (fun x => b.repr x i) (two_smul_eq (b i))
  rw [map_smul, b.repr_self] at h
  simp at h

/-- lin.bilinear.false-nonzero.witness. Every product in `ℤ/2 ⊗ ℤ/3` is zero by the displayed
chain, so the group is zero and the claim is false. Also `ℚ ⊗ ℤ/n = 0` for `n ≥ 1`; every map on
`ℤ/2 × ℤ/3` that is additive in each argument is zero; over a field the products of basis vectors
are a basis, but `ℤ/2` has no basis over `ℤ`, since twice each element is 0. -/
theorem witness.{u, v, w, x} :
    (∀ (m : ZMod 2) (n : ZMod 3),
      m ⊗ₜ[ℤ] n = (3 : ℤ) • (m ⊗ₜ[ℤ] n) - (2 : ℤ) • (m ⊗ₜ[ℤ] n) ∧
      (3 : ℤ) • (m ⊗ₜ[ℤ] n) - (2 : ℤ) • (m ⊗ₜ[ℤ] n) =
        m ⊗ₜ[ℤ] ((3 : ℤ) • n) - ((2 : ℤ) • m) ⊗ₜ[ℤ] n ∧
      m ⊗ₜ[ℤ] ((3 : ℤ) • n) - ((2 : ℤ) • m) ⊗ₜ[ℤ] n = m ⊗ₜ[ℤ] 0 - 0 ⊗ₜ[ℤ] n ∧
      m ⊗ₜ[ℤ] n = 0) ∧
    (∀ t : ZMod 2 ⊗[ℤ] ZMod 3, t = 0) ∧
    (¬ ∀ (M N : Type) [AddCommGroup M] [AddCommGroup N],
      Nontrivial M → Nontrivial N → Nontrivial (M ⊗[ℤ] N)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ t : ℚ ⊗[ℤ] ZMod n, t = 0) ∧
    (∀ (A : Type u) [AddCommGroup A] (f : ZMod 2 → ZMod 3 → A),
      (∀ m m' n, f (m + m') n = f m n + f m' n) → (∀ m n n', f m (n + n') = f m n + f m n') →
      ∀ m n, f m n = 0) ∧
    (∀ (K : Type u) (U : Type v) (V : Type w) [Field K] [AddCommGroup U] [Module K U]
      [AddCommGroup V] [Module K V], ∃ (I : Type v) (J : Type w) (b : Basis I K U)
      (c : Basis J K V) (d : Basis (I × J) K (U ⊗[K] V)), ∀ i j, d (i, j) = b i ⊗ₜ c j) ∧
    (∀ m : ZMod 2, (2 : ℤ) • m = 0) ∧
    ∀ ι : Type x, IsEmpty (Basis ι ℤ (ZMod 2)) := by
  have zero : ∀ t : ZMod 2 ⊗[ℤ] ZMod 3, t = 0 :=
    subsingleton_of_products fun m n => (chain m n).2.2.2
  refine ⟨chain, zero, fun h => ?_, fun n hn => subsingleton_of_products (rational n hn),
    fun A _ f h₁ h₂ => biadditive f h₁ h₂, ?_, two_smul_eq, no_basis⟩
  · obtain ⟨s, t, hst⟩ := h (ZMod 2) (ZMod 3) inferInstance inferInstance
    exact hst ((zero s).trans (zero t).symm)
  · intro K U V _ _ _ _ _
    exact ⟨_, _, Basis.ofVectorSpace K U, Basis.ofVectorSpace K V,
      (Basis.ofVectorSpace K U).tensorProduct (Basis.ofVectorSpace K V),
      fun i j => Basis.tensorProduct_apply _ _ i j⟩

end Arche.Lessons.First.L2Tensors.NonzeroGroups
