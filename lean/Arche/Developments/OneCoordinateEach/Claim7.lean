import Arche.Developments.WhichPermutations.Claim3
import Arche.Lessons.First.W7Symmetry.BaseChange

set_option autoImplicit false

namespace Arche.Developments.OneCoordinateEach.Claim7

/-!
Certificate for the claim `m7` of `dev.fld.symmetry.tensor.one-coordinate-each`, stated in the
problem "A matrix that gets its eigenvectors later".

`c` is the real number with `c³ = 2`, `gen ℚ c` is `c` as an element of `ℚ(c)`, and `A F` is the
matrix read in the field `F`. The column `(x, y, z)` is `![x, y, z] : Fin 3 → F`.
-/

open IntermediateField TensorProduct Module Matrix Arche.Lessons.First
open IntermediateField.AdjoinSimple (gen)
open Arche.Lessons.First.W7Symmetry

/-- The matrix with the columns `(0,1,0)`, `(0,0,1)`, `(2,0,0)`, with entries in `F`. -/
def A (F : Type*) [Field F] : Matrix (Fin 3) (Fin 3) F := !![0, 0, 2; 1, 0, 0; 0, 1, 0]

/-- The lines of eigenvectors of `A` over `F`: the subspaces that consist of the multiples of one
eigenvector. -/
def lines (F : Type*) [Field F] : Set (Submodule F (Fin 3 → F)) :=
  {W | ∃ v : Fin 3 → F, v ≠ 0 ∧ (∃ r : F, A F *ᵥ v = r • v) ∧ W = Submodule.span F {v}}

section
variable {F : Type*} [Field F]

/-- The three equations `2z = rx`, `x = ry`, `y = rz`. -/
theorem equations (r x y z : F) : A F *ᵥ ![x, y, z] = r • ![x, y, z] ↔
    2 * z = r * x ∧ x = r * y ∧ y = r * z := by
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The eigenvectors with the eigenvalue `r`. -/
theorem eigen (r : F) (v : Fin 3 → F) (hv : v ≠ 0) :
    A F *ᵥ v = r • v ↔ r ^ 3 = 2 ∧ ∃ k : F, v = k • ![r ^ 2, r, 1] := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, v = ![x, y, z] :=
    ⟨v 0, v 1, v 2, by funext i; fin_cases i <;> rfl⟩
  rw [equations]
  constructor
  · rintro ⟨h1, rfl, rfl⟩
    have hz : z ≠ 0 := by
      rintro rfl
      apply hv
      funext i
      fin_cases i <;> simp
    refine ⟨mul_right_cancel₀ hz (by linear_combination -h1), z, ?_⟩
    funext i
    fin_cases i <;> simp <;> ring
  · rintro ⟨hr, k, hk⟩
    have e0 : x = k * r ^ 2 := by simpa using congrFun hk 0
    have e1 : y = k * r := by simpa using congrFun hk 1
    have e2 : z = k := by simpa using congrFun hk 2
    subst e0 e1 e2
    exact ⟨by linear_combination -z * hr, by ring, by ring⟩

theorem vector_ne (r : F) : ![r ^ 2, r, 1] ≠ 0 := fun h => one_ne_zero (congrFun h 2)

/-- There is one line for each cube root of 2 in `F`. -/
theorem lines_eq :
    lines F = (fun r : F => Submodule.span F {![r ^ 2, r, 1]}) '' {r | r ^ 3 = 2} := by
  ext W
  constructor
  · rintro ⟨v, hv, ⟨r, h⟩, rfl⟩
    obtain ⟨hr, k, rfl⟩ := (eigen r v hv).1 h
    refine ⟨r, hr, (Submodule.span_singleton_smul_eq (IsUnit.mk0 k ?_) _).symm⟩
    rintro rfl
    exact hv (zero_smul _ _)
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, vector_ne r, ⟨r, (eigen r _ (vector_ne r)).2 ⟨hr, 1, (one_smul _ _).symm⟩⟩, rfl⟩

theorem lines_ncard : (lines F).ncard = {r : F | r ^ 3 = 2}.ncard := by
  rw [lines_eq]
  refine Set.ncard_image_of_injective _ fun r r' h => ?_
  have h1 : ![r ^ 2, r, 1] ∈ Submodule.span F {![r' ^ 2, r', 1]} := by
    have h : Submodule.span F {![r ^ 2, r, 1]} = Submodule.span F {![r' ^ 2, r', 1]} := h
    exact h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 h1
  have h2 : k = 1 := by simpa using congrFun hk 2
  have h3 : k * r' = r := by simpa using congrFun hk 1
  rw [← h3, h2, one_mul]

end

/-- For every ring `R` over a field `F` and every `x` in `R` with `x³ = 2`: if `1, x, x²` is a basis
of `R`, then `A` is the matrix of the multiplication by `x`. -/
theorem matrix_eq {F R : Type*} [Field F] [CommRing R] [Algebra F R] {x : R} (hx : x ^ 3 = 2)
    (b : Basis (Fin 3) F R) (hb : ∀ i, b i = x ^ (i : ℕ)) :
    LinearMap.toMatrix b b (LinearMap.mulLeft F x) = A F := by
  have e0 : x * b 0 = b 1 := by simp [hb]
  have e1 : x * b 1 = b 2 := by simp [hb, pow_two]
  have e2 : x * b 2 = (2 : F) • b 0 := by
    rw [hb, hb, ← pow_succ']
    simp [hx, Algebra.smul_def, map_ofNat (algebraMap F R) 2]
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  fin_cases j
  · change b.repr (x * b 0) i = _
    rw [e0, b.repr_self]
    fin_cases i <;> simp [A]
  · change b.repr (x * b 1) i = _
    rw [e1, b.repr_self]
    fin_cases i <;> simp [A]
  · change b.repr (x * b 2) i = _
    rw [e2, map_smul, b.repr_self]
    fin_cases i <;> simp [A]

/-- A real number is determined by its cube. -/
theorem real_unique {r c : ℝ} (hc : c ^ 3 = 2) : r ^ 3 = 2 ↔ r = c :=
  ⟨fun h => (Odd.strictMono_pow (by decide : Odd 3)).injective (h.trans hc.symm), fun h => h ▸ hc⟩

/-- `1, c, c²` is a basis of `ℚ(c)`. -/
theorem powers {c : ℝ} (hc : c ^ 3 = 2) :
    ∃ B : Basis (Fin 3) ℚ ℚ⟮c⟯, ∀ i, B i = gen ℚ c ^ (i : ℕ) := by
  have hg : gen ℚ c ^ 3 = 2 := Subtype.ext hc
  obtain ⟨is, h3⟩ := W7Extensions.FalseFinite.finrank_root (F := ℝ) (n := 3) Nat.prime_two
    (by norm_num) (x := c) (by exact_mod_cast hc)
  have halg : IsAlgebraic ℚ (gen ℚ c) := ⟨Polynomial.X ^ 3 - Polynomial.C 2,
    (Polynomial.monic_X_pow_sub_C (2 : ℚ) three_ne_zero).ne_zero, by simp [hg]⟩
  have hd : (minpoly ℚ (gen ℚ c)).natDegree = 3 := by
    rw [minpoly_gen, ← adjoin.finrank is, h3]
  refine ⟨(BaseChange.powersTop halg (BaseChange.gen_top ℚ c)).reindex (finCongr hd), fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact BaseChange.powersTop_apply halg (BaseChange.gen_top ℚ c) _

/-- The same over a larger field `E`: a basis of `L` over `ℚ` gives a basis of `E ⊗ L` over `E`. -/
theorem larger (E : Type*) {L : Type*} [Field E] [Algebra ℚ E] [Field L] [Algebra ℚ L] {x : L}
    (hx : x ^ 3 = 2) (B : Basis (Fin 3) ℚ L) (hB : ∀ i, B i = x ^ (i : ℕ)) :
    ∃ B' : Basis (Fin 3) E (E ⊗[ℚ] L), (∀ i, B' i = 1 ⊗ₜ (x ^ (i : ℕ))) ∧
      LinearMap.toMatrix B' B' (LinearMap.mulLeft E (1 ⊗ₜ x)) = A E := by
  have h (i) : Algebra.TensorProduct.basis E B i = 1 ⊗ₜ (x ^ (i : ℕ)) := by
    rw [Algebra.TensorProduct.basis_apply, hB]
  have h3 : (1 ⊗ₜ x : E ⊗[ℚ] L) ^ 3 = 2 := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow, hx]
    exact map_ofNat (Algebra.TensorProduct.includeRight : L →ₐ[ℚ] E ⊗[ℚ] L) 2
  refine ⟨Algebra.TensorProduct.basis E B, h, matrix_eq h3 _ fun i => ?_⟩
  rw [h, Algebra.TensorProduct.tmul_pow, one_pow]

/-- The claim `m7`. -/
theorem certificate (c : ℝ) (hc : c ^ 3 = 2) :
    -- the columns of `A`
    ((A ℚ).col 0 = ![0, 1, 0] ∧ (A ℚ).col 1 = ![0, 0, 1] ∧ (A ℚ).col 2 = ![2, 0, 0]) ∧
    -- `1, c, c²` is a basis `B` of `ℚ(c)`, and `A` is the matrix of the multiplication by `c`
    (∃ B : Basis (Fin 3) ℚ ℚ⟮c⟯, (∀ i, B i = gen ℚ c ^ (i : ℕ)) ∧
      LinearMap.toMatrix B B (LinearMap.mulLeft ℚ (gen ℚ c)) = A ℚ ∧
      -- for every field `E` that contains `ℚ`, `1 ⊗ 1, 1 ⊗ c, 1 ⊗ c²` is a basis of `E ⊗ ℚ(c)` over
      -- `E`, and `A`, read in `E`, is the matrix of the multiplication by `1 ⊗ c`
      ∀ (E : Type*) [Field E] [Algebra ℚ E], (A ℚ).map (algebraMap ℚ E) = A E ∧
        ∃ B' : Basis (Fin 3) E (E ⊗[ℚ] ℚ⟮c⟯), (∀ i, B' i = 1 ⊗ₜ (gen ℚ c ^ (i : ℕ))) ∧
          LinearMap.toMatrix B' B' (LinearMap.mulLeft E (1 ⊗ₜ gen ℚ c)) = A E) ∧
    -- the eigenvectors over a field that contains `ℚ`
    (∀ (F : Type*) [Field F] [Algebra ℚ F] (r : F) (v : Fin 3 → F), v ≠ 0 →
      (A F *ᵥ v = r • v ↔ r ^ 3 = 2 ∧ ∃ k : F, v = k • ![r ^ 2, r, 1])) ∧
    -- no eigenvector over `ℚ`, one line over `ℝ`, three lines over `ℂ`
    (¬ ∃ (v : Fin 3 → ℚ) (r : ℚ), v ≠ 0 ∧ A ℚ *ᵥ v = r • v) ∧
    lines ℝ = {Submodule.span ℝ {![c ^ 2, c, 1]}} ∧
    (lines ℂ = (fun r : ℂ => Submodule.span ℂ {![r ^ 2, r, 1]}) '' {r | r ^ 3 = 2} ∧
      (lines ℂ).ncard = 3) := by
  have hg : gen ℚ c ^ 3 = 2 := Subtype.ext hc
  obtain ⟨B, hB⟩ := powers hc
  refine ⟨⟨?_, ?_, ?_⟩, ⟨B, hB, matrix_eq hg B hB, fun E _ _ => ⟨?_, larger E hg B hB⟩⟩,
    fun F _ _ r v hv => eigen r v hv, ?_, ?_, lines_eq, ?_⟩
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · rintro ⟨v, r, hv, h⟩
    exact W7Extensions.SamePolynomial.no_root r ((eigen r v hv).1 h).1
  · rw [lines_eq, show {r : ℝ | r ^ 3 = 2} = {c} from Set.ext fun r => real_unique hc,
      Set.image_singleton]
  · rw [lines_ncard]
    exact WhichPermutations.Claim3.certificate.{0}.2.1

end Arche.Developments.OneCoordinateEach.Claim7
