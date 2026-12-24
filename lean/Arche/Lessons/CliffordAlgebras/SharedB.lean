import Arche.Lessons.CliffordAlgebras.Universal

/-! Shared lemmas for `Hurwitz`, `Fields`, `Spin` and `Exceptional`: products of vectors that
respect lengths, and the finite group of the signed basis elements of `C_n`. -/

namespace Arche.Lessons.CliffordAlgebras.SharedB

open Defs CliffordAlgebra

/-- A bilinear map `ℝʳ × ℝⁿ → ℝⁿ` that multiplies lengths. -/
def Respects {r n : ℕ} (f : E r →ₗ[ℝ] E n →ₗ[ℝ] E n) : Prop := ∀ x y, ‖f x y‖ = ‖x‖ * ‖y‖

section Composition
variable {r n : ℕ} {f : E r →ₗ[ℝ] E n →ₗ[ℝ] E n} (hf : Respects f)
include hf

/-- Compare the coefficients in the first argument. -/
lemma polar_left (x x' : E r) (y : E n) :
    inner ℝ (f x y) (f x' y) = inner ℝ x x' * ‖y‖ ^ 2 := by
  have h := hf (x + x') y
  have h1 := congrArg (· ^ 2) h
  simp only [map_add, LinearMap.add_apply, mul_pow, @norm_add_sq_real, hf x y, hf x' y] at h1
  linarith

/-- Two symmetric forms with the same quadratic form are equal. -/
lemma polar_both (x x' : E r) (y y' : E n) :
    inner ℝ (f x y) (f x' y') + inner ℝ (f x y') (f x' y) = 2 * inner ℝ x x' * inner ℝ y y' := by
  have h := polar_left hf x x' (y + y')
  have h1 := polar_left hf x x' y
  have h2 := polar_left hf x x' y'
  simp only [map_add, inner_add_left, inner_add_right, @norm_add_sq_real] at h
  linarith

/-- For a fixed unit vector in the first argument the map is orthogonal. After composition with its
inverse this vector acts as the identity. -/
lemma normalise (u : E r) (hu : ‖u‖ = 1) :
    ∃ g : E r →ₗ[ℝ] E n →ₗ[ℝ] E n, Respects g ∧ ∀ y, g u y = y := by
  let A : E n →ₗᵢ[ℝ] E n := ⟨f u, fun y => by rw [hf, hu, one_mul]⟩
  let A' : E n ≃ₗᵢ[ℝ] E n := LinearIsometryEquiv.ofSurjective A
    (LinearMap.surjective_of_injective A.injective)
  refine ⟨f.compr₂ A'.symm.toLinearEquiv.toLinearMap, fun x y => ?_, fun y => ?_⟩
  · exact (A'.symm.norm_map _).trans (hf x y)
  · exact A'.symm_apply_apply y

end Composition

open Matrix in
/-- A matrix with `AᵀA = c` multiplies the squares of all lengths by `c`. -/
lemma norm_of_gram {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (h : Aᵀ * A = c • 1) (y : E n) :
    ‖toEuclideanLin A y‖ ^ 2 = c * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq y]
  have h : (A *ᵥ y.ofLp) ⬝ᵥ (A *ᵥ y.ofLp) = c * (y.ofLp ⬝ᵥ y.ofLp) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, smul_mulVec, one_mulVec,
      smul_dotProduct, smul_eq_mul]
  simpa [dotProduct, sq] using h

/-! ### The signed basis elements -/

/-- The set of the elements `e_I` and `-e_I` of `C_n`. -/
def signed (n : ℕ) : Set (C n) :=
  {x | ∃ I, x = Universal.prodE (negForm n) (stdBasis n) I ∨
    x = -Universal.prodE (negForm n) (stdBasis n) I}

lemma ortho (n : ℕ) (i j : Fin n) (h : i ≠ j) :
    (negForm n).IsOrtho (stdBasis n i) (stdBasis n j) := by
  rw [stdBasis_apply, stdBasis_apply]; exact negForm_ortho (single_inner h)

/-- The basis `e_I` of `C_n`. -/
noncomputable def basisC (n : ℕ) : Module.Basis (Finset (Fin n)) ℝ (C n) :=
  Universal.basisE (stdBasis n) (ortho n)

lemma basisC_apply {n : ℕ} (I : Finset (Fin n)) :
    basisC n I = Universal.prodE (negForm n) (stdBasis n) I := by simp [basisC]

instance (n : ℕ) : FiniteDimensional ℝ (C n) := (basisC n).finiteDimensional_of_finite

instance (n : ℕ) : Nontrivial (C n) := by
  refine ⟨⟨basisC n ∅, 0, (basisC n).ne_zero _⟩⟩

lemma signed_finite (n : ℕ) : (signed n).Finite := by
  refine ((Set.finite_range (Universal.prodE (negForm n) (stdBasis n))).union
    (Set.finite_range fun I => -Universal.prodE (negForm n) (stdBasis n) I)).subset ?_
  rintro x ⟨I, rfl | rfl⟩
  · exact Or.inl ⟨I, rfl⟩
  · exact Or.inr ⟨I, rfl⟩

lemma one_signed (n : ℕ) : (1 : C n) ∈ signed n := ⟨∅, Or.inl (by simp [Universal.prodE, Universal.listProd])⟩

lemma e_eq {n : ℕ} (i : Fin n) : ι (negForm n) (stdBasis n i) = e i := by rw [stdBasis_apply]; rfl

lemma e_signed {n : ℕ} (i : Fin n) : e i ∈ signed n :=
  ⟨{i}, Or.inl (by rw [Universal.prodE_singleton, e_eq])⟩

lemma neg_signed {n : ℕ} {x : C n} (h : x ∈ signed n) : -x ∈ signed n := by
  obtain ⟨I, rfl | rfl⟩ := h
  · exact ⟨I, Or.inr rfl⟩
  · exact ⟨I, Or.inl (neg_neg _)⟩

/-- A generator in front of a sorted product moves to its place with a sign. -/
lemma sorted_step {n : ℕ} (i : Fin n) (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    ∃ l' : List (Fin n), l'.Pairwise (· < ·) ∧ (∀ x ∈ l', x = i ∨ x ∈ l) ∧
      (e i * (l.map e).prod = (l'.map e).prod ∨ (e i : C n) * (l.map e).prod = -(l'.map e).prod) := by
  induction l with
  | nil => exact ⟨[i], by simp, by simp, Or.inl (by simp)⟩
  | cons j t ih =>
    obtain ⟨hj, ht⟩ := List.pairwise_cons.1 hl
    rcases lt_trichotomy i j with h | h | h
    · refine ⟨i :: j :: t, List.pairwise_cons.2 ⟨?_, hl⟩, by simp, Or.inl (by simp)⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact h.trans (hj x hx)
    · subst h
      refine ⟨t, ht, fun x hx => Or.inr (List.mem_cons_of_mem _ hx), Or.inr ?_⟩
      rw [List.map_cons, List.prod_cons, ← mul_assoc, e_sq, neg_one_mul]
    · obtain ⟨l', h1, h2, h3⟩ := ih ht
      refine ⟨j :: l', List.pairwise_cons.2 ⟨fun x hx => ?_, h1⟩, ?_, ?_⟩
      · rcases h2 x hx with rfl | hx
        · exact h
        · exact hj x hx
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · rcases h2 x hx with rfl | hx <;> simp_all
      · have o : e i * ((j :: t).map e).prod = -(e j * (e i * (t.map e).prod) : C n) := by
          rw [List.map_cons, List.prod_cons, ← mul_assoc, e_anticomm h.ne', neg_mul, mul_assoc]
        rcases h3 with h3 | h3 <;> rw [o, h3] <;> simp

lemma prod_sorted {n : ℕ} (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    (l.map e).prod = Universal.prodE (negForm n) (stdBasis n) l.toFinset := by
  rw [← Universal.listProd_sorted _ l hl, Universal.listProd]; simp only [e_eq]

lemma prodE_eq {n : ℕ} (I : Finset (Fin n)) :
    Universal.prodE (negForm n) (stdBasis n) I = ((I.sort (· ≤ ·)).map e).prod := by
  rw [prod_sorted _ (Finset.sortedLT_sort I).pairwise, Finset.sort_toFinset]

lemma left_signed {n : ℕ} (i : Fin n) {x : C n} (h : x ∈ signed n) : e i * x ∈ signed n := by
  have key (I : Finset (Fin n)) : e i * Universal.prodE (negForm n) (stdBasis n) I ∈ signed n := by
    obtain ⟨l, h1, -, h3⟩ := sorted_step i (I.sort (· ≤ ·)) (Finset.sortedLT_sort I).pairwise
    rw [prodE_eq]
    refine ⟨l.toFinset, ?_⟩
    rwa [← prod_sorted l h1]
  obtain ⟨I, rfl | rfl⟩ := h
  · exact key I
  · rw [mul_neg]; exact neg_signed (key I)

/-- The signed basis elements are closed under multiplication. -/
lemma mul_signed {n : ℕ} {x y : C n} (hx : x ∈ signed n) (hy : y ∈ signed n) :
    x * y ∈ signed n := by
  have key (l : List (Fin n)) : (l.map e).prod * y ∈ signed n := by
    induction l with
    | nil => simpa using hy
    | cons i t ih => rw [List.map_cons, List.prod_cons, mul_assoc]; exact left_signed i ih
  obtain ⟨I, rfl | rfl⟩ := hx
  · rw [prodE_eq]; exact key _
  · rw [prodE_eq, neg_mul]; exact neg_signed (key _)

end Arche.Lessons.CliffordAlgebras.SharedB
