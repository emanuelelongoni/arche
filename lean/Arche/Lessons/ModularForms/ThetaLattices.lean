import Mathlib

namespace Arche.Lessons.ModularForms.ThetaLattices
open Matrix Complex
noncomputable section

variable {n : ℕ}
abbrev castZ := Int.castRingHom ℝ

def lattice (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  Set.range fun v : Fin n → ℤ => A *ᵥ (castZ ∘ v)

def dual (L : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y | ∀ x ∈ L, ∃ a : ℤ, castZ a = x ⬝ᵥ y}

variable (A : Matrix (Fin n) (Fin n) ℝ)

lemma col_mem (i : Fin n) : A.col i ∈ lattice A := by
  refine ⟨Pi.single i 1, ?_⟩
  have e : castZ ∘ (Pi.single i 1 : Fin n → ℤ) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  dsimp only
  rw [e, mulVec_single_one]

lemma dual_coords (y : Fin n → ℝ) :
    y ∈ dual (lattice A) ↔ ∃ k : Fin n → ℤ, castZ ∘ k = Aᵀ *ᵥ y := by
  constructor
  · intro hy
    choose k hk using fun i => hy _ (col_mem A i)
    exact ⟨k, funext hk⟩
  · rintro ⟨k,hk⟩ _ ⟨v,rfl⟩
    refine ⟨v ⬝ᵥ k, ?_⟩
    dsimp only
    rw [← vecMul_transpose, ← dotProduct_mulVec, ← hk]
    simp [dotProduct]

/-- nt.modforms.theta-lattices.proof, step 1. The integral Gram matrix
maps the integer grid onto itself by its integral adjugate. -/
theorem selfDual (hd : |A.det| = 1)
    (hi : ∀ x ∈ lattice A, ∀ y ∈ lattice A, ∃ a : ℤ, castZ a = x ⬝ᵥ y) :
    dual (lattice A) = lattice A := by
  have sub : lattice A ⊆ dual (lattice A) := fun _ hy x hx => hi x hx _ hy
  choose b hb using fun i j => hi _ (col_mem A i) _ (col_mem A j)
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of b
  have gram : B.map castZ = Aᵀ * A := by
    ext i j
    exact hb i j
  have detB : B.det = 1 := by
    have e : castZ B.det = 1 := by
      rw [castZ.map_det, RingHom.mapMatrix_apply, gram, det_mul, det_transpose,
        ← sq, ← sq_abs, hd, one_pow]
    simpa [castZ] using e
  have onto (k : Fin n → ℤ) : B *ᵥ B.adjugate *ᵥ k = k := by
    rw [mulVec_mulVec, mul_adjugate, detB, one_smul, one_mulVec]
  refine Set.Subset.antisymm (fun y hy => ?_) sub
  obtain ⟨k,hk⟩ := (dual_coords A y).mp hy
  refine ⟨B.adjugate *ᵥ k, ?_⟩
  have hunit : IsUnit Aᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero]
    intro h
    simp [h] at hd
  apply mulVec_injective_of_isUnit hunit
  rw [mulVec_mulVec, ← gram, ← hk]
  ext i
  rw [← castZ.map_mulVec, onto]
  rfl

/-- nt.modforms.theta-lattices.proof, periodicity in step 3. -/
theorem theta_period (L : Set (Fin n → ℝ))
    (he : ∀ x ∈ L, ∃ m : ℤ, x ⬝ᵥ x = 2 * (m : ℝ)) (z : ℂ) :
    (∑' x : L, exp (Real.pi * I * (z + 1) * (↑(x.val ⬝ᵥ x.val) : ℂ))) =
      ∑' x : L, exp (Real.pi * I * z * (↑(x.val ⬝ᵥ x.val) : ℂ)) := by
  apply tsum_congr
  intro x
  obtain ⟨m,hm⟩ := he x x.property
  rw [hm]
  push_cast
  convert exp_periodic.int_mul m (Real.pi * I * z * (2 * m)) using 2
  ring

lemma pairing_bound (v x : Fin n → ℝ) :
    |v ⬝ᵥ x| ≤ v ⬝ᵥ v + x ⬝ᵥ x := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v i + x i),sq_nonneg (v i - x i)]

/-- nt.modforms.theta-lattices.proof, step 4. Every shell is finite:
its integral dual coordinates lie in a finite box. -/
theorem finite_shell (hd : |A.det| = 1)
    (hi : ∀ x ∈ lattice A, ∀ y ∈ lattice A, ∃ a : ℤ, castZ a = x ⬝ᵥ y)
    (m : ℕ) : {x ∈ lattice A | x ⬝ᵥ x = 2 * (m : ℝ)}.Finite := by
  have hunit : IsUnit Aᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero]
    intro h
    simp [h] at hd
  let bound := fun i => ⌈A.col i ⬝ᵥ A.col i + 2 * (m : ℝ)⌉
  let recover := fun k : Fin n → ℤ => (Aᵀ)⁻¹ *ᵥ (castZ ∘ k)
  apply ((Set.finite_Icc (-bound) bound).image recover).subset
  rintro x ⟨hx,hm⟩
  obtain ⟨k,hk⟩ := (dual_coords A x).mp (by rw [selfDual A hd hi]; exact hx)
  have box (i) : |k i| ≤ bound i := by
    have e : (k i : ℝ) = A.col i ⬝ᵥ x := congrFun hk i
    have le := pairing_bound (A.col i) x
    rw [hm,← e] at le
    have t : |(k i : ℝ)| ≤ (bound i : ℝ) := le.trans (Int.le_ceil _)
    exact_mod_cast t
  refine ⟨k,⟨fun i => (abs_le.mp (box i)).1,fun i => (abs_le.mp (box i)).2⟩,?_⟩
  unfold recover
  rw [hk,mulVec_mulVec,nonsing_inv_mul _ (by rwa [← isUnit_iff_isUnit_det]),one_mulVec]

end
end Arche.Lessons.ModularForms.ThetaLattices
