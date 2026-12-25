import Arche.Lessons.First.W7Extensions.Multiplication
import Arche.Lessons.First.W8Whole.Embeddings

/-! The characteristic polynomial of an element of a number field is the product of the
`X - σ(α)` over the homomorphisms `σ` to `ℂ`. Norm and trace are the determinant and the trace of
the matrix `M_α` in any basis. Mathlib's `Algebra.norm_eq_prod_embeddings` and its relatives are
not used. -/

namespace Arche.Lessons.First.W8Whole.Conjugates

open Polynomial IntermediateField Module Embeddings
open Arche.Lessons.First.W7Extensions.Multiplication (mat multiplication)

variable {K : Type} [Field K] [NumberField K]

/-- The complex roots of the minimal polynomial `m` of `α`. -/
noncomputable def roots (α : K) : Finset ℂ := by
  classical exact ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots.toFinset

theorem mem_roots_iff (α : K) (r : ℂ) : r ∈ roots α ↔ aeval r (minpoly ℚ α) = 0 := by
  classical
  have ne : (minpoly ℚ α).map (algebraMap ℚ ℂ) ≠ 0 :=
    ((minpoly.monic (IsIntegral.of_finite ℚ α)).map _).ne_zero
  rw [roots, Multiset.mem_toFinset, mem_roots ne, IsRoot, eval_map_algebraMap]

theorem card_roots_le (α : K) : (roots α).card ≤ (minpoly ℚ α).natDegree := by
  classical
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans natDegree_map_le)

theorem image_root (α : K) (σ : K →+* ℂ) : aeval (σ α) (minpoly ℚ α) = 0 := by
  have := aeval_algHom_apply σ.toRatAlgHom α (minpoly ℚ α)
  rw [minpoly.aeval, map_zero] at this
  exact this

/-- Step 1. `χ_α = m^(n/d)`. -/
theorem step1 {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (α : K) :
    (minpoly ℚ α).natDegree ∣ finrank ℚ K ∧
      (mat b α).charpoly = minpoly ℚ α ^ (finrank ℚ K / (minpoly ℚ α).natDegree) :=
  (multiplication b).2.2 α

/-- Step 2, first half. `m` has `d` different roots, and each belongs to exactly one
homomorphism of `ℚ(α)`. -/
theorem step2_small (α : K) :
    (roots α).card = (minpoly ℚ α).natDegree ∧
    ∀ r ∈ roots α, ∃! ρ : ℚ⟮α⟯ →+* ℂ, ρ (AdjoinSimple.gen ℚ α) = r := by
  classical
  have ia : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  have count : Nat.card (ℚ⟮α⟯ →+* ℂ) = (minpoly ℚ α).natDegree :=
    (absolute ℚ⟮α⟯).2.1.trans (adjoin.finrank ia)
  have : Finite (ℚ⟮α⟯ →+* ℂ) :=
    Nat.finite_of_card_ne_zero (by rw [count]; exact (minpoly.natDegree_pos ia).ne')
  have := Fintype.ofFinite (ℚ⟮α⟯ →+* ℂ)
  have compat (ρ : ℚ⟮α⟯ →+* ℂ) (x : ℚ) : ρ (algebraMap ℚ _ x) = algebraMap ℚ ℂ x := by simp
  let g : (ℚ⟮α⟯ →+* ℂ) → ℂ := fun ρ => ρ (AdjoinSimple.gen ℚ α)
  -- the image of `α` determines the homomorphism
  have inj : Function.Injective g := by
    intro ρ ρ' h
    refine RingHom.ext fun x => ?_
    obtain ⟨f, rfl⟩ := polynomials α ia x
    rw [moved (algebraMap ℚ ℂ) ρ (compat ρ), moved (algebraMap ℚ ℂ) ρ' (compat ρ')]
    exact congrArg (fun z => (f.map (algebraMap ℚ ℂ)).eval z) h
  -- and it is a root of `m`
  have into : Finset.univ.image g ⊆ roots α := by
    intro r hr
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hr
    have := image_root (AdjoinSimple.gen ℚ α) ρ
    rw [minpoly_gen] at this
    exact (mem_roots_iff α _).mpr this
  have size : (Finset.univ.image g).card = (minpoly ℚ α).natDegree := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, ← Nat.card_eq_fintype_card, count]
  -- as `m` has at most `d` roots, these are all
  have all : Finset.univ.image g = roots α :=
    Finset.eq_of_subset_of_card_le into (size ▸ card_roots_le α)
  refine ⟨all ▸ size, fun r hr => ?_⟩
  rw [← all] at hr
  obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨ρ, rfl, fun ρ' h => inj h⟩

/-- Step 2. Each complex root of `m` is `σ(α)` for exactly `n/d` of the `σ`. -/
theorem step2 (α : K) (r : ℂ) (hr : aeval r (minpoly ℚ α) = 0) :
    Nat.card {σ : K →+* ℂ // σ α = r} = finrank ℚ K / (minpoly ℚ α).natDegree := by
  have ia : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  obtain ⟨ρ, hρ, only⟩ := (step2_small α).2 r ((mem_roots_iff α r).mpr hr)
  -- `σ(α) = r` means that `σ` continues `ρ`
  have same (σ : K →+* ℂ) : σ α = r ↔ ∀ x, σ (algebraMap ℚ⟮α⟯ K x) = ρ x := by
    refine ⟨fun h x => ?_, fun h => (h (AdjoinSimple.gen ℚ α)).trans hρ⟩
    exact RingHom.congr_fun (only (σ.comp (algebraMap ℚ⟮α⟯ K)) h) x
  rw [Nat.card_congr (Equiv.subtypeEquivRight same), embeddings ℚ⟮α⟯ K ρ,
    ← finrank_mul_finrank ℚ ℚ⟮α⟯ K, adjoin.finrank ia,
    Nat.mul_div_cancel_left _ (minpoly.natDegree_pos ia)]

variable [Fintype (K →+* ℂ)]

/-- Step 3. The product of all `X - σ(α)` is `χ_α`. -/
theorem step3 {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (α : K) :
    (mat b α).charpoly.map (algebraMap ℚ ℂ) = ∏ σ : K →+* ℂ, (X - C (σ α)) := by
  classical
  have monic := (minpoly.monic (IsIntegral.of_finite ℚ α)).map (algebraMap ℚ ℂ)
  -- `m` is the product of the `X - r`
  have simple : (minpoly ℚ α).map (algebraMap ℚ ℂ) = ∏ r ∈ roots α, (X - C r) := by
    have full : ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots.toFinset.card =
        ((minpoly ℚ α).map (algebraMap ℚ ℂ)).roots.card := by
      rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      exact (step2_small α).1
    have nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp full
    have prod := (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ ℂ))).eq_prod_roots_of_monic
      monic
    rw [roots, Finset.prod, Multiset.toFinset_val, nodup.dedup]
    exact prod
  have sorted := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := roots α)
    (g := fun σ : K →+* ℂ => σ α) (fun σ _ => (mem_roots_iff α _).mpr (image_root α σ))
    (fun σ => X - C (σ α))
  rw [← sorted, (step1 b α).2, Polynomial.map_pow, simple, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [Finset.prod_congr rfl (g := fun _ => X - C r)
    fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2], Finset.prod_const,
    ← step2 α r ((mem_roots_iff α r).mp hr), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `nt.whole.conjugates.proof`. The characteristic polynomial, the norm and the trace of `α`
from the images `σ(α)`, and how often each root of `m` occurs among them. -/
theorem conjugates {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (α : K) :
    (mat b α).charpoly.map (algebraMap ℚ ℂ) = ∏ σ : K →+* ℂ, (X - C (σ α)) ∧
    ((mat b α).det : ℂ) = ∏ σ : K →+* ℂ, σ α ∧
    ((mat b α).trace : ℂ) = ∑ σ : K →+* ℂ, σ α ∧
    (minpoly ℚ α).natDegree ∣ finrank ℚ K ∧
    (∀ σ : K →+* ℂ, aeval (σ α) (minpoly ℚ α) = 0) ∧
    ∀ r : ℂ, aeval r (minpoly ℚ α) = 0 →
      Nat.card {σ : K →+* ℂ // σ α = r} = finrank ℚ K / (minpoly ℚ α).natDegree := by
  have h := step3 b α
  have size : Fintype.card (K →+* ℂ) = Fintype.card ι := by
    rw [← Nat.card_eq_fintype_card, (absolute K).2.1, finrank_eq_card_basis b]
  have pos : 0 < Fintype.card ι := by rw [← finrank_eq_card_basis b]; exact finrank_pos
  have : Nonempty ι := Fintype.card_pos_iff.mp pos
  refine ⟨h, ?_, ?_, (step1 b α).1, image_root α, step2 α⟩
  · -- the constant term
    have c := congrArg (fun p : ℂ[X] => p.coeff 0) h
    simp only [coeff_zero_eq_eval_zero, eval_prod, eval_sub, eval_X, eval_C,
      zero_sub, Finset.prod_neg, Finset.card_univ, size] at c
    rw [Matrix.det_eq_sign_charpoly_coeff, Rat.cast_mul, coeff_zero_eq_eval_zero]
    have moved0 : ((eval 0 (mat b α).charpoly : ℚ) : ℂ) =
        eval 0 ((mat b α).charpoly.map (algebraMap ℚ ℂ)) := by
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map]; rfl
    rw [moved0, c, ← mul_assoc]
    push_cast
    rw [← mul_pow]
    simp
  · -- the coefficient at `X^(n-1)`
    have c := congrArg (fun p : ℂ[X] => p.coeff (Fintype.card ι - 1)) h
    have second := prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (K →+* ℂ))
      (fun σ => σ α) (by rw [Finset.card_univ, size]; exact pos)
    rw [Finset.card_univ, size] at second
    simp only [coeff_map] at c
    rw [second] at c
    rw [Matrix.trace_eq_neg_charpoly_coeff, Rat.cast_neg]
    exact neg_eq_iff_eq_neg.mpr c

end Arche.Lessons.First.W8Whole.Conjugates
