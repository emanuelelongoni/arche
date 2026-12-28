import Mathlib
import Arche.Developments.OneEquationOrNone.Claim5
import Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Cyclic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Biquadratic

open Polynomial IntermediateField
open IntermediateField.AdjoinSimple (gen)

noncomputable section

def P : ℚ[X] := X ^ 4 - 10 * X ^ 2 + 1

variable {K : Type*} [Field K]

def Root (s : K) : Prop := s ^ 4 - 10 * s ^ 2 + 1 = 0

def move (s : K) : Fin 4 → K := ![s, -s, s⁻¹, -s⁻¹]

def kind (s t : K) : Fin 4 → Prop := ![t = s, t = -s, s*t = 1, s*t = -1]

private theorem factor {R : Type*} [CommRing R] (s u t : R) (hs : s^2 + u^2 = 10)
    (hu : s*u = 1) :
    t^4 - 10*t^2 + 1 = (t-s)*(t- -s)*(t-u)*(t- -u) := by
  linear_combination t^2 * hs - (s*u + 1) * hu

private theorem nz {s : K} (hs : Root s) : s ≠ 0 := by
  rintro rfl
  simp [Root] at hs

private theorem squares {s : K} (hs : Root s) : s^2 + (s⁻¹)^2 = 10 := by
  have hn := nz hs
  unfold Root at hs
  field_simp
  linear_combination hs

private theorem list {s : K} (hs : Root s) (t : K) :
    Root t ↔ ∃ i, t = move s i := by
  rw [Root, factor s s⁻¹ t (squares hs) (mul_inv_cancel₀ (nz hs))]
  simp [Fin.exists_fin_succ, move, or_assoc, sub_eq_zero, ← eq_neg_iff_add_eq_zero]

theorem kinds {s : K} (hs : Root s) (t : K) (i : Fin 4) :
    kind s t i ↔ t = move s i := by
  fin_cases i
  · rfl
  · rfl
  · change s * t = 1 ↔ t = s⁻¹
    exact ⟨fun h => mul_left_cancel₀ (nz hs) (h.trans (mul_inv_cancel₀ (nz hs)).symm), fun h => by rw [h, mul_inv_cancel₀ (nz hs)]⟩
  · change s * t = -1 ↔ t = -s⁻¹
    constructor
    · intro h
      apply mul_left_cancel₀ (nz hs)
      rw [h, mul_neg, mul_inv_cancel₀ (nz hs)]
    · intro h
      rw [h, mul_neg, mul_inv_cancel₀ (nz hs)]

variable [alg : Algebra ℚ K]

include alg

private theorem distinct {s : K} (hs : Root s) : Function.Injective (move s) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hn := nz hs
  have h1 : s ≠ -s := by
    intro h
    apply hn
    linear_combination h / 2
  have h2 : s⁻¹ ≠ -s⁻¹ := by
    intro h
    apply inv_ne_zero hn
    linear_combination h / 2
  have h3 : s ^ 2 ≠ (s⁻¹)^2 := by
    intro h
    have e : s^2 = 5 := by linear_combination (h + squares hs) / 2
    have e' : (s⁻¹)^2 = 5 := h ▸ e
    have q : (1:K) = 5 * 5 := by
      exact (show (1:K) = s^2 * (s⁻¹)^2 by rw [← mul_pow, mul_inv_cancel₀ hn, one_pow]).trans (by rw [e, e'])
    norm_num at q
  have h4 : s ≠ s⁻¹ := fun h => h3 (congrArg (· ^ 2) h)
  have h5 : s ≠ -s⁻¹ := fun h => h3 ((congrArg (· ^ 2) h).trans (neg_sq _))
  have h6 : -s ≠ s⁻¹ := fun h => h5 (by rw [← h, neg_neg])
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [move, h1, h2, h4, h5, h6, Ne.symm h1, Ne.symm h2, Ne.symm h4, Ne.symm h5, Ne.symm h6]

theorem galois (a : K) (ha : a^4 - 10*a^2 + 1 = 0) : IsGalois ℚ ℚ⟮a⟯ := by
  convert Cyclic.of_splits (a := a) (K := ℚ) (f := P) (by unfold P; monicity!)
    (by simpa [P, map_ofNat] using ha) ?_ using 1
  · exact Subsingleton.elim _ _
  let s := gen ℚ a
  have hs : Root s := Subtype.ext ha
  have h1 : (C s : ℚ⟮a⟯[X])^2 + C s⁻¹ ^ 2 = 10 := by
    rw [← map_pow, ← map_pow, ← map_add, squares hs, map_ofNat]
  have h2 : (C s : ℚ⟮a⟯[X]) * C s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (nz hs), map_one]
  rw [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_pow, map_X, Polynomial.map_ofNat, Polynomial.map_one,
    factor _ _ X h1 h2, ← map_neg, ← map_neg]
  exact (((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul
    (Splits.X_sub_C _)

private theorem eval (s : K) : aeval s P = s^4 - 10*s^2 + 1 := by
  simp [P, map_ofNat]

variable [sp : IsSplittingField ℚ K P]
include sp

private theorem someRoot : ∃ s : K, Root s := by
  have hm : P.Monic := by unfold P; monicity!
  have hd : P.natDegree = 4 := by unfold P; compute_degree!
  obtain ⟨s, hs⟩ := sp.splits.exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree hm.ne_zero, hd]; decide)
  exact ⟨s, by rw [Root, ← eval, aeval_def, ← eval_map]; exact hs⟩

theorem signs : ∃ a b : K, a^2 = 2 ∧ b^2 = 3 ∧ ∀ t : K,
    Root t ↔ t = a+b ∨ t = -a-b ∨ t = -a+b ∨ t = a-b := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨s, hs⟩ := someRoot (K := K)
  let a := (s-s⁻¹)/2
  let b := (s+s⁻¹)/2
  have h := mul_inv_cancel₀ (nz hs)
  refine ⟨a, b, ?_, ?_, fun t => ?_⟩
  · unfold a
    linear_combination (squares hs - 2*h)/4
  · unfold b
    linear_combination (squares hs + 2*h)/4
  · rw [list hs, show a+b = s by unfold a b; ring, show -a-b = -s by unfold a b; ring,
      show -a+b = s⁻¹ by unfold a b; ring, show a-b = -s⁻¹ by unfold a b; ring]
    simp [Fin.exists_fin_succ, move]

private theorem transitive {s u : K} (hs : Root s) (hu : Root u) :
    ∃ σ : K ≃ₐ[ℚ] K, σ s = u := by
  have : Normal ℚ K := Normal.of_isSplittingField P
  have mp (t : K) (ht : Root t) : minpoly ℚ t = P :=
    (minpoly.eq_of_irreducible_of_monic
      (show Irreducible P from Arche.Developments.OneEquationOrNone.Claim5.certificate.{0}.2.1)
      ((eval t).trans ht) (by unfold P; monicity!)).symm
  exact isConjRoot_iff_exists_algEquiv.1
    (show IsConjRoot ℚ u s from (mp u hu).trans (mp s hs).symm)

def block (i : Fin 4) : Set (K × K) := {p | Root p.1 ∧ Root p.2 ∧ kind p.1 p.2 i}

/-- The four conditions form a partition, each part a single orbit of size four. -/
theorem orbits :
    (∀ s t : K, Root s → Root t → ∃! i : Fin 4, (s,t) ∈ block i) ∧
    ∀ i : Fin 4, (block (K := K) i).ncard = 4 ∧
      ∀ s t : K, (s,t) ∈ block i → ∀ u v : K,
        (u,v) ∈ block i ↔ ∃ σ : K ≃ₐ[ℚ] K, σ s = u ∧ σ t = v := by
  obtain ⟨a, ha⟩ := someRoot (K := K)
  have roots : {x : K | Root x} = Set.range (move a) := by
    ext x
    exact (list ha x).trans (exists_congr fun _ => eq_comm)
  have count : {x : K | Root x}.ncard = 4 := by
    rw [roots, ← Set.image_univ, Set.ncard_image_of_injective _ (distinct ha), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  constructor
  · intro s t hs ht
    obtain ⟨i, hi⟩ := (list hs t).mp ht
    exact ⟨i, ⟨hs, ht, (kinds hs t i).mpr hi⟩, fun j hj =>
      distinct hs (((kinds hs t j).mp hj.2.2).symm.trans hi)⟩
  intro i
  have mem (s : K) (hs : Root s) : (s, move s i) ∈ block i :=
    ⟨hs, (list hs _).mpr ⟨i, rfl⟩, (kinds hs _ i).mpr rfl⟩
  constructor
  · let f : K → K × K := fun s => (s, move s i)
    have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    have e : block i = f '' {x : K | Root x} := by
      ext ⟨s,t⟩
      constructor
      · rintro ⟨hs, _, ht⟩
        exact ⟨s, hs, Prod.ext rfl ((kinds hs t i).mp ht).symm⟩
      · rintro ⟨u, hu, e⟩
        rw [← e]
        exact mem u hu
    rw [e, Set.ncard_image_of_injective _ inj, count]
  · intro s t h u v
    have hs : Root s := h.1
    have mt := (kinds hs t i).mp h.2.2
    have commute (σ : K ≃ₐ[ℚ] K) : σ t = move (σ s) i := by
      rw [mt]
      fin_cases i <;> simp [move]
    constructor
    · rintro ⟨hu, _, hv⟩
      obtain ⟨σ, hσ⟩ := transitive hs hu
      exact ⟨σ, hσ, by rw [commute, hσ, (kinds hu v i).mp hv]⟩
    · rintro ⟨σ, rfl, rfl⟩
      rw [commute]
      apply mem
      simpa [Root, map_ofNat] using congrArg σ (show s ^ 4 - 10 * s ^ 2 + 1 = 0 from hs)

end

end Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Biquadratic
