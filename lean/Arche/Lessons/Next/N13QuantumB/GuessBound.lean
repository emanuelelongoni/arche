import Arche.Lessons.Quantum.Shared2

/-! The bound for the messages in `d` dimensions. -/

open Matrix
open scoped ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Shared2

noncomputable section
namespace Arche.Lessons.Next.N13QuantumB.GuessBound

variable {d : ℕ}

/-- Step 1: the eigenvalues of a state are at most `1`, so `1 - ρ ≥ 0`. -/
theorem one_sub_pos {ρ : Op (Fin d)} (h : IsState ρ) : (1 - ρ).PosSemidef := by
  obtain ⟨u, hu, e⟩ := spectral_sum h.pos.1
  have nonneg := h.pos.eigenvalues_nonneg
  have total : ∑ i, h.pos.1.eigenvalues i = 1 := by
    have := h.pos.1.trace_eq_sum_eigenvalues
    rw [h.tr] at this
    simpa using (Complex.ofReal_injective (by simpa using this.symm) : ∑ i, h.pos.1.eigenvalues i = 1)
  have le (i : Fin d) : h.pos.1.eigenvalues i ≤ 1 := by
    rw [← total]
    exact Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ i)
  have : 1 - ρ = ∑ i, ((1 - h.pos.1.eigenvalues i : ℝ) : ℂ) • ketbra (u i) := by
    conv_lhs => rw [e, ← (basis_measurement hu rfl).sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [sub_smul, one_smul]
  rw [this]
  refine posSemidef_sum _ fun i _ => (posSemidef_vecMulVec_self_star _).smul ?_
  exact_mod_cast sub_nonneg.2 (le i)

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Step 1: `tr (ρ E) ≤ tr E`, with `E = R* R` in the place of `√E √E`. -/
theorem mean_le_trace {ρ E : Op (Fin d)} (h : IsState ρ) (hE : E.PosSemidef) :
    mean ρ E ≤ E.trace := by
  obtain ⟨R, rfl⟩ : ∃ R : Op (Fin d), E = Rᴴ * R :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have cyc : ((1 - ρ) * (Rᴴ * R)).trace = (R * (1 - ρ) * Rᴴ).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc R]
  have := ((one_sub_pos h).mul_mul_conjTranspose_same R).trace_nonneg
  rw [← cyc, Matrix.sub_mul, trace_sub, one_mul] at this
  exact sub_nonneg.1 this

/-- ana.quantum.guess-bound.proof. -/
theorem guess_bound :
    (∀ (d m : ℕ), 1 ≤ d → 1 ≤ m → ∀ (J : Type) [Fintype J] (message : Fin m ↪ J)
      (ρ : Fin m → Op (Fin d)) (E : J → Op (Fin d)), (∀ j, IsState (ρ j)) → IsMeasurement E →
      1 / (m : ℂ) * ∑ j, mean (ρ j) (E (message j)) ≤ d / m) ∧
    ∀ (d m : ℕ), 1 ≤ d → d ≤ m → ∃ (ρ E : Fin m → Op (Fin d)), (∀ j, IsState (ρ j)) ∧
      IsMeasurement E ∧ 1 / (m : ℂ) * ∑ j, mean (ρ j) (E j) = d / m := by
  constructor
  · intro d m _ _ J _ message ρ E hρ hE
    have bound : ∑ j, mean (ρ j) (E (message j)) ≤ d :=
      calc ∑ j, mean (ρ j) (E (message j)) ≤ ∑ j, (E (message j)).trace :=
            Finset.sum_le_sum fun j _ => mean_le_trace (hρ j) (hE.pos _)
        _ = ∑ j ∈ Finset.univ.map message, (E j).trace := by rw [Finset.sum_map]
        _ ≤ ∑ j, (E j).trace := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ => (hE.pos j).trace_nonneg
        _ = d := by rw [← trace_sum, hE.sum, trace_one, Fintype.card_fin]
    rw [div_eq_mul_inv (d : ℂ), mul_comm (d : ℂ), one_div]
    exact mul_le_mul_of_nonneg_left bound (by positivity)
  · intro d m hd hm
    let e (i : Fin d) : Fin d → ℂ := Pi.single i 1
    let E : Fin m → Op (Fin d) := fun j => if h : j.1 < d then ketbra (e ⟨j, h⟩) else 0
    let ρ : Fin m → Op (Fin d) := fun j =>
      if h : j.1 < d then ketbra (e ⟨j, h⟩) else ketbra (e ⟨0, hd⟩)
    have unit (i : Fin d) : IsUnitVec (e i) := (standard_orthonormal i i).trans (ite_eq_left rfl)
    have small {A : Type} [AddCommMonoid A] (F : Fin m → A) (G : Fin d → A)
        (h1 : ∀ i : Fin d, F (i.castLE hm) = G i) (h0 : ∀ j : Fin m, ¬ j.1 < d → F j = 0) :
        ∑ j, F j = ∑ i, G i := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hm))),
        Finset.sum_map]
      · exact Finset.sum_congr rfl fun i _ => (h1 i).symm
      · intro j _ hj
        refine h0 j fun lt => hj ?_
        exact Finset.mem_map.2 ⟨⟨j, lt⟩, Finset.mem_univ _, rfl⟩
    refine ⟨ρ, E, fun j => ?_, ⟨fun j => ?_, ?_⟩, ?_⟩
    · by_cases h : j.1 < d <;> simp only [ρ, h, dite_true, dite_false] <;>
        exact ketbra_state (unit _)
    · by_cases h : j.1 < d
      · simp only [E, h, dite_true]; exact posSemidef_vecMulVec_self_star _
      · simp only [E, h, dite_false]; exact PosSemidef.zero
    · rw [small E (fun i => ketbra (e i)) (fun i => by simp [E]) (fun j h => by simp [E, h])]
      exact standard_measurement.sum
    · rw [small (fun j => mean (ρ j) (E j)) (fun _ => 1) (fun i => ?_) (fun j h => ?_)]
      · simp [div_eq_mul_inv, mul_comm]
      · simp only [ρ, E, Fin.val_castLE, i.2, dite_true]
        rw [prob_coord]
        simp [e]
      · simp [E, h, mean]

end Arche.Lessons.Next.N13QuantumB.GuessBound
