import Arche.Lessons.Next.N9Grid.Certificate

/-! The system `x + 2y + 3z = 1`, `3x + 2y + z = 1` in whole numbers. -/

open Matrix
open Arche.Lessons.ModulesPid.SmithUnique (Form delta uniqueness)
open Arche.Lessons.Next.N9Grid.Equivalent (exists_form)
open Arche.Lessons.Next.N9Grid.Certificate
namespace Arche.Lessons.Next.N9Grid.EgHalf

/-- The matrix of the system. -/
def A : Matrix (Fin 2) (Fin 3) ℤ := !![1, 2, 3; 3, 2, 1]

theorem mulVec_eq (x : Fin 3 → ℤ) :
    A *ᵥ x = ![x 0 + 2 * x 1 + 3 * x 2, 3 * x 0 + 2 * x 1 + x 2] := by
  ext i
  fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]

theorem minors : (A.submatrix id ![0, 1]).det = -4 ∧ (A.submatrix id ![0, 2]).det = -8 ∧
    (A.submatrix id ![1, 2]).det = -4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [A, det_fin_two]

/-- Every diagonal form has the entries `1` and `4`, up to signs. -/
theorem diagonal_entries (P : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (Q : (Matrix (Fin 3) (Fin 3) ℤ)ˣ)
    (a : ℕ → ℤ) (h : Form (P.val * A * Q.val) a) : (a 0).natAbs = 1 ∧ (a 1).natAbs = 4 := by
  have f := (uniqueness A P Q a h).1
  have one : delta A 1 = Ideal.span {(1 : ℤ)} := by
    rw [Ideal.span_singleton_one, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨![0], ![0], by rw [det_fin_one]; rfl⟩
  have two : delta A 2 = Ideal.span {(4 : ℤ)} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨r, c, rfl⟩
      refine Ideal.mem_span_singleton.mpr ?_
      rw [det_fin_two]
      simp only [submatrix_apply]
      generalize r 0 = i, r 1 = j, c 0 = k, c 1 = l
      revert i j k l
      decide
    · rw [Ideal.span_singleton_le_iff_mem, ← neg_mem_iff]
      exact Ideal.subset_span ⟨id, ![0, 1], minors.1⟩
  have e1 := Int.natAbs_eq_iff_associated.mpr
    (Ideal.span_singleton_eq_span_singleton.mp (one.symm.trans (f 1 (by decide))))
  have e2 := Int.natAbs_eq_iff_associated.mpr
    (Ideal.span_singleton_eq_span_singleton.mp (two.symm.trans (f 2 (by decide))))
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Int.natAbs_mul] at e1 e2
  have e0 : (a 0).natAbs = 1 := e1.symm
  exact ⟨e0, by rw [e0, one_mul] at e2; exact e2.symm⟩

theorem nonzero_two {a : ℕ → ℤ} (h : (a 0).natAbs = 1 ∧ (a 1).natAbs = 4) :
    NonzeroUpTo 2 3 a 2 := by
  refine ⟨by decide, fun i hi => ?_⟩
  have : i < 2 := lt_of_lt_of_le hi (min_le_left _ _)
  refine ⟨fun _ => this, fun _ => ?_⟩
  interval_cases i <;> omega

/-- The group of the right sides `(p, q)` for which the system has a solution. -/
def reached : AddSubgroup (Fin 2 → ℤ) := (mulVecLin A).toAddMonoidHom.range

/-- The group of all `(p, q)` with `4 ∣ p + q`, as a kernel. -/
def sumHom : (Fin 2 → ℤ) →+ ZMod 4 :=
  (Int.castAddHom (ZMod 4)).comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0 + Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 1)

theorem mem_sum (v : Fin 2 → ℤ) : v ∈ sumHom.ker ↔ 4 ∣ v 0 + v 1 := by
  rw [AddMonoidHom.mem_ker]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 4

theorem index_of_surjective (f : (Fin 2 → ℤ) →+ ZMod 4) (hf : Function.Surjective f) :
    f.ker.index = 4 := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hf, AddSubgroup.card_top,
    Nat.card_zmod]

theorem index_sum : sumHom.ker.index = 4 := by
  refine index_of_surjective _ fun t => ?_
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
  exact ⟨![k, 0], by simp [sumHom]⟩

/-- The index of the first group is read off from the diagonal form. -/
theorem index_reached : reached.index = 4 := by
  obtain ⟨P, Q, a, h⟩ := exists_form A
  have ha := diagonal_entries P Q a h
  let f : (Fin 2 → ℤ) →+ ZMod 4 :=
    ((Int.castAddHom (ZMod 4)).comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 1)).comp
      (mulVecLin P.val).toAddMonoidHom
  have e : reached = f.ker := by
    ext v
    have l : v ∈ reached ↔ ∃ x, A *ᵥ x = v := Iff.rfl
    have r : v ∈ f.ker ↔ (4 : ℤ) ∣ (P.val *ᵥ v) 1 := by
      rw [AddMonoidHom.mem_ker]
      exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 4
    rw [l, r, solvable_iff P Q, diag_system h (nonzero_two ha), Fin.forall_fin_two]
    have d0 : a 0 ∣ (P.val *ᵥ v) 0 := (Int.isUnit_iff_natAbs_eq.mpr ha.1).dvd
    have d1 : a 1 ∣ (P.val *ᵥ v) 1 ↔ (4 : ℤ) ∣ (P.val *ᵥ v) 1 := by
      rw [← Int.natAbs_dvd, ha.2]; rfl
    constructor
    · exact fun H => d1.mp (H.1.2 (by decide))
    · exact fun H => ⟨⟨fun _ => d0, fun _ => d1.mpr H⟩, fun i hi => by omega⟩
  rw [e]
  refine index_of_surjective _ fun t => ?_
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
  refine ⟨P⁻¹.val *ᵥ ![0, k], ?_⟩
  change (((P.val *ᵥ (P⁻¹.val *ᵥ ![0, k])) 1 : ℤ) : ZMod 4) = _
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rfl

/-- The condition `4 ∣ p + q` is necessary, and equal indices make it sufficient. -/
theorem reached_iff (p q : ℤ) :
    (∃ x y z : ℤ, x + 2 * y + 3 * z = p ∧ 3 * x + 2 * y + z = q) ↔ 4 ∣ p + q := by
  have le : reached ≤ sumHom.ker := by
    rintro _ ⟨x, rfl⟩
    rw [mem_sum]
    change 4 ∣ (A *ᵥ x) 0 + (A *ᵥ x) 1
    rw [mulVec_eq]
    exact ⟨x 0 + x 1 + x 2, by simp; ring⟩
  have rel := AddSubgroup.relIndex_mul_index le
  rw [index_reached, index_sum] at rel
  have eq : reached = sumHom.ker := le_antisymm le (AddSubgroup.relIndex_eq_one.mp (by omega))
  have m := mem_sum ![p, q]
  rw [← eq] at m
  refine Iff.trans ?_ m
  constructor
  · rintro ⟨x, y, z, rfl, rfl⟩
    exact ⟨![x, y, z], by change A *ᵥ _ = _; rw [mulVec_eq]; simp⟩
  · rintro ⟨x, hx⟩
    change A *ᵥ x = _ at hx
    rw [mulVec_eq] at hx
    exact ⟨x 0, x 1, x 2, congrFun hx 0, congrFun hx 1⟩

theorem combination : ![(1 / 4 : ℚ), 1 / 4] ᵥ* A.map (algebraMap ℤ ℚ) = ![1, 1, 1] ∧
    ![(1 / 4 : ℚ), 1 / 4] ⬝ᵥ (algebraMap ℤ ℚ ∘ ![1, 1]) = 1 / 2 := by
  constructor
  · ext j
    fin_cases j <;> simp [A, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  · simp [dotProduct, Fin.sum_univ_two]; norm_num

theorem half_not_int : (1 / 2 : ℚ) ∉ (algebraMap ℤ ℚ).range := by
  rintro ⟨k, hk⟩
  have : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by
    push_cast
    rw [show (k : ℚ) = 1 / 2 from hk]
    norm_num
  have := Int.cast_injective this
  omega

/-- The row `(1/4, 1/4)` violates condition 2 of mod.grid.certificate. -/
theorem no_solution : ¬ ∃ x : Fin 3 → ℤ, A *ᵥ x = ![1, 1] := by
  intro h
  have := ((certificate ℤ ℚ A ![1, 1]).1.mp h).2 ![1 / 4, 1 / 4] fun j => by
    rw [combination.1]
    exact ⟨1, by fin_cases j <;> simp⟩
  rw [combination.2] at this
  exact half_not_int this

/-- mod.grid.eg-half. The rational solution, the solutions modulo each prime, a quarter of the sum
and the row `u`, no solution in whole numbers, the minors, the entries of the diagonal form, and the
right sides that are reached. -/
theorem half :
    ((1 / 4 : ℚ) + 2 * 0 + 3 * (1 / 4) = 1 ∧ 3 * (1 / 4 : ℚ) + 2 * 0 + 1 / 4 = 1) ∧
    ((1 : ZMod 2) + 2 * 0 + 3 * 0 = 1 ∧ 3 * (1 : ZMod 2) + 2 * 0 + 0 = 1) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∃ e : ZMod p, 4 * e = 1 ∧
      e + 2 * 0 + 3 * e = 1 ∧ 3 * e + 2 * 0 + e = 1) ∧
    (∀ x y z : ℚ, x + 2 * y + 3 * z = 1 → 3 * x + 2 * y + z = 1 → x + y + z = 1 / 2) ∧
    (![(1 / 4 : ℚ), 1 / 4] ᵥ* A.map (algebraMap ℤ ℚ) = ![1, 1, 1] ∧
      ![(1 / 4 : ℚ), 1 / 4] ⬝ᵥ (algebraMap ℤ ℚ ∘ ![1, 1]) = 1 / 2) ∧
    (¬ ∃ x y z : ℤ, x + 2 * y + 3 * z = 1 ∧ 3 * x + 2 * y + z = 1) ∧
    ((A.submatrix id ![0, 1]).det = -4 ∧ (A.submatrix id ![0, 2]).det = -8 ∧
      (A.submatrix id ![1, 2]).det = -4) ∧
    (∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d) ∧
    (∀ (P : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (Q : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) (a : ℕ → ℤ),
      Form (P.val * A * Q.val) a → (a 0).natAbs = 1 ∧ (a 1).natAbs = 4) ∧
    (reached.index = 4 ∧ sumHom.ker.index = 4) ∧
    ∀ p q : ℤ, (∃ x y z : ℤ, x + 2 * y + 3 * z = p ∧ 3 * x + 2 * y + z = q) ↔ 4 ∣ p + q := by
  refine ⟨by norm_num, by decide, fun p hp h2 => ?_, fun x y z h h' => by linarith, combination,
    ?_, minors, fun d hd => isUnit_of_dvd_one (hd 0 0), diagonal_entries,
    ⟨index_reached, index_sum⟩, reached_iff⟩
  · have : Fact p.Prime := ⟨hp⟩
    have ne : (4 : ZMod p) ≠ 0 := by
      intro h
      have d : p ∣ 2 ^ 2 := (ZMod.natCast_eq_zero_iff 4 p).mp (by exact_mod_cast h)
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d))
    have e := mul_inv_cancel₀ ne
    exact ⟨4⁻¹, e, by linear_combination e, by linear_combination e⟩
  · rintro ⟨x, y, z, h, h'⟩
    refine no_solution ⟨![x, y, z], ?_⟩
    rw [mulVec_eq]
    simp [h, h']

end Arche.Lessons.Next.N9Grid.EgHalf
