import Arche.Lessons.FiniteTowers

namespace Arche.Lessons.DirectedUnion
open Arche.FiniteTowers IntermediateField

/-- x.fld.finite.directed-union.solution, missing cubic, field, comparison,
cofinality repair and the two factorial families. -/
theorem directed_union (F Ω : Type*) [Field F] [Finite F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] :
    letI := Fintype.ofFinite F
    (∀ i : ℕ, 0 < (2 : ℕ)^i) ∧ StrictMono (fun i : ℕ => (2 : ℕ)^i) ∧
    (∀ i j : ℕ, ∃ k : ℕ, (2:ℕ)^i ∣ 2^k ∧ (2:ℕ)^j ∣ 2^k) ∧
    (∃ z : Ω, F⟮z⟯ = K F Ω 3 ∧ ∀ i : ℕ, z ∉ K F Ω (2^i)) ∧
    (∀ i : ℕ, ¬ (3 : ℕ) ∣ 2^i) ∧ stages F Ω (fun i => 2^i) ≠ Set.univ ∧
    (∀ a : ℕ → ℕ, (∀ i, 0 < a i) → (∀ i j, ∃ k, a i ∣ a k ∧ a j ∣ a k) →
      ∃ U : IntermediateField F Ω, ∀ x : Ω, x ∈ U ↔ ∃ i, x ∈ K F Ω (a i)) ∧
    (Nat.factorial 3 < 8 ∧ ¬ K F Ω (Nat.factorial 3) ≤ K F Ω 8) ∧
    (∀ a : ℕ → ℕ, (∀ i, 0 < a i) →
      (stages F Ω a = Set.univ ↔ ∀ d : ℕ, 0 < d → ∃ i, d ∣ a i)) ∧
    (∀ d : ℕ, 0 < d → ∃ i, d ∣ Nat.factorial i) ∧
    stages F Ω Nat.factorial = Set.univ ∧
    StrictMono (fun n : ℕ => (n+1).factorial) ∧
    (∀ i j : ℕ, ∃ k : ℕ, (i+1).factorial ∣ (k+1).factorial ∧
      (j+1).factorial ∣ (k+1).factorial) ∧
    (∀ d : ℕ, 0 < d → ∃ n : ℕ, d ∣ (n+1).factorial) ∧
    stages F Ω (fun n => (n+1).factorial) = Set.univ := by
  let := Fintype.ofFinite F
  have pos (i : ℕ) : 0 < (2 : ℕ)^i := pow_pos (by norm_num) i
  obtain ⟨inc, dir, ⟨z, hz, miss⟩, proper⟩ := missingCubic F Ω
  have noThree (i : ℕ) (h : (3 : ℕ) ∣ 2^i) : False :=
    (by norm_num : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have field := unionField F Ω
  have comparison := largerDegree F Ω
  have test := repair F Ω
  have pass (d : ℕ) (hd : 0 < d) : ∃ i, d ∣ Nat.factorial i :=
    ⟨d, Nat.dvd_factorial hd le_rfl⟩
  have full := (test _ Nat.factorial_pos).mpr pass
  have shifted (d : ℕ) (hd : 0 < d) : ∃ n : ℕ, d ∣ (n+1).factorial :=
    ⟨d, Nat.dvd_factorial hd (Nat.le_succ _)⟩
  obtain ⟨strict, directed, allStages⟩ := shiftedFactorials F Ω
  exact ⟨pos, inc, dir, ⟨z, hz, fun i hi => miss ⟨i, hi⟩⟩, noThree, proper,
    field, comparison, test, pass, full, strict, directed, shifted, allStages⟩

end Arche.Lessons.DirectedUnion
