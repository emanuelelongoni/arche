import Arche

open Arche.FiniteTowers IntermediateField Polynomial Module

variable (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

example {d : ℕ} (hd : 0 < d) :
    Nat.card (K F Ω d) = Fintype.card F ^ d ∧ finrank F (K F Ω d) = d ∧
    ∀ E : Subfield Ω, Nat.card E = Fintype.card F ^ d → E = (K F Ω d).toSubfield :=
  ⟨stageCard F Ω hd, stageDegree F Ω hd, uniqueSubfield F Ω hd⟩

example {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    K F Ω d ≤ K F Ω m ↔ d ∣ m :=
  inclusionTest F Ω hd hm

variable (a : ℕ → ℕ) (ha : ∀ i, 0 < a i)

example (h : ∀ i j, ∃ k, a i ∣ a k ∧ a j ∣ a k) :
    ∃ U : IntermediateField F Ω, ∀ x : Ω, x ∈ U ↔ ∃ i, x ∈ K F Ω (a i) :=
  unionField F Ω a ha h

example {d : ℕ} (hd : 0 < d) :
    (K F Ω d : Set Ω) ⊆ stages F Ω a ↔ ∃ i, d ∣ a i :=
  captured F Ω a ha hd

-- No monotonicity or directedness hypothesis.
example :
    stages F Ω a = Set.univ ↔ ∀ d : ℕ, 0 < d → ∃ i, d ∣ a i :=
  repair F Ω a ha

example :
    StrictMono (fun i : ℕ ↦ (2:ℕ) ^ i) ∧
    (∀ i j : ℕ, ∃ k : ℕ, (2:ℕ) ^ i ∣ 2 ^ k ∧ (2:ℕ) ^ j ∣ 2 ^ k) ∧
    (∃ z : Ω, F⟮z⟯ = K F Ω 3 ∧ z ∉ stages F Ω (fun i ↦ 2 ^ i)) ∧
    stages F Ω (fun i ↦ 2 ^ i) ≠ Set.univ :=
  missingCubic F Ω

example : stages F Ω Nat.succ = Set.univ ∧ stages F Ω Nat.factorial = Set.univ :=
  ⟨allPositive F Ω, factorials F Ω⟩

example (d : ℕ) (hd : 0 < d) :
    (K F Ω d : Set Ω) ⊆ stages F Ω (fun i ↦ 3 ^ i) ↔ ∃ j : ℕ, d = 3 ^ j :=
  thirds F Ω hd

example :
    Irreducible (X : F[X]) ∧ (X : F[X]).natDegree = 1 ∧
    IsSplittingField F F (X : F[X]) ∧ ¬ IsSplittingField F (K F Ω 2) (X : F[X]) :=
  linearCounterexample F Ω

example (hq : Fintype.card F = 2) :
    Nat.card (K F Ω 3) = 8 ∧ ¬ (K F Ω 3 : Set Ω) ⊆ stages F Ω (fun i ↦ 2 ^ i) :=
  eight F Ω hq

example (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    IsAlgClosure (K F Ω m) Ω ∧ IsAlgClosure (K F Ω n) Ω ∧
    stages F Ω (fun i ↦ i.succ * (m * n)) = Set.univ :=
  commonMultiples F Ω hm hn

-- Check the joins in the supplied arguments at the actual stages.
example : ∃ U : IntermediateField F Ω, ∀ x : Ω, x ∈ U ↔ ∃ i : ℕ, x ∈ K F Ω i.succ :=
  unionField F Ω Nat.succ Nat.succ_pos positiveDirected

example : ¬ (K F Ω (Nat.factorial 3) : Set Ω) ⊆ stages F Ω (fun i ↦ 2 ^ i) := by
  obtain ⟨z, hz, miss⟩ := (missingCubic F Ω).2.2.1
  have h : K F Ω 3 ≤ K F Ω (Nat.factorial 3) :=
    (inclusionTest F Ω (by decide) (Nat.factorial_pos 3)).mpr (by decide)
  exact fun sub ↦ miss (sub (h (hz ▸ mem_adjoin_simple_self F z)))

example (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    K F Ω m ≤ K F Ω (k * (m * n)) ∧ K F Ω n ≤ K F Ω (k * (m * n)) := by
  have hp := Nat.mul_pos hk (Nat.mul_pos hm hn)
  exact ⟨(inclusionTest F Ω hm hp).mpr (dvd_mul_of_dvd_right (dvd_mul_right m n) k),
    (inclusionTest F Ω hn hp).mpr (dvd_mul_of_dvd_right (dvd_mul_left n m) k)⟩

#print axioms Arche.FiniteTowers.inclusionTest
#print axioms Arche.FiniteTowers.uniqueSubfield
#print axioms Arche.FiniteTowers.unionField
#print axioms Arche.FiniteTowers.linearCounterexample
#print axioms Arche.FiniteTowers.repair
#print axioms Arche.FiniteTowers.missingCubic
#print axioms Arche.FiniteTowers.factorials
#print axioms Arche.FiniteTowers.thirds

example :
    (∀ n m : ℕ, 0 < m → (K F Ω n.factorial ≤ K F Ω m ↔ n.factorial ∣ m)) ∧
    (Nat.factorial 3 < 8 ∧ ¬ Nat.factorial 3 ∣ 8 ∧ ¬ K F Ω (Nat.factorial 3) ≤ K F Ω 8) ∧
    (∀ i : ℕ, 0 < (2:ℕ)^i) ∧ StrictMono (fun i : ℕ ↦ (2:ℕ)^i) ∧
    (∀ i j : ℕ, ∃ k : ℕ, (2:ℕ)^i ∣ 2^k ∧ (2:ℕ)^j ∣ 2^k) ∧
    (∀ n : ℕ, ∃ i : ℕ, n.factorial < 2^i) ∧
    (∃ z : Ω, F⟮z⟯ = K F Ω 3 ∧ (∀ i : ℕ, z ∉ K F Ω (2^i)) ∧
      ∀ n : ℕ, 3 ≤ n → z ∈ K F Ω n.factorial) ∧
    (∀ n i : ℕ, 3 ≤ n → ¬ K F Ω n.factorial ≤ K F Ω (2^i)) := factorialStages F Ω

#print axioms Arche.FiniteTowers.factorialStages
