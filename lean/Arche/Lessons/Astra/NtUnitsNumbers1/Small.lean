import Arche.Lessons.Astra.NtUnitsNumbers1.Factors

namespace Arche.Lessons.Astra.NtUnitsNumbers1.Small
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtUnitsNumbers1.Shared
open NumberField NumberField.InfinitePlace Module
open scoped IntermediateField nonZeroDivisors
open Arche.Lessons.Astra.NtUnitsNumbers1.Whole
open Arche.Lessons.Frobenius.Factorisation
open Arche.Lessons.Astra.NtUnitsNumbers1.Factors

/-! Step 2, continued. Identify the small ideals by computing generator norms. -/

lemma N2 : Algebra.norm ℤ (2 - τ) = 2 := by
  simpa [sub_eq_add_neg, add_comm] using norm_int (2) (-1) (0)

lemma N3 : Algebra.norm ℤ (3+2*τ+τ^2) = 3 := by
  simpa [sub_eq_add_neg, add_comm] using norm_int (3) (2) (1)

lemma N5 : Algebra.norm ℤ (τ-1) = 5 := by
  simpa [sub_eq_add_neg, add_comm] using norm_int (-1) (1) (0)

lemma N71 : Algebra.norm ℤ (τ+1) = 7 := by
  simpa [sub_eq_add_neg, add_comm] using norm_int (1) (1) (0)

lemma N72 : Algebra.norm ℤ (7+4*τ+2*τ^2) = 7 := by
  simpa [sub_eq_add_neg, add_comm] using norm_int (7) (4) (2)

lemma N74 : Algebra.norm ℤ (13+7*τ+4*τ^2) = 7 := by
  simpa [sub_eq_add_neg, add_comm] using norm_int (13) (7) (4)

lemma N14 : Algebra.norm ℤ (τ+2) = 14 := by
  simpa [sub_eq_add_neg, add_comm] using norm_int (2) (1) (0)

lemma N70 : Algebra.norm ℤ (τ+4) = 70 := by
  simpa [sub_eq_add_neg, add_comm] using norm_int (4) (1) (0)

lemma idealNorm {x : 𝓞 K} {p : ℕ} (h : Algebra.norm ℤ x = p) :
    Ideal.absNorm (Ideal.span {x}) = p := by
  rw [Ideal.absNorm_span_singleton, h, Int.natAbs_natCast]

lemma ofNorm {P : Ideal (𝓞 K)} {p : ℕ} (h : Ideal.absNorm P = p) (hp : p.Prime) :
    P.IsPrime ∧ (p : 𝓞 K) ∈ P := by
  have pri := Ideal.isPrime_of_irreducible_absNorm (I := P)
    (by rw [h]; exact hp.prime.irreducible)
  exact ⟨pri, h ▸ Ideal.absNorm_mem P⟩

lemma primeTwo : (Ideal.span {2-τ}).IsPrime ∧ Ideal.absNorm (Ideal.span {2-τ}) = 2 := by
  have n : Ideal.absNorm (Ideal.span {2-τ}) = 2 := idealNorm (by simpa using N2)
  exact ⟨(ofNorm n Nat.prime_two).1, n⟩

lemma primeFive : (Ideal.span {τ-1}).IsPrime ∧ Ideal.absNorm (Ideal.span {τ-1}) = 5 := by
  have n : Ideal.absNorm (Ideal.span {τ-1}) = 5 := idealNorm (by simpa using N5)
  exact ⟨(ofNorm n (by decide)).1, n⟩

lemma aboveTwo {P : Ideal (𝓞 K)} (h : P.IsPrime) (hm : (2 : 𝓞 K) ∈ P) :
    P = Ideal.span {2-τ} := by
  obtain ⟨pri, mem⟩ := ofNorm primeTwo.2 Nat.prime_two
  exact (ramified (p := 2) (by decide) h (by simpa using hm)).trans
    (ramified (p := 2) (by decide) pri mem).symm

lemma aboveThree {P : Ideal (𝓞 K)} (h : P.IsPrime) (hm : (3 : 𝓞 K) ∈ P) :
    P = Ideal.span {3+2*τ+τ^2} := by
  have n : Ideal.absNorm (Ideal.span {3+2*τ+τ^2}) = 3 := idealNorm (by simpa using N3)
  obtain ⟨pri, mem⟩ := ofNorm n Nat.prime_three
  exact (ramified (p := 3) (by decide) h (by simpa using hm)).trans
    (ramified (p := 3) (by decide) pri mem).symm

lemma aboveFive {P : Ideal (𝓞 K)} (h : P.IsPrime) (hm : (5 : 𝓞 K) ∈ P)
    (hn : Ideal.absNorm P ≤ 8) : P = Ideal.span {τ-1} := by
  obtain ⟨pri, mem⟩ := ofNorm primeFive.2 (by decide)
  exact (five h hm hn).trans
    (five pri (by simpa using mem) (by rw [primeFive.2]; decide)).symm

theorem onlyTwo {P : Ideal (𝓞 K)} (n : Ideal.absNorm P = 2) : P = Ideal.span {2-τ} := by
  obtain ⟨pri, mem⟩ := ofNorm n Nat.prime_two
  exact aboveTwo pri (by simpa using mem)

theorem onlyFive {P : Ideal (𝓞 K)} (n : Ideal.absNorm P = 5) : P = Ideal.span {τ-1} := by
  obtain ⟨pri, mem⟩ := ofNorm n (by decide)
  exact aboveFive pri (by simpa using mem) (by omega)

/-- For each remaining prime above seven, give the quotient in the text explicitly. -/
lemma quotTwo : τ+2 = (2-τ)*(7+4*τ+2*τ^2) := by
  linear_combination 2*τ_cube

lemma quotFour : τ+4 = (2-τ)*(τ-1)*(13+7*τ+4*τ^2) := by
  linear_combination (4*τ-5)*τ_cube

lemma sevenGenerator {P : Ideal (𝓞 K)} (pri : P.IsPrime) {x y : 𝓞 K}
    (gen : P = Ideal.span {(7 : 𝓞 K), x}) (factor : y ∣ x)
    (ny : Algebra.norm ℤ y = 7) : P = Ideal.span {y} := by
  have n : Ideal.absNorm (Ideal.span {y}) = 7 := idealNorm (by simpa using ny)
  have seven_mem : (7 : 𝓞 K) ∈ Ideal.span {y} := by
    simpa using (ofNorm n (by decide)).2
  have nz : P ≠ ⊥ := by
    have H : (7 : 𝓞 K) ∈ P := by rw [gen]; exact Ideal.subset_span (by simp)
    intro e
    rw [e, Ideal.mem_bot] at H
    exact (by norm_num : (7 : 𝓞 K) ≠ 0) H
  refine (pri.isMaximal nz).eq_of_le (fun e => ?_) ?_
  · rw [Ideal.absNorm_eq_one_iff.mpr e] at n
    contradiction
  · rw [gen, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨seven_mem, Ideal.mem_span_singleton.mpr factor⟩

lemma aboveSeven {P : Ideal (𝓞 K)} (h : P.IsPrime) (hm : (7 : 𝓞 K) ∈ P) :
    P = Ideal.span {τ+1} ∨ P = Ideal.span {7+4*τ+2*τ^2} ∨
    P = Ideal.span {13+7*τ+4*τ^2} := by
  rcases (seven h hm).2 with e|e|e
  · exact .inl (sevenGenerator h e (dvd_refl _) N71)
  · exact .inr (.inl (sevenGenerator h e (by rw [quotTwo]; exact dvd_mul_left _ _) N72))
  · exact .inr (.inr (sevenGenerator h e (by rw [quotFour]; exact dvd_mul_left _ _) N74))
/-- A rational prime in a nonzero prime ideal can be taken from its norm. -/
lemma below {P : Ideal (𝓞 K)} (pri : P.IsPrime) (ne : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P ∧ p ∣ Ideal.absNorm P := by
  have nz : Ideal.absNorm P ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr ne
  let s := (Ideal.absNorm P).primeFactorsList
  have h : ((s.map (Nat.cast : ℕ → 𝓞 K) : List (𝓞 K)) : Multiset (𝓞 K)).prod ∈ P := by
    simpa [s, ← Nat.cast_list_prod, Nat.prod_primeFactorsList nz] using Ideal.absNorm_mem P
  obtain ⟨x, hx, xm⟩ := (pri.multiset_prod_mem_iff_exists_mem _).mp h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp, xm, Nat.dvd_of_mem_primeFactorsList hp⟩

theorem smallPrime {P : Ideal (𝓞 K)} (pri : P.IsPrime) (ne : P ≠ ⊥)
    (bound : Ideal.absNorm P ≤ 8) : P.IsPrincipal := by
  obtain ⟨p, prime, mem, div⟩ := below pri ne
  have h := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ne)) div).trans bound
  have c : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    interval_cases p <;> first | decide | contradiction
  rcases c with rfl|rfl|rfl|rfl
  · exact ⟨⟨_, aboveTwo pri (by simpa using mem)⟩⟩
  · exact ⟨⟨_, aboveThree pri (by simpa using mem)⟩⟩
  · exact ⟨⟨_, aboveFive pri (by simpa using mem) bound⟩⟩
  · rcases aboveSeven pri (by simpa using mem) with e|e|e <;> exact ⟨⟨_,e⟩⟩

end
end Arche.Lessons.Astra.NtUnitsNumbers1.Small

