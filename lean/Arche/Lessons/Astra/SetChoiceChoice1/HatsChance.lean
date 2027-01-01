import Arche.Lessons.Next.N8Choice.Switches

namespace Arche.Lessons.Astra.SetChoiceChoice1.HatsChance

open Set _root_.MeasureTheory
open scoped ENNReal
open Arche.Lessons.Next.N12Chance
open Arche.Lessons.Next.N12Chance.Endless (C toss)
open Arche.Lessons.Next.N8Choice.Switches (Fair preserving)

def right (guess : ℕ → C → Bool) (n : ℕ) : Set C :=
  {u | guess n u = u n}

def blind (guess : ℕ → C → Bool) : Prop :=
  ∀ n u v, (∀ k, k ≠ n → u k = v k) → guess n u = guess n v

lemma flip_right (guess : ℕ → C → Bool) (h : blind guess) (n : ℕ) :
    Endless.flip n ⁻¹' right guess n = (right guess n)ᶜ := by
  ext u
  have he := h n (Endless.flip n u) u (fun k hk => by simp [Endless.flip, hk])
  change guess n (Endless.flip n u) = Endless.flip n u n ↔ ¬ guess n u = u n
  rw [he]
  simp only [Endless.flip]
  cases u n <;> cases guess n u <;> decide

lemma half_right {P : Measure C} [IsProbabilityMeasure P] (hP : Fair P)
    {guess : ℕ → C → Bool} (h : blind guess) {n : ℕ}
    (hm : NullMeasurableSet (right guess n) P) : P (right guess n) = 2⁻¹ := by
  have he : P (right guess n)ᶜ = P (right guess n) := by
    rw [← flip_right guess h n]
    exact (preserving hP n).measure_preimage hm
  have hs := measure_add_measure_compl₀ hm
  rw [he, ← two_mul, measure_univ] at hs
  rw [← one_mul (P (right guess n)), ← ENNReal.inv_mul_cancel (a := 2) (by simp) (by simp),
    mul_assoc, hs, mul_one]

/-- set.choice.hats-chance.proof, also for the completion of the fair coin measure. -/
theorem certificate {P : Measure C} [IsProbabilityMeasure P] (hP : Fair P)
    (guess : ℕ → C → Bool) (h : blind guess)
    (herrors : ∀ u : C, {n | guess n u ≠ u n}.Finite) :
    {n | NullMeasurableSet (right guess n) P}.Finite ∧
      ∀ n, NullMeasurableSet (right guess n) P → P (right guess n) = 2⁻¹ := by
  classical
  refine ⟨?_, fun _ hm => half_right hP h hm⟩
  let I : Set ℕ := {n | NullMeasurableSet (right guess n) P}
  change I.Finite
  by_contra hi
  let B (m : ℕ) : Set C := {u | ∀ n ∈ I, m ≤ n → u ∈ right guess n}
  have mono : Monotone B := fun a b hab u hu n hn hbn => hu n hn (hab.trans hbn)
  have covers : (⋃ m, B m) = univ := by
    apply eq_univ_iff_forall.mpr
    intro u
    obtain ⟨k, hk⟩ := (herrors u).bddAbove
    refine mem_iUnion.mpr ⟨k + 1, fun n _ hkn => ?_⟩
    by_contra he
    have := hk (show n ∈ {n | guess n u ≠ u n} from he)
    omega
  have bounded (m : ℕ) : P (B m) ≤ 2⁻¹ := by
    obtain ⟨n, hn, hmn⟩ := (show I.Infinite from hi).exists_gt m
    calc
      P (B m) ≤ P (right guess n) := measure_mono (show B m ⊆ right guess n from
        fun _ hu => hu n hn hmn.le)
      _ = 2⁻¹ := half_right hP h hn
  have total : (1 : ℝ≥0∞) ≤ 2⁻¹ := by
    rw [← measure_univ (μ := P), ← covers, mono.measure_iUnion]
    exact iSup_le bounded
  exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 2⁻¹) total

theorem fair_coin_certificate (guess : ℕ → C → Bool) (h : blind guess)
    (herrors : ∀ u : C, {n | guess n u ≠ u n}.Finite) :
    {n | NullMeasurableSet (right guess n) toss}.Finite ∧
      ∀ n, NullMeasurableSet (right guess n) toss → toss (right guess n) = 2⁻¹ :=
  certificate (fun _ w => Arche.Lessons.Next.N12Chance.Endless.toss_cyl w) guess h herrors

end Arche.Lessons.Astra.SetChoiceChoice1.HatsChance
