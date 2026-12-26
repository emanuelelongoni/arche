import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley1.Rate
open Finset
variable {ι : Type*} [Fintype ι]

/-- Coordinates of the error in an orthonormal eigenbasis. -/
def energy (a z : ι → ℝ) := ∑ i, a i * (z i)^2
def step (a z : ι → ℝ) (t : ℝ) := fun i => (1 - t * a i) * z i
def size (a z : ι → ℝ) := Real.sqrt (energy a z)

theorem certificate [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {m L : ℝ} (hm : 0 < m) (hl : m < L)
    (bounds : ∀ i, m ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ L) :
    let a := hA.eigenvalues
    let q := (L/m - 1)/(L/m + 1)
    (∀ z t, (∀ s : ℝ, 0 ≤ s → energy a (step a z t) ≤ energy a (step a z s)) →
      size a (step a z t) ≤ q * size a z) ∧
    (∀ i j, a i = m → a j = L →
      ∃ z : ℕ → ι → ℝ, 0 < size a (z 0) ∧ ∀ n,
        z (n+1) = step a (z n) (2/(m+L)) ∧
        (∀ t, energy a (z (n+1)) ≤ energy a (step a (z n) t)) ∧
        size a (z (n+1)) = q * size a (z n)) := by
  intro a q
  have hp := hm.trans hl
  have eq : q = (L-m)/(m+L) := by unfold q; field_simp; ring
  have hq : 0 < q := eq.symm ▸ div_pos (sub_pos.mpr hl) (by positivity)
  have nn (z : ι → ℝ) : 0 ≤ energy a z :=
    sum_nonneg fun i _ => mul_nonneg (hm.le.trans (bounds i).1) (sq_nonneg _)
  have sqS (z : ι → ℝ) : size a z ^ 2 = energy a z := Real.sq_sqrt (nn z)
  have pos (z : ι → ℝ) : 0 ≤ size a z := Real.sqrt_nonneg _
  constructor
  · intro z t ht
    apply le_of_sq_le_sq _ (mul_nonneg hq.le (pos z))
    rw [sqS, mul_pow, sqS]
    refine (ht (2/(m+L)) (by positivity)).trans ?_
    unfold energy step
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    obtain ⟨hb,hc⟩ : m ≤ a i ∧ a i ≤ L := bounds i
    have hh : (1 - 2/(m+L) * a i)^2 ≤ q^2 := by
      rw [eq]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hh
      (mul_nonneg (hm.le.trans hb) (sq_nonneg (z i)))]
  · intro i j hi hj
    have hij : i ≠ j := by intro e; subst j; exact hl.ne (hi.symm.trans hj)
    let z (n : ℕ) (k : ι) := if k = i then q^n/m else if k = j then (-q)^n/L else 0
    have calcE (n : ℕ) (t : ℝ) : energy a (step a (z n) t) =
        (1-t*m)^2*(q^n)^2/m + (1-t*L)^2*(q^n)^2/L := by
      unfold energy
      rw [← sum_subset (subset_univ ({i,j} : Finset ι)) (by
        intro k _ hk
        simp at hk
        simp [step,z,hk.1,hk.2])]
      simp [sum_pair hij, step,z,hij.symm,hi,hj,mul_pow,div_pow,← pow_mul,
        show ∀ k : ℕ, (-q)^(k*2) = q^(k*2) from fun k => by rw [mul_comm,pow_mul,neg_sq,pow_mul]]
      field_simp
    have raw (n : ℕ) : energy a (z n) = (q^n)^2/m + (q^n)^2/L := by
      have ez : step a (z n) 0 = z n := by ext k; simp [step]
      simpa [ez] using calcE n 0
    refine ⟨z, Real.sqrt_pos.mpr (by rw [raw]; positivity), fun n => ?_⟩
    have recu : z (n+1) = step a (z n) (2/(m+L)) := by
      funext k
      by_cases h : k = i
      · subst k; simp [step,z,hi,pow_succ,eq]; field_simp; ring
      by_cases h' : k = j
      · subst k; simp [step,z,hj,h,pow_succ,eq]; field_simp; ring
      simp [step,z,h,h']
    refine ⟨recu, ?_, ?_⟩
    · intro t
      rw [recu, calcE, calcE, ← sub_nonneg]
      convert mul_nonneg (mul_nonneg (sq_nonneg (q^n)) (add_pos hm hp).le)
        (sq_nonneg (t-2/(m+L))) using 1
      field_simp
      ring
    · apply (sq_eq_sq₀ (pos _) (mul_nonneg hq.le (pos _))).mp
      rw [sqS, mul_pow, sqS, raw, raw, pow_succ]
      ring
end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley1.Rate
