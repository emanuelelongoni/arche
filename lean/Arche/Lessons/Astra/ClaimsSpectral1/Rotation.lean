import Mathlib

namespace Arche.Lessons.Astra.ClaimsSpectral1.Rotation

open Real Matrix Finset

noncomputable section

variable {ι : Type*} [DecidableEq ι] (p q : ι)

/-- Multiply on the left by the transpose of the plane rotation. -/
def rows (B : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ := Matrix.of fun i j =>
  if i = p then cos t * B p j + sin t * B q j
  else if i = q then cos t * B q j - sin t * B p j
  else B i j

/-- Change both indices, i.e. apply the same rotation to both basis lists. -/
def turn (B : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (rows p q (rows p q B t)ᵀ t)ᵀ

variable {p q : ι}

lemma pair (hp : p ≠ q) (B : Matrix ι ι ℝ) (t : ℝ) (j : ι) :
    rows p q B t p j ^ 2 + rows p q B t q j ^ 2 = B p j ^ 2 + B q j ^ 2 := by
  simp [rows, hp.symm]
  linear_combination (B p j ^ 2 + B q j ^ 2) * sin_sq_add_cos_sq t

variable [Fintype ι]

lemma apart (hp : p ≠ q) (f g : ι → ℝ) (h : ∀ i, i ≠ p → i ≠ q → f i = g i) :
    (∑ i, f i) - (∑ i, g i) = (f p + f q) - (g p + g q) := by
  have hq : q ∈ univ.erase p := mem_erase.mpr ⟨hp.symm, mem_univ _⟩
  have he : ∑ i ∈ (univ.erase p).erase q, f i = ∑ i ∈ (univ.erase p).erase q, g i :=
    sum_congr rfl fun i hi => h i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
  rw [← sum_erase_add _ f (mem_univ p), ← sum_erase_add _ g (mem_univ p),
      ← sum_erase_add _ f hq, ← sum_erase_add _ g hq, he]
  ring

def total (B : Matrix ι ι ℝ) := ∑ i, ∑ j, B i j ^ 2

lemma same (hp : p ≠ q) (B : Matrix ι ι ℝ) (t : ℝ) :
    total (rows p q B t) = total B := by
  unfold total
  rw [sum_comm, sum_comm (f := fun i j => B i j ^ 2)]
  refine sum_congr rfl fun j _ => sub_eq_zero.mp ?_
  rw [apart hp _ _ (by intro i hi hj; simp [rows, hi, hj]), pair hp, sub_self]

omit [DecidableEq ι] in
lemma trans (B : Matrix ι ι ℝ) : total Bᵀ = total B := by
  unfold total
  rw [sum_comm]
  rfl

def off (B : Matrix ι ι ℝ) := ∑ i, ∑ j ∈ univ.erase i, B i j ^ 2

lemma decomp (B : Matrix ι ι ℝ) : off B + (∑ i, B i i ^ 2) = total B := by
  unfold off total
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_erase_add _ (fun j => B i j ^ 2) (mem_univ i)

theorem certificate (B : Matrix ι ι ℝ) (h : B.IsSymm) (hp : p ≠ q) :
    ∃ t ∈ Set.Icc (0 : ℝ) (π/2), turn p q B t p q = 0 ∧
      off (turn p q B t) = off B - 2 * B p q ^ 2 := by
  have hs : B q p = B p q := congrArg (fun A : Matrix ι ι ℝ => A p q) h.eq
  let f := fun t => turn p q B t p q
  have hc : Continuous f := by
    simp [f, turn, rows, hp.symm]
    fun_prop
  have hz : f 0 = B p q := by simp [f, turn, rows, hp.symm]
  have he : f (π/2) = -B p q := by simp [f, turn, rows, hp.symm, hs]
  have ha : (0:ℝ) ≤ π/2 := by positivity
  have hex : (0 : ℝ) ∈ f '' Set.Icc 0 (π/2) := by
    rcases le_total (B p q) 0 with hb | hb
    · apply intermediate_value_Icc ha hc.continuousOn
      rw [hz, he]
      exact ⟨hb, by linarith⟩
    · apply intermediate_value_Icc' ha hc.continuousOn
      rw [hz, he]
      exact ⟨by linarith, hb⟩
  obtain ⟨t, ht, hzero⟩ := hex
  let A := turn p q B t
  change A p q = 0 at hzero
  refine ⟨t, ht, hzero, ?_⟩
  have hz' : A q p = 0 := by
    rw [← hzero]
    simp [A, turn, rows, hp.symm, hs, Function.swap]
    ring
  have diag : A p p ^ 2 + A q q ^ 2 = B p p ^ 2 + B q q ^ 2 + 2 * B p q ^ 2 := by
    have h1 := pair hp (rows p q B t)ᵀ t p
    have h2 := pair hp (rows p q B t)ᵀ t q
    change A p p ^ 2 + A p q ^ 2 = rows p q B t p p ^ 2 + rows p q B t p q ^ 2 at h1
    change A q p ^ 2 + A q q ^ 2 = rows p q B t q p ^ 2 + rows p q B t q q ^ 2 at h2
    have h3 := pair hp B t p
    rw [hs] at h3
    rw [hzero] at h1
    rw [hz'] at h2
    linarith [pair hp B t q]
  have d := apart hp (fun i => A i i ^ 2) (fun i => B i i ^ 2)
    (by intro i hi hj; simp [A, turn, rows, hi, hj])
  have ha' : total A = total B := by
    unfold A turn
    rw [trans, same hp, trans, same hp]
  change off A = _
  linarith [decomp A, decomp B]

end

end Arche.Lessons.Astra.ClaimsSpectral1.Rotation
