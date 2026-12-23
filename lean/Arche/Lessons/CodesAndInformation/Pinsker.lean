import Mathlib

namespace Arche.Lessons.CodesAndInformation.Pinsker
open Finset Real
noncomputable section
variable {ι : Type*}

-- Zero-mass summands vanish by multiplication.
def D (s : Finset ι) (p q : ι → ℝ) :=
  ∑ i ∈ s, p i * log (p i / q i)

/-- prob.codes.divergence.proof (a). The tangent inequality, including rigidity. -/
theorem divergence (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∀ i ∈ s, 0 < p i → 0 < q i)
    (P : ∑ i ∈ s, p i = 1) (Q : ∑ i ∈ s, q i ≤ 1) :
    0 ≤ D s p q ∧ (D s p q = 0 ↔ ∀ i ∈ s, p i = q i) := by
  have tangent (i) (hi : i ∈ s) :
      p i - q i ≤ p i * log (p i / q i) ∧
      (p i ≠ q i → p i - q i < p i * log (p i / q i)) := by
    rcases (hp i hi).eq_or_lt with h|h
    · rw [← h]
      simp only [zero_sub, zero_mul]
      exact ⟨neg_nonpos.mpr (hq i hi), fun ne => neg_neg_of_pos ((hq i hi).lt_of_ne ne)⟩
    have t := div_pos (hs i hi h) h
    rw [← neg_neg (log (p i / q i)), ← log_inv, inv_div] -- inversion
    have e : p i * (q i / p i - 1) = q i - p i := by field_simp
    constructor
    · linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos t) h.le]
    · intro ne
      have u := log_lt_sub_one_of_pos t (mt (div_eq_one_iff_eq h.ne').mp (Ne.symm ne))
      linarith [mul_lt_mul_of_pos_left u h]
  have low : 0 ≤ ∑ i ∈ s, (p i - q i) := by rw [sum_sub_distrib, P]; linarith
  refine ⟨low.trans (sum_le_sum fun i hi => (tangent i hi).1), ?_, ?_⟩
  · intro eq i hi
    by_contra ne
    exact (low.trans_lt (sum_lt_sum (fun j hj => (tangent j hj).1)
      ⟨i, hi, (tangent i hi).2 ne⟩)).ne eq.symm
  · intro eq
    apply sum_eq_zero
    intro i hi
    rw [eq i hi]
    by_cases h : q i = 0 <;> simp [h]

/-- prob.codes.divergence.proof (b). Normalize both lists and clear the total. -/
theorem logSum (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 < q i)
    (P : 0 < ∑ i ∈ s, p i) :
    (∑ i ∈ s, p i) * log ((∑ i ∈ s, p i) / ∑ i ∈ s, q i) ≤ D s p q := by
  have Q := sum_pos hq (show s.Nonempty from by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at P)
  let a := ∑ i ∈ s, p i
  let b := ∑ i ∈ s, q i
  have ha : 0 < a := P
  have hb : 0 < b := Q
  have d := (divergence s (fun i => p i / a) (fun i => q i / b)
    (fun i hi => div_nonneg (hp i hi) ha.le)
    (fun i hi => (div_pos (hq i hi) hb).le)
    (fun i hi _ => div_pos (hq i hi) hb)
    (by rw [← sum_div, div_self P.ne'])
    (by rw [← sum_div, div_self Q.ne'])).1
  have e : a * D s (fun i => p i / a) (fun i => q i / b) =
      D s p q - a * log (a / b) := by
    unfold D
    rw [mul_sum, show a * log (a / b) = ∑ i ∈ s, p i * log (a / b) from
      sum_mul s p _, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : p i = 0
    · simp [h]
    have k := (hq i hi).ne'
    rw [log_div (div_ne_zero h ha.ne') (div_ne_zero k hb.ne'),
      log_div h ha.ne', log_div k hb.ne', log_div h k, log_div ha.ne' hb.ne']
    field_simp
    ring
  exact sub_nonneg.mp (e ▸ mul_nonneg ha.le d : 0 ≤ D s p q - a * log (a / b))

private def g (a x : ℝ) :=
  a * (log a - log x) + (1-a) * (log (1-a) - log (1-x)) - 2*(a-x)^2

private def slopeG (a x : ℝ) := (x-a)*(1/(x*(1-x))-4)

private lemma binary (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b < 1) :
    2*(a-b)^2 ≤ a * log (a/b) + (1-a) * log ((1-a)/(1-b)) := by
  have zero : g a a = 0 := by simp [g]
  have cont (x : ℝ) (hx : a ≤ x ∧ x < 1 ∨ x ≤ a ∧ 0 < x) : ContinuousAt (g a) x := by
    have h₁ : ContinuousAt (fun y => a * (log a - log y)) x := by
      by_cases h : a = 0
      · simp [h, continuousAt_const]
      have : x ≠ 0 := by rcases hx with h'|h' <;> grind
      fun_prop
    have h₂ : ContinuousAt (fun y => (1-a) * (log (1-a) - log (1-y))) x := by
      by_cases h : 1-a = 0
      · simp [h, continuousAt_const]
      have : 1-x ≠ 0 := by rcases hx with h'|h' <;> grind
      fun_prop
    exact (h₁.add h₂).sub (by fun_prop : ContinuousAt (fun y => 2*(a-y)^2) x)
  have derivG (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt (g a) (slopeG a x) x := by
    have u := hx.1.ne'
    have v := (sub_pos.mpr hx.2).ne'
    have id' := hasDerivAt_id' x
    have h := ((((id'.log u).const_sub (log a)).const_mul a).add
      ((((id'.const_sub 1).log v).const_sub (log (1-a))).const_mul (1-a))).sub
      (((id'.const_sub a).pow 2).const_mul 2)
    convert h using 1
    · rfl
    unfold slopeG
    field_simp
    ring
  have bracket (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ 1/(x*(1-x))-4 := by
    apply sub_nonneg.mpr
    rw [le_div_iff₀ (mul_pos hx.1 (sub_pos.mpr hx.2))]
    nlinarith [sq_nonneg (2*x-1)]
  have minimum : g a a ≤ g a b := by
    rcases lt_trichotomy a b with h|h|h
    · obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (g a) (slopeG a) h
        (fun x hx => (cont x (.inl ⟨hx.1, hx.2.trans_lt hb'⟩)).continuousWithinAt)
        (fun x hx => derivG x ⟨ha.trans_lt hx.1, hx.2.trans hb'⟩)
      have pos : 0 ≤ slopeG a x := mul_nonneg (sub_nonneg.mpr hx.1.le)
        (bracket x ⟨ha.trans_lt hx.1, hx.2.trans hb'⟩)
      rw [e, le_div_iff₀ (sub_pos.mpr h)] at pos
      linarith
    · rw [h]
    · obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (g a) (slopeG a) h
        (fun x hx => (cont x (.inr ⟨hx.2, hb.trans_le hx.1⟩)).continuousWithinAt)
        (fun x hx => derivG x ⟨hb.trans hx.1, hx.2.trans_le ha'⟩)
      have neg : slopeG a x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le)
        (bracket x ⟨hb.trans hx.1, hx.2.trans_le ha'⟩)
      rw [e, div_le_iff₀ (sub_pos.mpr h)] at neg
      linarith
  have split (t y : ℝ) (hy : y ≠ 0) : t * log (t/y) = t * (log t - log y) := by
    by_cases ht : t = 0
    · simp [ht]
    rw [log_div ht hy]
  rw [zero] at minimum
  rw [split _ _ hb.ne', split _ _ (sub_pos.mpr hb').ne']
  exact sub_nonneg.mp minimum

private lemma block (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i) :
    ((∑ i ∈ s, p i) * log ((∑ i ∈ s, p i) / ∑ i ∈ s, q i) ≤ D s p q) ∧
    ((∑ i ∈ s, q i) = 0 → (∑ i ∈ s, p i) = 0) := by
  let t := s.filter fun i => 0 < q i
  have vanish (i) (hi : i ∈ s) (h : i ∉ t) : p i = 0 ∧ q i = 0 := by
    have hh : ¬ 0 < q i := fun hi' => h (mem_filter.mpr ⟨hi,hi'⟩)
    exact ⟨le_antisymm (le_of_not_gt (mt (hs i) hh)) (hp i),
      le_antisymm (le_of_not_gt hh) (hq i)⟩
  have sub : t ⊆ s := filter_subset _ _
  have P := sum_subset (f := p) sub (fun i hi h => (vanish i hi h).1)
  have Q := sum_subset (f := q) sub (fun i hi h => (vanish i hi h).2)
  have d : D t p q = D s p q := sum_subset sub fun i hi h => by
    rw [(vanish i hi h).1, zero_mul]
  rw [← P, ← Q, ← d]
  have pos : ∀ i ∈ t, 0 < q i := fun i hi => (mem_filter.mp hi).2
  rcases (sum_nonneg (s := t) (fun i _ => hp i)).eq_or_lt with h|h
  · have z := (sum_eq_zero_iff_of_nonneg (s := t) (fun i _ => hp i)).mp h.symm
    rw [← h, zero_mul]
    exact ⟨le_of_eq (sum_eq_zero fun i hi => by rw [z i hi, zero_mul]).symm, fun _ => rfl⟩
  have ne : t.Nonempty := by
    by_contra ht
    simp [not_nonempty_iff_eq_empty.mp ht] at h
  exact ⟨logSum t p q (fun i _ => hp i) pos h, fun e => absurd e (sum_pos pos ne).ne'⟩

/-- prob.codes.pinsker.proof. Group by an event, then minimize the binary gap. -/
theorem pinsker [Fintype ι] [DecidableEq ι] (A : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 < p i → 0 < q i)
    (P : ∑ i, p i = 1) (Q : ∑ i, q i = 1) :
    |(∑ i ∈ A, p i) - ∑ i ∈ A, q i| ≤ √(D univ p q / 2) := by
  have left := block A p q hp hq hs
  have right := block Aᶜ p q hp hq hs
  have comp (f : ι → ℝ) (h : ∑ i, f i = 1) :
      ∑ i ∈ Aᶜ, f i = 1 - ∑ i ∈ A, f i := by
    linarith [sum_add_sum_compl A f]
  rw [comp p P, comp q Q] at right
  have grouped := add_le_add left.1 right.1
  unfold D at grouped
  rw [sum_add_sum_compl] at grouped
  have bound (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (h : ∑ i, f i = 1) :
      (∑ i ∈ A, f i) ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun i _ _ => hf i)).trans_eq h
  have nonneg := (divergence univ p q (fun i _ => hp i) (fun i _ => hq i)
    (fun i _ => hs i) P Q.le).1
  apply (le_sqrt (abs_nonneg _) (by positivity)).mpr
  rw [sq_abs]
  rcases (sum_nonneg (s := A) (fun i _ => hq i)).eq_or_lt with h|h
  · rw [left.2 h.symm, ← h, sub_self, zero_pow (by decide)]
    positivity
  rcases (bound q hq Q).eq_or_lt with e|e
  · have u := right.2 (by rw [e, sub_self])
    rw [e, (sub_eq_zero.mp u).symm, sub_self, zero_pow (by decide)]
    positivity
  have b := (binary _ _ (sum_nonneg fun i _ => hp i) (bound p hp P) h e).trans grouped
  unfold D
  linarith
end
end Arche.Lessons.CodesAndInformation.Pinsker
