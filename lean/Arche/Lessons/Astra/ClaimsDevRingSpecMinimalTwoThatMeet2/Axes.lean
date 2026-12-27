import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet2.Axes
open MvPolynomial
noncomputable section

abbrev P := MvPolynomial Bool ℚ
def I : Ideal P := Ideal.span {X false * X true}
abbrev R := P ⧸ I
def π : P →+* R := Ideal.Quotient.mk I
def x := π (X false)
def y := π (X true)
def axis (i : Bool) := Ideal.span {π (X i)}
def Partner (a : R) := ∃ b : R, b ≠ 0 ∧ a * b = 0

lemma xy : x * y = 0 := by
  rw [x, y, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

lemma sub (i : Bool) : I ≤ Ideal.span {X i} := by
  rw [I, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  cases i
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

lemma axis_eq (i : Bool) : axis i = Ideal.map π (Ideal.span {X i}) := by
  rw [Ideal.map_span, Set.image_singleton]; rfl

lemma axis_prime (i : Bool) : (axis i).IsPrime := by
  have hi : (Ideal.span {(X i : P)}).IsPrime := Ideal.isPrime_span_singleton_of_prime prime_X
  rw [axis_eq]
  exact Ideal.isPrime_map_quotientMk_of_isPrime (sub i)

lemma mem_axis (i : Bool) (f : P) : π f ∈ axis i ↔ X i ∣ f := by
  rw [axis_eq, π, Ideal.mem_quotient_iff_mem_sup, sup_eq_left.mpr (sub i),
    Ideal.mem_span_singleton]

lemma meet (a : R) (ha : a ∈ axis false) (hb : a ∈ axis true) : a = 0 := by
  obtain ⟨f, rfl⟩ := (show Function.Surjective π from Ideal.Quotient.mk_surjective) a
  obtain ⟨g, rfl⟩ := (mem_axis _ _).mp ha
  have d := (mem_axis _ _).mp hb
  have h : (X true : P) ∣ g := (X_dvd_mul_iff.mp d).resolve_left (by simp [X_dvd_X])
  obtain ⟨k, rfl⟩ := h
  rw [← mul_assoc, map_mul, map_mul]
  change x * y * π k = 0
  rw [xy, zero_mul]

lemma xnot : x ∉ axis true := by simp [x, mem_axis, X_dvd_X]
lemma ynot : y ∉ axis false := by simp [y, mem_axis, X_dvd_X]

lemma either (J : Ideal R) (hj : J.IsPrime) : axis false ≤ J ∨ axis true ≤ J := by
  simp only [axis, Ideal.span_singleton_le_iff_mem]
  exact hj.mem_or_mem (xy.symm ▸ J.zero_mem : x * y ∈ J)

lemma minimal : minimalPrimes R = {axis false, axis true} := by
  ext J
  rw [minimalPrimes_eq_minimals, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    exact (either J h.1).imp (fun l => le_antisymm (h.2 (axis_prime _) l) l)
      (fun l => le_antisymm (h.2 (axis_prime _) l) l)
  · rintro (rfl|rfl)
    · refine ⟨axis_prime _, fun K hk l => (either K hk).resolve_right fun e => ?_⟩
      exact ynot (l (e (Ideal.mem_span_singleton_self _)))
    · refine ⟨axis_prime _, fun K hk l => (either K hk).resolve_left fun e => ?_⟩
      exact xnot (l (e (Ideal.mem_span_singleton_self _)))

lemma criterion (a : R) : Partner a ↔ a ∈ axis false ∨ a ∈ axis true := by
  constructor
  · rintro ⟨b, hb, e⟩
    by_contra! h
    have m (i : Bool) : a ∈ axis i ∨ b ∈ axis i :=
      (axis_prime i).mem_or_mem (by rw [e]; exact Ideal.zero_mem _)
    exact hb (meet b ((m false).resolve_left h.1) ((m true).resolve_left h.2))
  · simp only [axis, Ideal.mem_span_singleton]
    rintro (⟨k, rfl⟩|⟨k, rfl⟩)
    · refine ⟨y, fun e => ynot (e.symm ▸ Ideal.zero_mem _), ?_⟩
      rw [mul_right_comm, ← x, xy, zero_mul]
    · refine ⟨x, fun e => xnot (e.symm ▸ Ideal.zero_mem _), ?_⟩
      rw [mul_right_comm, ← y, mul_comm y, xy, zero_mul]

def origin : R →+* ℚ := Ideal.Quotient.lift I (eval (fun _ => 0)) (by
  intro f hf
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
  simp)

lemma origin_var (i : Bool) : origin (π (X i)) = 0 := by
  change eval (fun _ => (0 : ℚ)) (X i) = 0
  simp

theorem partners_on_two_axes :
    (∀ a : R, IsNilpotent a → a = 0) ∧
    minimalPrimes R = {Ideal.span {x}, Ideal.span {y}} ∧
    (∀ a : R, Partner a ↔ a ∈ Ideal.span {x} ∨ a ∈ Ideal.span {y}) ∧
    origin x = 0 ∧ origin y = 0 ∧ origin (x + y) = 0 ∧
    x + x * y = x ∧
    Partner (x ^ 2) ∧ ¬ Partner (x + y) ∧ ¬ Partner (1 + x) ∧
    Partner (y ^ 3 + y) ∧ Partner (x + x * y) := by
  have ox : origin x = 0 := origin_var _
  have oy : origin y = 0 := origin_var _
  have ex : x + x * y = x := by rw [xy, add_zero]
  refine ⟨?_, minimal, criterion, ox, oy, by rw [map_add, ox, oy, add_zero], ex,
    ⟨y, fun e => ynot (e.symm ▸ Ideal.zero_mem _), ?_⟩, ?_, ?_,
    ⟨x, fun e => xnot (e.symm ▸ Ideal.zero_mem _), ?_⟩, ?_⟩
  · rintro a ⟨n, hn⟩
    have h (i : Bool) : a ∈ axis i :=
      (axis_prime i).mem_of_pow_mem n (by rw [hn]; exact Ideal.zero_mem _)
    exact meet a (h false) (h true)
  · rw [sq, mul_assoc, xy, mul_zero]
  · intro h
    rcases (criterion _).mp h with h|h
    · exact ynot (by simpa using (axis false).sub_mem h
                                (show x ∈ axis false from Ideal.mem_span_singleton_self _))
    · exact xnot (by simpa using (axis true).sub_mem h
                                (show y ∈ axis true from Ideal.mem_span_singleton_self _))
  · intro h
    have kill (i : Bool) (h : 1 + x ∈ axis i) : False := by
      obtain ⟨k, e⟩ := Ideal.mem_span_singleton.mp h
      have d := congrArg origin e
      simp [ox, origin_var] at d
    exact ((criterion _).mp h).elim (kill false) (kill true)
  · rw [add_mul, pow_succ, mul_assoc, mul_comm y x, xy, mul_zero, add_zero]
  · rw [ex]
    exact ⟨y, fun e => ynot (e.symm ▸ Ideal.zero_mem _), xy⟩

end
end Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet2.Axes
