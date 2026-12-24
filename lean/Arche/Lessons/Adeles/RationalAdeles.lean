import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Tactic
import Arche.Lessons.Adeles.LocalCharacters

/-! The adele ring of the rational numbers: the product of `ℝ` and of the restricted product of
the fields `ℚ_[p]` over all primes `p` with respect to the rings `ℤ_[p]`. -/

open Filter Topology
open scoped RestrictedProduct
namespace Arche.Lessons.Adeles.RationalAdeles

noncomputable section

instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The finite adeles of `ℚ`. -/
abbrev FinAdele := Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p]

/-- The adele ring of `ℚ`. -/
abbrev Adele := ℝ × FinAdele

lemma isOpen_integers (p : Nat.Primes) : IsOpen (PadicInt.subring p : Set ℚ_[p]) := by
  have : (PadicInt.subring p : Set ℚ_[p]) = Metric.closedBall 0 1 := by
    ext x; rw [mem_closedBall_zero_iff]; rfl
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall 0 one_ne_zero

instance : Fact (∀ p : Nat.Primes, IsOpen (PadicInt.subring p : Set ℚ_[p])) := ⟨isOpen_integers⟩

example : IsTopologicalRing Adele := inferInstance
example : IsTopologicalGroup Adeleˣ := inferInstance

lemma mem_integers {p : Nat.Primes} {x : ℚ_[p]} : x ∈ PadicInt.subring p ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- A rational number is integral at each prime that does not divide its denominator. -/
lemma integral_of_den {p : Nat.Primes} {q : ℚ} (h : ¬ (p : ℕ) ∣ q.den) : ‖(q : ℚ_[p])‖ ≤ 1 :=
  Padic.norm_rat_le_one h

lemma rat_eventually (q : ℚ) : ∀ᶠ p : Nat.Primes in cofinite, (q : ℚ_[p]) ∈ PadicInt.subring p := by
  have : {p : Nat.Primes | (p : ℕ) ∣ q.den}.Finite := by
    apply Set.Finite.of_finite_image (f := fun p : Nat.Primes => (p : ℕ))
    · exact (Set.finite_Iic q.den).subset (by
        rintro _ ⟨p, hp, rfl⟩
        exact Nat.le_of_dvd q.den_pos hp)
    · exact Nat.Primes.coe_nat_injective.injOn
  refine this.subset fun p hp => ?_
  by_contra h
  exact hp (integral_of_den h)

/-- A rational number as an adele with all components equal. -/
def diag : ℚ →+* Adele where
  toFun q := (q, ⟨fun p => (q : ℚ_[p]), rat_eventually q⟩)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := Prod.ext (by simp) (RestrictedProduct.ext _ _ fun p => Rat.cast_add a b)
  map_mul' a b := Prod.ext (by simp) (RestrictedProduct.ext _ _ fun p => Rat.cast_mul a b)

@[simp] lemma diag_fst (q : ℚ) : (diag q).1 = q := rfl
@[simp] lemma diag_snd (q : ℚ) (p : Nat.Primes) : (diag q).2 p = q := rfl

/-- A number that is integral at all primes is an integer. -/
lemma integer {q : ℚ} (h : ∀ p : Nat.Primes, ‖(q : ℚ_[p])‖ ≤ 1) : ∃ m : ℤ, q = m := by
  have : q.den = 1 := by
    by_contra ne
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ne
    have : Fact p.Prime := ⟨hp⟩
    have := (Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp (h ⟨p, hp⟩)
    rw [Rat.padicValuation_le_one_iff] at this
    exact this hd
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp this).symm⟩

open LocalCharacters in
/-- If `ℓ ≠ p`, a number whose denominator is a power of `ℓ` lies in `ℤ_p`. -/
lemma part_other {p l : Nat.Primes} (ne : l ≠ p) {x : ℚ_[l]} {r : ℚ} (h : IsPart l x r) :
    ‖(r : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨⟨n, hn⟩, _⟩ := h
  refine integral_of_den fun hd => ne ?_
  rw [hn] at hd
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 l.2).mp (p.2.dvd_of_dvd_pow hd)).symm

open LocalCharacters in
/-- The principal parts of an adele: the denominators at the different primes are removed by a
sum of fractions. -/
lemma collect (x : FinAdele) : ∃ (T : Finset Nat.Primes) (r : Nat.Primes → ℚ),
    (∀ p : Nat.Primes, IsPart p (x p) (r p)) ∧ (∀ p ∉ T, ‖x p‖ ≤ 1 ∧ r p = 0) ∧
      ∀ p : Nat.Primes, ‖x p - ((∑ l ∈ T, r l : ℚ) : ℚ_[p])‖ ≤ 1 := by
  classical
  have fin : {p : Nat.Primes | ¬ ‖x p‖ ≤ 1}.Finite := x.2
  choose s hs using fun p : Nat.Primes => part_exists (p := p) (x p)
  let r : Nat.Primes → ℚ := fun p => if ‖x p‖ ≤ 1 then 0 else s p
  have hr (p : Nat.Primes) : IsPart p (x p) (r p) := by
    by_cases h : ‖x p‖ ≤ 1
    · simp only [r, h, ite_true]
      exact ⟨⟨0, by simp⟩, by simpa using h⟩
    · simp only [r, h, ite_false]
      exact hs p
  refine ⟨fin.toFinset, r, hr, fun p hp => ?_, fun p => ?_⟩
  · have : ‖x p‖ ≤ 1 := by simpa using hp
    exact ⟨this, by simp [r, this]⟩
  · push_cast
    have other : ∑ l ∈ fin.toFinset.erase p, (r l : ℚ_[p]) ∈ PadicInt.subring p :=
      sum_mem fun l hl => part_other (Finset.ne_of_mem_erase hl) (hr l)
    by_cases h : p ∈ fin.toFinset
    · rw [← Finset.add_sum_erase _ _ h, ← sub_sub]
      exact (PadicInt.subring p).sub_mem (hr p).2 other
    · rw [Finset.erase_eq_of_notMem h] at other
      exact (PadicInt.subring p).sub_mem (by simpa using h : ‖x p‖ ≤ 1) other

end
end Arche.Lessons.Adeles.RationalAdeles
