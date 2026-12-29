import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Highest terms cannot cancel

`R[M]` is Mathlib's `MonoidAlgebra R M`. Its product is the one of `ring.free.monoid`. No statement
of Mathlib on zero divisors in monoid algebras is used.
-/

namespace Arche.Lessons.First.W6Polynomials.Ordered

open MonoidAlgebra

/-- A total order on `M`, given by its relation `<`, that multiplication strictly respects. -/
structure Respected (M : Type*) [Monoid M] (lt : M → M → Prop) : Prop where
  irrefl : ∀ m, ¬lt m m
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, a ≠ b → lt a b ∨ lt b a
  mul_right : ∀ {m m'} (n), lt m m' → lt (m * n) (m' * n)
  mul_left : ∀ {m m'} (n), lt m m' → lt (n * m) (n * m')

/-! ### Step 1: highest terms -/

/-- In a total order a finite set that is not empty has a largest element. -/
theorem exists_largest {M : Type*} [Monoid M] {lt : M → M → Prop} (h : Respected M lt)
    (s : Finset M) (hs : s.Nonempty) : ∃ m ∈ s, ∀ m' ∈ s, m' = m ∨ lt m' m := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, fun m' hm' => Or.inl (by simpa using hm')⟩
  | cons a s ha hs ih =>
    obtain ⟨m, hm, hmax⟩ := ih
    rcases h.total a m (fun e => ha (e ▸ hm)) with hlt | hlt
    · refine ⟨m, by simp [hm], fun m' hm' => ?_⟩
      rcases Finset.mem_cons.1 hm' with rfl | hm'
      · exact Or.inr hlt
      · exact hmax m' hm'
    · refine ⟨a, by simp, fun m' hm' => ?_⟩
      rcases Finset.mem_cons.1 hm' with rfl | hm'
      · exact Or.inl rfl
      · rcases hmax m' hm' with rfl | h'
        · exact Or.inr hlt
        · exact Or.inr (h.trans h' hlt)

/-- `m'n' < mn` if `m' ≤ m` and `n' ≤ n` and one of the two is strict. -/
theorem product_lt {M : Type*} [Monoid M] {lt : M → M → Prop} (h : Respected M lt)
    {m m' n n' : M} (hm : m' = m ∨ lt m' m) (hn : n' = n ∨ lt n' n) (hne : ¬(m' = m ∧ n' = n)) :
    lt (m' * n') (m * n) := by
  rcases hm with rfl | hm <;> rcases hn with rfl | hn
  · exact absurd ⟨rfl, rfl⟩ hne
  · exact h.mul_left _ hn
  · exact h.mul_right _ hm
  · exact h.trans (h.mul_right n' hm) (h.mul_left m hn)

theorem highest_terms {R M : Type*} [Ring R] [Monoid M]
    (hR : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) {lt : M → M → Prop} (h : Respected M lt)
    {u v : MonoidAlgebra R M} (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := by
  classical
  obtain ⟨m, hm, hmax⟩ := exists_largest h u.coeff.support
    (Finsupp.support_nonempty_iff.2 fun e => hu (coeff_eq_zero.1 e))
  obtain ⟨n, hn, hnax⟩ := exists_largest h v.coeff.support
    (Finsupp.support_nonempty_iff.2 fun e => hv (coeff_eq_zero.1 e))
  -- `mn` arises from the pair `(m, n)` only
  have only : ∀ m' ∈ u.coeff.support, ∀ n' ∈ v.coeff.support, m' * n' = m * n →
      m' = m ∧ n' = n := fun m' hm' n' hn' e => by
    by_contra hne
    have := product_lt h (hmax m' hm') (hnax n' hn') hne
    rw [e] at this
    exact h.irrefl _ this
  have coefficient : (u * v).coeff (m * n) = u.coeff m * v.coeff n := by
    rw [coeff_mul]
    refine (Finset.sum_eq_single_of_mem m hm fun m' hm' hne => ?_).trans
      ((Finset.sum_eq_single_of_mem n hn fun n' hn' hne => ?_).trans (ite_eq_left rfl))
    · exact Finset.sum_eq_zero fun n' hn' => ite_eq_right fun e => hne (only m' hm' n' hn' e).1
    · exact ite_eq_right fun e => hne (only m hm n' hn' e).2
  intro h0
  rw [h0] at coefficient
  rcases hR _ _ coefficient.symm with h' | h'
  · exact Finsupp.mem_support_iff.1 hm h'
  · exact Finsupp.mem_support_iff.1 hn h'

/-! ### Step 2: two orders -/

/-- `d < d'` if `d i < d' i` at the first place `i` where they differ. -/
def FirstLess {A : Type*} [LT A] {n : ℕ} (d d' : Fin n → A) : Prop :=
  ∃ i, (∀ j < i, d j = d' j) ∧ d i < d' i

/-- The order compares the first place where two families differ. Here `A` is `ℕ` or `ℤ`. -/
theorem first_respected (A : Type*) [AddCommMonoid A] [LinearOrder A]
    (hA : ∀ a b e : A, a < b → a + e < b + e) (n : ℕ) :
    Respected (Multiplicative (Fin n → A)) fun d d' => FirstLess d.toAdd d'.toAdd := by
  have add_same (d d' e : Fin n → A) (h : FirstLess d d') : FirstLess (d + e) (d' + e) := by
    obtain ⟨i, hi, hlt⟩ := h
    exact ⟨i, fun j hj => congrArg (· + e j) (hi j hj), hA _ _ _ hlt⟩
  refine ⟨?_, ?_, ?_, fun e h => add_same _ _ _ h, fun {d d'} e h => ?_⟩
  · rintro d ⟨i, -, h⟩
    exact lt_irrefl _ h
  · rintro d d' d'' ⟨i, hi, hlt⟩ ⟨k, hk, hlt'⟩
    -- the first place where not all three agree is the smaller of the two
    rcases lt_trichotomy i k with h | rfl | h
    · exact ⟨i, fun j hj => (hi j hj).trans (hk j (hj.trans h)), hlt.trans_eq (hk i h)⟩
    · exact ⟨i, fun j hj => (hi j hj).trans (hk j hj), hlt.trans hlt'⟩
    · exact ⟨k, fun j hj => (hi j (hj.trans h)).trans (hk j hj), (hi k h).trans_lt hlt'⟩
  · intro d d' hne
    have hex : ∃ i, d.toAdd i ≠ d'.toAdd i := by
      by_contra hall
      push Not at hall
      exact hne (Multiplicative.toAdd.injective (funext hall))
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n))
      {i | d.toAdd i ≠ d'.toAdd i} hex
    have hbefore : ∀ j < i, d.toAdd j = d'.toAdd j := fun j hj => by
      by_contra hj'
      exact hmin j hj' hj
    rcases lt_or_gt_of_ne hi with h | h
    · exact Or.inl ⟨i, hbefore, h⟩
    · exact Or.inr ⟨i, fun j hj => (hbefore j hj).symm, h⟩
  · rw [mul_comm e, mul_comm e]
    exact add_same _ _ _ h

/-- From a monoid written with products to the same monoid written with sums. -/
theorem additive_form {R A : Type*} [Ring R] [AddMonoid A]
    (h : ∀ u v : MonoidAlgebra R (Multiplicative A), u ≠ 0 → v ≠ 0 → u * v ≠ 0)
    (u v : AddMonoidAlgebra R A) (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := by
  let e := AddMonoidAlgebra.toMultiplicative R A
  have he {x} (hx : x ≠ 0) : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
  exact fun h0 => h _ _ (he hu) (he hv) (by rw [← map_mul, h0, map_zero])

/-! ### Step 3: an element of finite order -/

theorem finite_order {R G : Type*} [Ring R] [Group G] (h1 : (1 : R) ≠ 0) {g : G} {n : ℕ}
    (hn : orderOf g = n) (hn2 : 2 ≤ n) :
    let u : MonoidAlgebra R G := single 1 1 - single g 1
    let v : MonoidAlgebra R G := ∑ i ∈ Finset.range n, single (g ^ i) 1
    u ≠ 0 ∧ v ≠ 0 ∧ u * v = 0 := by
  classical
  intro u v
  have hu : u.coeff 1 = 1 := by
    have : g ≠ 1 := fun h => by rw [h, orderOf_one] at hn; omega
    change (single (1 : G) (1 : R)).coeff 1 - (single g (1 : R)).coeff 1 = 1
    rw [coeff_single, coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne this.symm,
      sub_zero]
  have hv : v.coeff 1 = 1 := by
    rw [coeff_sum, sum_apply, Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.2 (by omega))]
    · simp
    · intro i hi h0
      -- the powers `1, g, …, g ^ (n - 1)` are different
      have : g ^ i ≠ 1 := pow_ne_one_of_lt_orderOf h0 (hn ▸ Finset.mem_range.1 hi)
      rw [coeff_single, Finsupp.single_eq_of_ne this.symm]
  refine ⟨fun h => h1 ?_, fun h => h1 ?_, ?_⟩
  · rw [← hu, h]; rfl
  · rw [← hv, h]; rfl
  · -- the product is `1 - g ^ n`
    calc u * v = ∑ i ∈ Finset.range n, (single (g ^ i) 1 - single (g ^ (i + 1)) 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sub_mul, single_mul_single, single_mul_single, one_mul, one_mul, pow_succ']
      _ = single (g ^ 0) 1 - single (g ^ n) 1 := Finset.sum_range_sub' _ n
      _ = 0 := by rw [← hn, pow_orderOf_eq_one, pow_zero, sub_self]

/-- **ring.free.ordered.proof.** -/
theorem ordered (R : Type*) [Ring R] (h1 : (1 : R) ≠ 0)
    (hR : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) :
    -- (a)
    (∀ (M : Type*) [Monoid M] (lt : M → M → Prop), Respected M lt →
      ∀ u v : MonoidAlgebra R M, u ≠ 0 → v ≠ 0 → u * v ≠ 0) ∧
    -- (b) the orders, and polynomials and Laurent polynomials in `n` variables
    (∀ n : ℕ, (∃ lt, Respected (Multiplicative (Fin n → ℕ)) lt) ∧
      (∃ lt, Respected (Multiplicative (Fin n → ℤ)) lt) ∧
      (∀ u v : AddMonoidAlgebra R (Fin n → ℕ), u ≠ 0 → v ≠ 0 → u * v ≠ 0) ∧
      (∀ u v : AddMonoidAlgebra R (Fin n → ℤ), u ≠ 0 → v ≠ 0 → u * v ≠ 0)) ∧
    -- (c)
    (∀ (G : Type*) [Group G] (g : G), g ≠ 1 → IsOfFinOrder g →
      ∃ u v : MonoidAlgebra R G, u ≠ 0 ∧ v ≠ 0 ∧ u * v = 0) := by
  refine ⟨fun M _ lt h u v => highest_terms hR h, fun n => ?_, fun G _ g hg hf => ?_⟩
  · have hN := first_respected ℕ (fun a b e h => Nat.add_lt_add_right h e) n
    have hZ := first_respected ℤ (fun a b e h => Int.add_lt_add_right h e) n
    exact ⟨⟨_, hN⟩, ⟨_, hZ⟩, additive_form fun u v => highest_terms hR hN,
      additive_form fun u v => highest_terms hR hZ⟩
  · have h0 := hf.orderOf_pos
    have h2 : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.1 h)
    have hn : 2 ≤ orderOf g := by omega
    exact ⟨_, _, finite_order h1 rfl hn⟩

/-! ### The refuted claim -/

/-- The product `(1 - g)(1 + g) = 1 - g²` and the coefficients at the neutral element. -/
theorem two (K : Type*) [Field K] (G : Type*) [Group G] (g : G) (hg : g ≠ 1) (h2 : g ^ 2 = 1) :
    ((single 1 1 - single g 1) * (single 1 1 + single g 1) : MonoidAlgebra K G) =
        single 1 1 - single (g ^ 2) 1 ∧
      ((single 1 1 - single g 1) * (single 1 1 + single g 1) : MonoidAlgebra K G) = 0 ∧
      (single 1 1 - single g 1 : MonoidAlgebra K G).coeff 1 = 1 ∧
      (single 1 1 + single g 1 : MonoidAlgebra K G).coeff 1 = 1 := by
  have h : ((single 1 1 - single g 1) * (single 1 1 + single g 1) : MonoidAlgebra K G) =
      single 1 1 - single (g ^ 2) 1 := by
    simp only [sub_mul, mul_add, single_mul_single, one_mul, mul_one, pow_two]
    abel
  refine ⟨h, by rw [h, h2, sub_self], ?_, ?_⟩
  · change (single (1 : G) (1 : K)).coeff 1 - (single g (1 : K)).coeff 1 = 1
    rw [coeff_single, coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hg.symm,
      sub_zero]
  · change (single (1 : G) (1 : K)).coeff 1 + (single g (1 : K)).coeff 1 = 1
    rw [coeff_single, coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hg.symm,
      add_zero]

theorem nonzero {K : Type*} [Field K] {G : Type*} [Group G] {u : MonoidAlgebra K G} (h : u.coeff 1 = 1) : u ≠ 0 := by
  rintro rfl
  exact zero_ne_one h

/-- **ring.free.false-domain.witness.** -/
theorem falseDomain (K : Type*) [Field K] :
    -- the claim is false for every field
    (¬∀ (G : Type) [CommGroup G] (u v : MonoidAlgebra K G), u * v = 0 → u = 0 ∨ v = 0) ∧
    -- in every group `{1, g}` with `g ≠ 1` and `g² = 1`
    (∀ (G : Type*) [Group G] (g : G), g ≠ 1 → g ^ 2 = 1 → (∀ x, x = 1 ∨ x = g) →
      ((single 1 1 - single g 1) * (single 1 1 + single g 1) : MonoidAlgebra K G) =
          single 1 1 - single (g ^ 2) 1 ∧
        ((single 1 1 - single g 1) * (single 1 1 + single g 1) : MonoidAlgebra K G) = 0 ∧
        (single 1 1 - single g 1 : MonoidAlgebra K G).coeff 1 = 1 ∧
        (single 1 1 + single g 1 : MonoidAlgebra K G).coeff 1 = 1 ∧
        (single 1 1 - single g 1 : MonoidAlgebra K G) ≠ 0 ∧
        (single 1 1 + single g 1 : MonoidAlgebra K G) ≠ 0 ∧
        -- where the argument breaks: no strict total order is respected
        ∀ lt : G → G → Prop, (∀ {a b}, lt a b → lt (g * a) (g * b)) →
          (lt 1 g → lt g (g ^ 2) ∧ lt g 1) ∧ (lt g 1 → lt (g ^ 2) g ∧ lt 1 g) ∧
          ¬Respected G lt) ∧
    -- the highest powers of two polynomials multiply to a term that is not cancelled
    (∀ u v : Polynomial K, u ≠ 0 → v ≠ 0 →
      (u * v).coeff (u.natDegree + v.natDegree) = u.leadingCoeff * v.leadingCoeff ∧
        u.leadingCoeff * v.leadingCoeff ≠ 0) ∧
    -- what is true
    (∀ (G : Type*) [Group G] (lt : G → G → Prop), Respected G lt →
      ∀ u v : MonoidAlgebra K G, u * v = 0 → u = 0 ∨ v = 0) ∧
    (∀ (G : Type*) [Group G] (g : G) (n : ℕ), 2 ≤ n → orderOf g = n →
      ¬∀ u v : MonoidAlgebra K G, u * v = 0 → u = 0 ∨ v = 0) := by
  refine ⟨fun claim => ?_, fun G _ g hg h2 _ => ?_, fun u v hu hv => ?_, ?_, ?_⟩
  · obtain ⟨-, h, hu, hv⟩ := two K (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)
      (by decide) (by decide)
    exact (claim _ _ _ h).elim (nonzero hu) (nonzero hv)
  · obtain ⟨h, h0, hu, hv⟩ := two K G g hg h2
    refine ⟨h, h0, hu, hv, nonzero hu, nonzero hv, fun lt hlt => ?_⟩
    have up : lt 1 g → lt g (g ^ 2) ∧ lt g 1 := fun h => by
      have := hlt h
      rw [mul_one, ← pow_two] at this
      exact ⟨this, h2 ▸ this⟩
    have down : lt g 1 → lt (g ^ 2) g ∧ lt 1 g := fun h => by
      have := hlt h
      rw [mul_one, ← pow_two] at this
      exact ⟨this, h2 ▸ this⟩
    refine ⟨up, down, fun hr => ?_⟩
    rcases hr.total 1 g hg.symm with h | h
    · exact hr.irrefl _ (hr.trans h (up h).2)
    · exact hr.irrefl _ (hr.trans h (down h).2)
  · exact ⟨Polynomial.coeff_mul_degree_add_degree u v,
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hu) (Polynomial.leadingCoeff_ne_zero.2 hv)⟩
  · intro G _ lt h u v h0
    by_contra hne
    push Not at hne
    exact highest_terms (fun a b => mul_eq_zero.1) h hne.1 hne.2 h0
  · intro G _ g n hn hg claim
    obtain ⟨hu, hv, h0⟩ := finite_order (R := K) one_ne_zero hg hn
    exact (claim _ _ h0).elim hu hv

end Arche.Lessons.First.W6Polynomials.Ordered
