import Arche.Lessons.NumberFieldUnits.ClassNumberDivisors
import Arche.Lessons.QuadraticIdeals.Norm
import Arche.Lessons.QuadraticIdeals.Split
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.Tactic

/-! Step 4 of nt.units.class-number-formula.proof: for an odd discriminant `D < 0` the function `χ`
is the Jacobi symbol `(n / |D|)`, and its sums are bounded. -/

open Ideal
noncomputable section
namespace Arche.Lessons.NumberFieldUnits.ClassNumberJacobi
open ClassNumberDivisors (IsSplitting)
open QuadraticIdeals (Norm.OrderData Split.Data)
open scoped NumberTheorySymbols

/-! ### The splitting law, from nt.ideals.split -/
section split
variable {a D : ℤ} [IsDedekindDomain (QuadraticAlgebra ℤ a D)]
local notation "R" => QuadraticAlgebra ℤ a D

/-- `ω`. -/
def om : R := ⟨0, 1⟩

omit [IsDedekindDomain (QuadraticAlgebra ℤ a D)] in
lemma om_rel : om (a := a) (D := D)*om = (D : R)*om + (a : R) := by
  ext <;> simp [om]

/-- If trace and norm of `z/g` are integers, `z/g` is in the ring. -/
lemma integrality (z : R) (g t n : ℤ) (g0 : g ≠ 0) (tr : z + star z = g*(t:R))
    (nm : z * star z = (g:R)^2*n) : (g:R) ∣ z := by
  let F := FractionRing R
  have inj := IsFractionRing.injective R F
  have g1 : algebraMap R F (g:R) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ inj]; exact_mod_cast g0
  have key : z^2 - (g*t:R)*z + (g:R)^2*n = 0 := by rw [← tr, ← nm]; ring
  have int : IsIntegral R (algebraMap R F z / algebraMap R F (g:R)) := by
    open Polynomial in
    refine ⟨X^2 - C (t:R)*X + C (n:R), by monicity!, ?_⟩
    have := congrArg (algebraMap R F) key
    simp only [map_add, map_sub, map_mul, map_pow, map_zero] at this
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    field_simp
    linear_combination this
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  exact ⟨y, inj (by rw [map_mul, hy]; field_simp)⟩

/-- The data of nt.ideals.norm for `ℤ[ω]`. -/
def orderData : Norm.OrderData R where
  w := om
  bar := (QuadraticAlgebra.starAlgEquiv : R ≃ₐ[ℤ] R).toRingEquiv
  invol z := star_star z
  coords z := ⟨z.re, z.im, by ext <;> simp [om]⟩
  unique x y h := by
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    simp [om] at h1 h2
    exact ⟨h1, h2⟩
  rel := ⟨D, a, om_rel⟩
  nm := fun z => QuadraticAlgebra.norm z
  norm z := by
    rw [← eq_intCast (algebraMap ℤ R), QuadraticAlgebra.algebraMap_norm_eq_mul_star]; rfl
  trace z := ⟨z.re + (z.re + D*z.im), by
    change z + star z = _
    ext <;> simp⟩
  test z g t n g0 tr nm := integrality z g t n g0 tr nm

lemma intNorm (p : ℕ) : Nat.card (R ⧸ span {(p:R)}) = p^2 := by
  rw [← Submodule.cardQuot_apply, ← absNorm_apply]
  exact ClassNumberDivisors.norm_natCast (QuadraticAlgebra.finrank_eq_two a D) p

/-- The data of nt.ideals.split. -/
def splitData {E : ℤ} (hE : a = -E) (p : ℕ) : Split.Data R p D E where
  w := om
  coords := orderData.coords
  bar := (QuadraticAlgebra.starAlgEquiv : R ≃ₐ[ℤ] R).toRingEquiv
  conj := by
    change star om = _
    ext <;> simp [om]
  norm I hI := (QuadraticIdeals.Norm.product orderData I hI).2
  intNorm := intNorm p
  rel := by
    have := om_rel (a := a) (D := D)
    rw [hE] at this ⊢
    push_cast at this
    rw [sq, this]; ring

/-- For an odd discriminant: `χ(p)` is `0` if `p ∣ D`; else it is `±1`, and `1` exactly if `D` is a
square modulo `p` (for `p ≠ 2`) or `D ≡ 1` modulo `8` (for `p = 2`). -/
lemma splittingLaw (h : D^2 + 4*a = D) (odd : D % 2 = 1) {χ : ℕ → ℤ} (hχ : IsSplitting R χ) {p : ℕ}
    (hp : p.Prime) :
    ((p:ℤ) ∣ D ∧ χ p = 0) ∨ (¬ (p:ℤ) ∣ D ∧
      ((χ p = 1 ∧ (p ≠ 2 → IsSquare (D : ZMod p)) ∧ (p = 2 → D % 8 = 1)) ∨
       (χ p = -1 ∧ (p ≠ 2 → ¬ IsSquare (D : ZMod p)) ∧ (p = 2 → D % 8 ≠ 1)))) := by
  have := Fact.mk hp
  let F : Split.Data R p D (-a) := splitData (by ring) p
  obtain ⟨alt, ram, sq, two⟩ := QuadraticIdeals.Split.splitting F (by linarith)
  rcases alt with ⟨no, prime, -⟩ | ⟨x, y, roots, ne, pP, pQ, -, -, PQ, -, e⟩ | ⟨dvd, x, -, pP, -, e⟩
  · have nd : ¬ (p:ℤ) ∣ D := fun d => by
      obtain ⟨x, hx⟩ := ram d
      exact no x ((hx x).mpr rfl)
    have nt : ¬ QuadraticIdeals.Split.two p D (-a) := fun ⟨x, _, hx, _⟩ => no x hx
    exact .inr ⟨nd, .inr ⟨hχ.inert p hp prime, fun p2 s => nt ((sq p2 nd).mpr s),
      fun p2 s => nt ((two p2 odd).mpr s)⟩⟩
  · have nd : ¬ (p:ℤ) ∣ D := fun d => by
      obtain ⟨z, hz⟩ := ram d
      exact ne (((hz x).mp ((roots x).mpr (.inl rfl))).trans
        ((hz y).mp ((roots y).mpr (.inr rfl))).symm)
    have t : QuadraticIdeals.Split.two p D (-a) :=
      ⟨x, y, (roots x).mpr (.inl rfl), (roots y).mpr (.inr rfl), ne⟩
    exact .inr ⟨nd, .inl ⟨hχ.split p hp ⟨_, _, pP, pQ, PQ, e⟩, fun p2 => (sq p2 nd).mp t,
      fun p2 => (two p2 odd).mp t⟩⟩
  · exact .inl ⟨dvd, hχ.ramified p hp ⟨_, pP, e⟩⟩
end split

/-! ### Reciprocity -/

/-- `(-m / p) = (p / m)` for an odd prime `p` and `m ≡ 3` modulo `4`. -/
lemma flip {m p : ℕ} (hm : m % 4 = 3) (hp : p % 2 = 1) : J(-(m:ℤ) | p) = J(p | m) := by
  have op : Odd p := Nat.odd_iff.mpr hp
  have om : Odd m := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ op]
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four h om]
  · rw [ZMod.χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four hm h]
    ring

/-- `χ(p) = (p / |D|)` for all primes `p`. -/
lemma primeValue {D : ℤ} (neg : D < 0) (d4 : D % 4 = 1) {c : ℤ} {p : ℕ} (hp : p.Prime)
    (law : ((p:ℤ) ∣ D ∧ c = 0) ∨ (¬ (p:ℤ) ∣ D ∧
      ((c = 1 ∧ (p ≠ 2 → IsSquare (D : ZMod p)) ∧ (p = 2 → D % 8 = 1)) ∨
       (c = -1 ∧ (p ≠ 2 → ¬ IsSquare (D : ZMod p)) ∧ (p = 2 → D % 8 ≠ 1))))) :
    c = J(p | D.natAbs) := by
  have := Fact.mk hp
  have mD : ((D.natAbs : ℕ) : ℤ) = -D := by omega
  rcases law with ⟨d, rfl⟩ | ⟨nd, law⟩
  · symm
    rw [jacobiSym.eq_zero_iff]
    refine ⟨by omega, fun g => ?_⟩
    have : p ∣ 1 := by
      rw [← g]; exact Nat.dvd_gcd (by simp) (Int.natAbs_dvd_natAbs.mpr (by simpa using d))
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · by_cases p2 : p = 2
    · subst p2
      have odd : Odd D.natAbs := Nat.odd_iff.mpr (by omega)
      rw [Nat.cast_ofNat, jacobiSym.at_two odd, ZMod.χ₈_nat_eq_if_mod_eight]
      rcases law with ⟨rfl, -, h⟩ | ⟨rfl, -, h⟩
      · have := h rfl
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · have := h rfl
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · have po : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two p2)
      rw [← flip (by omega : D.natAbs % 4 = 3) po, mD, neg_neg, ← jacobiSym.legendreSym.to_jacobiSym]
      have nz : (D : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp nd
      rcases law with ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩
      · exact ((legendreSym.eq_one_iff p nz).mpr (h p2)).symm
      · exact ((legendreSym.eq_neg_one_iff p).mpr (h p2)).symm

/-- Two multiplicative functions that agree at the primes agree. -/
lemma allValues {χ : ℕ → ℤ} (one : χ 1 = 1) (mul : ∀ m n, χ (m*n) = χ m * χ n) {m : ℕ}
    (h : ∀ p : ℕ, p.Prime → χ p = J(p | m)) {n : ℕ} (hn : n ≠ 0) : χ n = J(n | m) := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => rw [one, Nat.cast_one, jacobiSym.one_left]
  | prime p hp => exact h p hp
  | mul x y hx hy =>
    rw [mul, hx (left_ne_zero_of_mul hn), hy (right_ne_zero_of_mul hn), Nat.cast_mul,
      jacobiSym.mul_left]

/-! ### The sums are bounded -/

/-- For squarefree odd `m > 1` there is `b` with `(b / m) = -1`: a nonresidue for one prime divisor
and `1` for the others. -/
lemma valueNegOne {m : ℕ} (sf : Squarefree m) (odd : Odd m) (m1 : m ≠ 1) :
    ∃ b : ℕ, J(b | m) = -1 := by
  obtain ⟨q, hq, k, rfl⟩ := Nat.exists_prime_and_dvd m1
  have := Fact.mk hq
  have q2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr odd) (even_two_mul k)
  have k0 : k ≠ 0 := by rintro rfl; simp at sf
  have co : q.Coprime k := Nat.coprime_of_squarefree_mul sf
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨b, b1, b2⟩ := Nat.chineseRemainder co r.val 1
  refine ⟨b, ?_⟩
  have e1 : J(b | q) = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    have : ((b:ℤ) : ZMod q) = r := by
      rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr b1, ZMod.natCast_zmod_val]
    rwa [this]
  have e2 : J(b | k) = 1 := by
    rw [jacobiSym.mod_left' (a₂ := 1) (by exact_mod_cast b2), jacobiSym.one_left]
  rw [jacobiSym.mul_right' _ hq.ne_zero k0, e1, e2, mul_one]

/-- Multiplication by `b` permutes the classes modulo `m`, so the sum over a period is `0`. -/
lemma periodSum {m : ℕ} (m0 : m ≠ 0) {b : ℕ} (hb : J(b | m) = -1) :
    ∑ n ∈ Finset.range m, J(n | m) = 0 := by
  have := NeZero.mk m0
  have red (n : ℕ) : J(((n % m : ℕ) : ℤ) | m) = J(n | m) := by
    rw [Int.natCast_emod, ← jacobiSym.mod_left]
  have co : b.Coprime m := by
    by_contra h
    have := (jacobiSym.eq_zero_iff (a := b) (b := m)).mpr ⟨m0, by simpa [Int.gcd_natCast_natCast] using h⟩
    omega
  have perm : ∑ n ∈ Finset.range m, J((b*n : ℕ) | m) = ∑ n ∈ Finset.range m, J(n | m) := by
    apply Finset.sum_nbij (fun n => b*n % m)
    · intro n _
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero m0)))
    · intro x hx y hy h
      have : x ≡ y [MOD m] := Nat.ModEq.cancel_left_of_coprime co.symm h
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] at this
    · apply Finset.surjOn_of_injOn_of_card_le _ _ _ le_rfl
      · intro n _
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero m0)))
      · intro x hx y hy h
        have : x ≡ y [MOD m] := Nat.ModEq.cancel_left_of_coprime co.symm h
        rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hx),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hy)] at this
    · intro n _
      rw [red]
  simp only [Nat.cast_mul, jacobiSym.mul_left, hb, ← Finset.mul_sum] at perm
  omega

/-- The sums over `n < N` are bounded by the period. -/
lemma boundedSums {m : ℕ} (sf : Squarefree m) (odd : Odd m) (m1 : m ≠ 1) (N : ℕ) :
    |∑ n ∈ Finset.range N, J(n | m)| ≤ m := by
  have m0 : m ≠ 0 := by rintro rfl; simp at odd
  obtain ⟨b, hb⟩ := valueNegOne sf odd m1
  have per (n : ℕ) : J(((n+m : ℕ) : ℤ) | m) = J(n | m) :=
    jacobiSym.mod_left' (by push_cast; simp)
  -- every sum over `m` successive numbers is `0`
  have block (N : ℕ) : ∑ i ∈ Finset.range m, J(((N+i : ℕ) : ℤ) | m) = 0 := by
    induction N with
    | zero => simpa using periodSum m0 hb
    | succ N ih =>
      have e1 := Finset.sum_range_succ (fun i => J(((N+i : ℕ) : ℤ) | m)) m
      have e2 := Finset.sum_range_succ' (fun i => J(((N+i : ℕ) : ℤ) | m)) m
      rw [e1, ih, per] at e2
      have : ∑ i ∈ Finset.range m, J(((N+1+i : ℕ) : ℤ) | m)
          = ∑ i ∈ Finset.range m, J(((N+(i+1) : ℕ) : ℤ) | m) :=
        Finset.sum_congr rfl fun i _ => by rw [show N+1+i = N+(i+1) by ring]
      rw [this]
      simpa using e2
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N m with h | h
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ n ∈ Finset.range N, |J(n | m)| ≤ 1 := fun n _ => by
        rcases jacobiSym.trichotomy n m with h | h | h <;> rw [h] <;> decide
      refine (Finset.sum_le_sum this).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast h.le
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Finset.sum_range_add, block, add_zero]
      exact ih k (by have := Nat.pos_of_ne_zero m0; omega)
end Arche.Lessons.NumberFieldUnits.ClassNumberJacobi
