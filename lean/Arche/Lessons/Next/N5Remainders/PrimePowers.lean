import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.ZMod
import Mathlib.Tactic

/-! Solutions modulo coprime numbers multiply (`nt.remainders.one-prime-power`). -/

namespace Arche.Lessons.Next.N5Remainders.PrimePowers
open MvPolynomial

/-- The value of an integer polynomial at a point with coordinates in `R`. -/
noncomputable abbrev val {R : Type*} [CommRing R] {k : ℕ} (x : Fin k → R)
    (f : MvPolynomial (Fin k) ℤ) : R := eval₂ (Int.castRingHom R) x f

/-- The solutions of `f₁ = ⋯ = f_r = 0` with coordinates in `ℤ/m`. -/
abbrev Sol {r k : ℕ} (f : Fin r → MvPolynomial (Fin k) ℤ) (m : ℕ) : Type :=
  {x : Fin k → ZMod m // ∀ i, val x (f i) = 0}

/-- `N(m)`, the number of solutions modulo `m`. -/
noncomputable def N {r k : ℕ} (f : Fin r → MvPolynomial (Fin k) ℤ) (m : ℕ) : ℕ := Nat.card (Sol f m)

/-- A ring homomorphism takes the value at `x` to the value at the image of `x`. -/
lemma val_map {R S : Type*} [CommRing R] [CommRing S] {k : ℕ} (φ : R →+* S) (x : Fin k → R)
    (f : MvPolynomial (Fin k) ℤ) : φ (val x f) = val (fun j => φ (x j)) f := by
  rw [val, eval₂_comp_left, Subsingleton.elim (φ.comp (Int.castRingHom R)) (Int.castRingHom S)]
  rfl

/-- Step 1. A point modulo `m m'` is a pair of points, by the two remainders of each coordinate. -/
def points {m m' : ℕ} (h : m.Coprime m') (k : ℕ) :
    (Fin k → ZMod (m * m')) ≃ (Fin k → ZMod m) × (Fin k → ZMod m') :=
  (Equiv.piCongrRight fun _ => (ZMod.chineseRemainder h).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

/-- The coordinates of the pair are the remainders. -/
lemma points_apply {m m' : ℕ} (h : m.Coprime m') (k : ℕ) (x : Fin k → ZMod (m * m')) :
    points h k x = (fun j => ZMod.castHom (dvd_mul_right m m') (ZMod m) (x j),
      fun j => ZMod.castHom (dvd_mul_left m' m) (ZMod m') (x j)) := by
  have a : (RingHom.fst (ZMod m) (ZMod m')).comp (ZMod.chineseRemainder h).toRingHom
      = ZMod.castHom (dvd_mul_right m m') (ZMod m) := Subsingleton.elim _ _
  have b : (RingHom.snd (ZMod m) (ZMod m')).comp (ZMod.chineseRemainder h).toRingHom
      = ZMod.castHom (dvd_mul_left m' m) (ZMod m') := Subsingleton.elim _ _
  exact Prod.ext (funext fun j => RingHom.congr_fun a (x j))
    (funext fun j => RingHom.congr_fun b (x j))

/-- A class modulo `m m'` is `0` exactly if both remainders are `0`. -/
lemma zero_iff {m m' : ℕ} (h : m.Coprime m') (c : ZMod (m * m')) :
    c = 0 ↔ ZMod.castHom (dvd_mul_right m m') (ZMod m) c = 0 ∧
      ZMod.castHom (dvd_mul_left m' m) (ZMod m') c = 0 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
  simp only [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Nat.cast_mul]
  exact ⟨fun d => ⟨(dvd_mul_right _ _).trans d, (dvd_mul_left _ _).trans d⟩,
    fun d => (Nat.isCoprime_iff_coprime.mpr h).mul_dvd d.1 d.2⟩

/-- Step 2. The solutions modulo `m m'` are the pairs of solutions. -/
theorem multiply {r k : ℕ} (f : Fin r → MvPolynomial (Fin k) ℤ) {m m' : ℕ} (h : m.Coprime m') :
    N f (m * m') = N f m * N f m' := by
  rw [N, N, N, ← Nat.card_prod]
  refine Nat.card_congr (((points h k).subtypeEquiv (q := fun uv =>
    (∀ i, val uv.1 (f i) = 0) ∧ ∀ i, val uv.2 (f i) = 0) fun x => ?_).trans
      (Equiv.subtypeProdEquivProd (p := fun u => ∀ i, val u (f i) = 0)
        (q := fun v => ∀ i, val v (f i) = 0)))
  rw [points_apply, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [zero_iff h, val_map, val_map]

/-- Modulo `1` there is one point, and it is a solution. -/
lemma N_one {r k : ℕ} (f : Fin r → MvPolynomial (Fin k) ℤ) : N f 1 = 1 := by
  have : Unique (Sol f 1) :=
    { default := ⟨fun _ => 0, fun _ => Subsingleton.elim _ _⟩
      uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
  exact Nat.card_unique

/-- Step 3. The product over the prime powers in `m`. -/
lemma product {r k : ℕ} (f : Fin r → MvPolynomial (Fin k) ℤ) {m : ℕ} (hm : m ≠ 0) :
    N f m = ∏ p ∈ m.primeFactors, N f (p ^ m.factorization p) :=
  Nat.multiplicative_factorization (N f) (fun _ _ h => multiply f h) (N_one f) hm

/-- The equation `y⁵ = x² + 4` as a polynomial, with `x = X₀` and `y = X₁`. -/
noncomputable def fifth : Fin 1 → MvPolynomial (Fin 2) ℤ := fun _ => X 1 ^ 5 - (X 0 ^ 2 + 4)

lemma fifth_sol (m : ℕ) (x : Fin 2 → ZMod m) :
    (∀ i, val x (fifth i) = 0) ↔ x 1 ^ 5 = x 0 ^ 2 + 4 := by
  have e : val x (fifth 0) = x 1 ^ 5 - (x 0 ^ 2 + 4) := by
    have four : (4 : MvPolynomial (Fin 2) ℤ) = C 4 := by simp
    simp only [val, fifth, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, four, eval₂_C]
    simp
  rw [Fin.forall_fin_one, e, sub_eq_zero]

/-- `nt.remainders.one-prime-power.proof`: the parts (a) and (b), and the example `33`. -/
theorem one_prime_power :
    (∀ (r k : ℕ) (f : Fin r → MvPolynomial (Fin k) ℤ),
      (∀ m m' : ℕ, m.Coprime m' → N f (m * m') = N f m * N f m') ∧
      ∀ m : ℕ, 1 ≤ m → N f m = 0 → 1 < m ∧ ∃ p e : ℕ, p.Prime ∧ p ∣ m ∧
        p ^ e ∣ m ∧ ¬ p ^ (e + 1) ∣ m ∧ N f (p ^ e) = 0) ∧
    N fifth 33 = 0 ∧ N fifth 11 = 0 ∧ N fifth 3 ≠ 0 := by
  have el : N fifth 11 = 0 := by
    have : IsEmpty (Sol fifth 11) := ⟨fun x => by
      have h := (fifth_sol 11 x.1).mp x.2
      have no : ∀ a b : ZMod 11, b ^ 5 ≠ a ^ 2 + 4 := by decide
      exact no _ _ h⟩
    exact Nat.card_of_isEmpty
  refine ⟨fun r k f => ⟨fun m m' h => multiply f h, fun m hm h0 => ⟨?_, ?_⟩⟩, ?_, el, ?_⟩
  · rcases hm.lt_or_eq with h | h
    · exact h
    · rw [← h, N_one] at h0
      exact absurd h0 one_ne_zero
  · have m0 : m ≠ 0 := by omega
    rw [product f m0] at h0
    obtain ⟨p, hp, h⟩ := Finset.prod_eq_zero_iff.mp h0
    have pp := Nat.prime_of_mem_primeFactors hp
    exact ⟨p, m.factorization p, pp, Nat.dvd_of_mem_primeFactors hp, Nat.ordProj_dvd m p,
      Nat.pow_succ_factorization_not_dvd m0 pp, h⟩
  · rw [show 33 = 3 * 11 from rfl, multiply fifth (by norm_num), el, mul_zero]
  · have : Nonempty (Sol fifth 3) := ⟨⟨![0, 1], (fifth_sol 3 _).mpr (by decide)⟩⟩
    exact Nat.card_pos.ne'

end Arche.Lessons.Next.N5Remainders.PrimePowers
