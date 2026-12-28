import Arche.Lessons.Next.N1Gaussian.ResidueCount
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# When is `i` an ordinary number modulo `a + bi`?

The Gaussian integers are the ring `Gauss` of `Shared.lean`: pairs `⟨x, y⟩ = x + yi` with `i² = -1`.
-/

namespace Arche.Lessons.Next.N1Gaussian.Residues

open QuadraticAlgebra Shared

/-- The Gaussian integer `i`. -/
abbrev i : Gauss := theta 0 1

variable {a b : ℤ} {N : ℕ}

/-- Step 1. If `a, b` are coprime, then `b` and `N = a² + b²` are coprime. -/
theorem coprime_norm (hN : (N : ℤ) = a ^ 2 + b ^ 2) (hab : IsCoprime a b) :
    IsCoprime b (N : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one] at hab ⊢
  by_contra h1
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  have hb : (p : ℤ) ∣ b := (Int.natCast_dvd_natCast.2 hpd).trans (Int.gcd_dvd_left ..)
  have hn : (p : ℤ) ∣ N := (Int.natCast_dvd_natCast.2 hpd).trans (Int.gcd_dvd_right ..)
  -- a prime number that divides `b` and `N` divides `a²`, so also `a`
  have ha2 : (p : ℤ) ∣ a ^ 2 := by
    have := dvd_sub hn (hb.mul_left b)
    rwa [hN, show a ^ 2 + b ^ 2 - b * b = a ^ 2 by ring] at this
  have ha : (p : ℤ) ∣ a := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow ha2
  have h2 := Int.dvd_coe_gcd ha hb
  rw [hab] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h2))

/-- Step 1. There is an integer `c` with `bc ≡ -a` modulo `N`. -/
theorem exists_c (hb : IsCoprime b (N : ℤ)) : ∃ c : ℤ, (N : ℤ) ∣ b * c + a := by
  obtain ⟨m, n, hmn⟩ := hb
  exact ⟨-(m * a), n * a, by linear_combination (-a) * hmn⟩

/-- Step 2. Such a `c` has `c² ≡ -1` modulo `N`. -/
theorem c_sq (hN : (N : ℤ) = a ^ 2 + b ^ 2) (hb : IsCoprime b (N : ℤ)) {c : ℤ}
    (hc : (N : ℤ) ∣ b * c + a) : (N : ℤ) ∣ c ^ 2 - 0 * c + 1 := by
  have h1 : (N : ℤ) ∣ b ^ 2 * (c ^ 2 - 0 * c + 1) := by
    have : b ^ 2 * (c ^ 2 - 0 * c + 1) = (b * c + a) * (b * c - a) + N := by rw [hN]; ring
    rw [this]
    exact dvd_add (hc.mul_right _) dvd_rfl
  exact (hb.symm.pow_right (n := 2)).dvd_of_dvd_mul_left h1

/-- Step 2. The homomorphism of `ℤ[i]/(z)` to `ℤ/N` with `x + yi ↦ x + cy`. -/
def phi (hN : (N : ℤ) = a ^ 2 + b ^ 2) (hb : IsCoprime b (N : ℤ)) {c : ℤ}
    (hc : (N : ℤ) ∣ b * c + a) : Gauss ⧸ Ideal.span {(⟨a, b⟩ : Gauss)} →+* ZMod N :=
  Ideal.Quotient.lift _ (evalMod N c (c_sq hN hb hc)) (by
    intro w hw
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hw
    -- `φ(z) = a + cb ≡ 0`
    have h1 : evalMod N c (c_sq hN hb hc) (⟨a, b⟩ : Gauss) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 hc
      push_cast at this
      rw [evalMod_apply, add_comm]
      exact this
    rw [map_mul, h1, zero_mul])

theorem phi_mk (hN : (N : ℤ) = a ^ 2 + b ^ 2) (hb : IsCoprime b (N : ℤ)) {c : ℤ}
    (hc : (N : ℤ) ∣ b * c + a) (w : Gauss) :
    phi hN hb hc (Ideal.Quotient.mk _ w) = ((w.re + c * w.im : ℤ) : ZMod N) := by
  rw [phi, Ideal.Quotient.lift_mk, evalMod_apply]
  push_cast
  ring

/-- Steps 2 and 3. It is onto, and by the count of the classes it is one-to-one. -/
theorem phi_bijective (hN : (N : ℤ) = a ^ 2 + b ^ 2) (hz : (⟨a, b⟩ : Gauss) ≠ 0)
    (hb : IsCoprime b (N : ℤ)) {c : ℤ} (hc : (N : ℤ) ∣ b * c + a) :
    Function.Bijective (phi hN hb hc) := by
  have hs : Function.Surjective (phi hN hb hc) := fun u => by
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective u
    exact ⟨Ideal.Quotient.mk _ (x : Gauss), by rw [phi_mk]; simp⟩
  obtain ⟨hfin, hcard, -⟩ := ResidueCount.residue_count gauss_disc i_root _ hz
  rw [gauss_norm, ← hN] at hcard
  exact hs.bijective_of_nat_card_le (by rw [Nat.card_zmod]; exact_mod_cast hcard.le)

/-- `ring.gauss.residues.proof`. Let `z = a + bi ≠ 0` and `N = a² + b²`. Equivalent are:
(a) `a` and `b` are coprime; (b) every class modulo `z` contains an integer; (c) `i ≡ c` modulo `z`
for an integer `c`. If they hold, then `b` can be inverted modulo `N`, and for an integer `c` with
`bc ≡ -a` modulo `N`, of which there is one, `x + yi ↦ x + cy` is an isomorphism of rings from
`ℤ[i]/(z)` onto `ℤ/N`. -/
theorem residues (a b : ℤ) (hz : (⟨a, b⟩ : Gauss) ≠ 0) (N : ℕ) (hN : (N : ℤ) = a ^ 2 + b ^ 2) :
    [IsCoprime a b,
      ∀ q : Gauss ⧸ Ideal.span {(⟨a, b⟩ : Gauss)}, ∃ x : ℤ, Ideal.Quotient.mk _ (x : Gauss) = q,
      ∃ c : ℤ, i - (c : Gauss) ∈ Ideal.span {(⟨a, b⟩ : Gauss)}].TFAE ∧
    (IsCoprime a b → IsCoprime b (N : ℤ) ∧ (∃ c : ℤ, (N : ℤ) ∣ b * c + a) ∧
      ∀ c : ℤ, (N : ℤ) ∣ b * c + a →
        ∃ e : Gauss ⧸ Ideal.span {(⟨a, b⟩ : Gauss)} ≃+* ZMod N,
          ∀ x y : ℤ, e (Ideal.Quotient.mk _ ⟨x, y⟩) = ((x + c * y : ℤ) : ZMod N)) := by
  constructor
  · tfae_have 1 → 2 := by
      -- Step 4
      intro hab q
      have hb := coprime_norm hN hab
      obtain ⟨c, hc⟩ := exists_c (a := a) hb
      obtain ⟨x, hx⟩ := ZMod.intCast_surjective (phi hN hb hc q)
      refine ⟨x, (phi_bijective hN hz hb hc).1 ?_⟩
      rw [phi_mk, ← hx]
      simp
    tfae_have 2 → 3 := by
      intro h
      obtain ⟨c, hc⟩ := h (Ideal.Quotient.mk _ i)
      exact ⟨c, Ideal.Quotient.eq.1 hc.symm⟩
    tfae_have 3 → 1 := by
      -- Step 5
      rintro ⟨c, hc⟩
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h1 : ((Int.gcd a b : ℤ) : Gauss) ∣ ⟨a, b⟩ :=
        int_dvd_iff.2 ⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩
      have h2 := (int_dvd_iff.1 (h1.trans (Ideal.mem_span_singleton.1 hc))).2
      have h3 : (Int.gcd a b : ℤ) ∣ 1 := by simpa using h2
      exact Nat.dvd_one.1 (by exact_mod_cast h3)
    tfae_finish
  · intro hab
    have hb := coprime_norm hN hab
    exact ⟨hb, exists_c hb, fun c hc =>
      ⟨RingEquiv.ofBijective _ (phi_bijective hN hz hb hc), fun x y => phi_mk hN hb hc ⟨x, y⟩⟩⟩

/-- The examples of `ring.gauss.residues`: `i ≡ -2` modulo `2 + i` and `x + yi ↦ x - 2y` is an
isomorphism onto `ℤ/5`; `i ≡ 18` modulo `3 + 4i` and the ring is `ℤ/25`; modulo `5` there are `25`
classes, but no integer is congruent to `i`. -/
theorem examples :
    (i - ((-2 : ℤ) : Gauss) ∈ Ideal.span {(⟨2, 1⟩ : Gauss)} ∧
      ∃ e : Gauss ⧸ Ideal.span {(⟨2, 1⟩ : Gauss)} ≃+* ZMod 5,
        ∀ x y : ℤ, e (Ideal.Quotient.mk _ ⟨x, y⟩) = ((x - 2 * y : ℤ) : ZMod 5)) ∧
    (i - ((18 : ℤ) : Gauss) ∈ Ideal.span {(⟨3, 4⟩ : Gauss)} ∧
      Nonempty (Gauss ⧸ Ideal.span {(⟨3, 4⟩ : Gauss)} ≃+* ZMod 25)) ∧
    (Nat.card (Gauss ⧸ Ideal.span {(5 : Gauss)}) = 25 ∧
      ¬ ∃ c : ℤ, i - (c : Gauss) ∈ Ideal.span {(5 : Gauss)}) := by
  have ne : ∀ x y : ℤ, x ≠ 0 → (⟨x, y⟩ : Gauss) ≠ 0 := fun x y hx h0 =>
    hx (congrArg QuadraticAlgebra.re h0)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ResidueCount.examples.2.1, ?_⟩
  · exact Ideal.mem_span_singleton.2 ⟨1, by ext <;> simp⟩
  · obtain ⟨e, he⟩ := ((residues 2 1 (ne _ _ (by norm_num)) 5 (by norm_num)).2
      ⟨0, 1, by norm_num⟩).2.2 (-2) (by norm_num)
    exact ⟨e, fun x y => by rw [he]; congr 1; ring⟩
  · -- `i - 18 = (3 + 4i)(-2 + 3i)`
    exact Ideal.mem_span_singleton.2 ⟨⟨-2, 3⟩, by ext <;> simp⟩
  · obtain ⟨e, -⟩ := ((residues 3 4 (ne _ _ (by norm_num)) 25 (by norm_num)).2
      ⟨-1, 1, by norm_num⟩).2.2 18 (by norm_num)
    exact ⟨e⟩
  · intro h
    have h1 := ((residues 5 0 (ne _ _ (by norm_num)) 25 (by norm_num)).1.out 3 1).1 h
    rw [Int.isCoprime_iff_gcd_eq_one] at h1
    norm_num at h1

end Arche.Lessons.Next.N1Gaussian.Residues
