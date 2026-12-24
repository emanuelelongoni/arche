import Arche.Lessons.DedekindZeta.Quadratic

/-! Auxiliary facts on the quadratic fields `ℚ(√d)` for the examples and exercises of the family
`nt.dedekind-zeta`: the discriminant, the criterion for splitting that the atoms cite from
`nt.ideals.split`, and the values of the character. -/

namespace Arche.Lessons.DedekindZeta.SharedFields
open NumberField Module Ideal
open Arche.Lessons.DedekindZeta.SharedPrimes Arche.Lessons.DedekindZeta.SharedQuadratic
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (h2 : finrank ℚ K = 2)
include h2

lemma discr_unique {E : ℤ} (hE : Int.IsFundamentalDiscr E) (ns : ¬ IsSquare E) {z : K}
    (hz : z ^ 2 = E) : discr K = E := by
  have hD := QuadraticCharacter.fundamental h2
  obtain ⟨y, hy⟩ := QuadraticCharacter.exists_sqrt h2
  have E0 := hE.ne_zero
  have z0 : z ≠ 0 := by rintro rfl; rw [zero_pow two_ne_zero] at hz; exact E0 (by exact_mod_cast hz.symm)
  -- the quotient of the two square roots is rational
  obtain ⟨b, hb⟩ : ∃ b : ℚ, (b : K) = y / z := by
    have := QuadraticCharacter.quadratic_isGalois h2
    have fixed : ∀ t : Gal(K/ℚ), t (y / z) = y / z := by
      intro t
      by_cases ht : t = 1
      · simp [ht]
      have flip {w : K} {d : ℤ} (hw : w ^ 2 = d) (hd : ¬ IsSquare d) : t w = -w := by
        have e : t w ^ 2 = w ^ 2 := by rw [← map_pow, hw, map_intCast]
        refine (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left fun h => hd ?_
        have all : ∀ s : Gal(K/ℚ), s w = w := by
          intro s
          by_cases hs : s = 1
          · simp [hs]
          · rw [(QuadraticCharacter.two_automorphisms h2 hs ht).1, h]
        obtain ⟨q, hq⟩ := (IsGalois.mem_bot_iff_fixed w).mpr all
        have hq' : (algebraMap ℚ K q) = w := hq
        rw [← hq', ← map_pow, ← map_intCast (algebraMap ℚ K)] at hw
        have := (algebraMap ℚ K).injective hw
        exact Rat.isSquare_intCast_iff.mp ⟨q, by rw [← sq, this]⟩
      rw [map_div₀, flip hy (QuadraticCharacter.not_square h2), flip hz ns, neg_div_neg_eq]
    obtain ⟨q, hq⟩ := (IsGalois.mem_bot_iff_fixed (y / z)).mpr fixed
    exact ⟨q, by rw [← hq]; simp⟩
  have e : (discr K : ℚ) = b ^ 2 * E := by
    have : ((discr K : ℚ) : K) = ((b ^ 2 * E : ℚ) : K) := by
      push_cast; rw [hb, div_pow, ← hy, ← hz]; field_simp
    exact_mod_cast this
  -- clear the denominator
  have e' : discr K * (b.den : ℤ) ^ 2 = b.num ^ 2 * E := by
    have := Rat.num_div_den b
    have d0 : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
    rw [← this] at e
    field_simp at e
    exact_mod_cast (by linarith : (discr K : ℚ) * (b.den : ℚ) ^ 2 = (b.num : ℚ) ^ 2 * E)
  have cop : IsCoprime ((b.den : ℤ) ^ 2) (b.num ^ 2) :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using b.reduced.symm)).pow
  obtain ⟨f, hf⟩ : (b.den : ℤ) ^ 2 ∣ E := cop.dvd_of_dvd_mul_left ⟨discr K, by rw [← e']; ring⟩
  have hf' : discr K = b.num ^ 2 * f := by
    have d0 : (b.den : ℤ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast b.den_ne_zero)
    refine mul_right_cancel₀ d0 ?_
    rw [e', hf]; ring
  have hf'' : discr K = (b.num.natAbs : ℤ) ^ 2 * f := by rw [Int.natAbs_pow_two]; exact hf'
  -- one of the two numbers is odd, so `f` is `0` or `1` modulo `4`
  have f4 : f % 4 = 0 ∨ f % 4 = 1 := by
    have sq (k : ℤ) (h : k % 2 = 1) : (k ^ 2 * f) % 4 = f % 4 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      rw [show (2 * j + 1) ^ 2 * f = f + 4 * ((j ^ 2 + j) * f) by ring]; omega
    have odd : (b.den : ℤ) % 2 = 1 ∨ b.num % 2 = 1 := by
      by_contra h
      push Not at h
      have c := b.reduced
      have : 2 ∣ Nat.gcd b.num.natAbs b.den := Nat.dvd_gcd (by omega) (by omega)
      rw [c] at this; omega
    rcases odd with h | h
    · rw [← sq _ h, ← hf]; exact hE.emod_four_eq_zero_or_one
    · rw [← sq _ h, ← hf']; exact hD.emod_four_eq_zero_or_one
  have a1 := hD.eq_one_of_eq_sq_mul hf'' f4
  have a2 := hE.eq_one_of_eq_sq_mul hf f4
  rw [hf'', hf, a1, a2]

/-- The criterion for splitting. The integer `θ` is a root of `x² - tx + n`, and `t² - 4n = D`. -/
lemma value_eq_one_iff {θ : 𝓞 K} {t n : ℤ} (hθ : θ ^ 2 - t * θ + n = 0)
    (hD : discr K = t ^ 2 - 4 * n) {p : ℕ} (hp : p.Prime) (hpD : ¬ (p : ℤ) ∣ discr K) :
    value K p = 1 ↔ ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - t * r + n := by
  have p0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · intro hv
    rcases cases h2 hp with ⟨N, -, -⟩ | ⟨-, -, v⟩ | ⟨-, -, v⟩
    · -- the residue field has `p` elements
      have := maximal hp
      obtain ⟨⟨P, hP⟩⟩ := (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
      have hN : absNorm P = p := by rw [N.norm P hP, pow_one]
      have pP : (p : 𝓞 K) ∈ P := by
        have := absNorm_mem P
        rwa [hN] at this
      have pr := hP.1
      have : Fact p.Prime := ⟨hp⟩
      have : CharP (𝓞 K ⧸ P) p := by
        refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
        rw [← map_natCast (Ideal.Quotient.mk P)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr pP
      have card : Nat.card (𝓞 K ⧸ P) = p := by rw [← hN, absNorm_apply]; rfl
      have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [card]; exact hp.ne_zero)
      have bij : Function.Surjective (ZMod.castHom (dvd_refl p) (𝓞 K ⧸ P)) :=
        ((Nat.bijective_iff_injective_and_card _).mpr
          ⟨RingHom.injective _, by rw [card, Nat.card_zmod]⟩).2
      obtain ⟨r, hr⟩ := bij (Ideal.Quotient.mk P θ)
      obtain ⟨r, rfl⟩ := ZMod.intCast_surjective r
      refine ⟨r, (CharP.intCast_eq_zero_iff (𝓞 K ⧸ P) p _).mp ?_⟩
      rw [map_intCast] at hr
      have := congrArg (Ideal.Quotient.mk P) hθ
      simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero, ← hr] at this
      push_cast; exact this
    · rw [v] at hv; norm_num at hv
    · rw [v] at hv; norm_num at hv
  · rintro ⟨r, k, hk⟩
    rcases cases h2 hp with ⟨-, -, v⟩ | ⟨-, inert, -⟩ | ⟨-, -, v⟩
    · exact v
    · exfalso
      have := QuadraticCharacter.quadratic_isGalois h2
      have hθK : (θ : K) ^ 2 - t * θ + n = 0 := by
        have := congrArg (algebraMap (𝓞 K) K) hθ
        simpa using this
      -- the nontrivial automorphism maps `θ` to `t - θ`
      obtain ⟨s, hs⟩ : ∃ s : Gal(K/ℚ), s (θ : K) = t - θ := by
        obtain ⟨s, hs⟩ : ∃ s : Gal(K/ℚ), s ≠ 1 := by
          have : Nontrivial Gal(K/ℚ) := by
            rw [← Finite.one_lt_card_iff_nontrivial, IsGalois.card_aut_eq_finrank, h2]; norm_num
          exact exists_ne 1
        refine ⟨s, ?_⟩
        have y2 : (2 * (θ : K) - t) ^ 2 = discr K := by
          rw [hD]; push_cast; linear_combination 4 * hθK
        have ne := mt (QuadraticCharacter.eq_one_iff h2 y2 s).mpr hs
        have e : (s (θ : K)) ^ 2 - t * s θ + n = 0 := by
          have := congrArg s hθK
          simpa using this
        have : (s (θ : K) - θ) * (s θ - (t - θ)) = 0 := by linear_combination e - hθK
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (by rw [map_sub, map_mul, map_ofNat, map_intCast, sub_eq_zero.mp h]) ne
        · exact sub_eq_zero.mp h
      -- both roots are congruent to `r` or both to `t - r`
      have key : ∃ q : ℤ, (p : ℤ) ∣ r ^ 2 - t * r + n ∧ (q = r ∨ q = t - r) ∧
          θ - q ∈ span {(p : 𝓞 K)} := by
        have : (θ - r) * (θ - (t - r : ℤ)) ∈ span {(p : 𝓞 K)} := by
          rw [mem_span_singleton]
          refine ⟨-k, ?_⟩
          have hk' : (r : 𝓞 K) ^ 2 - t * r + n = p * k := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) hk
          push_cast; linear_combination hθ - hk'
        rcases inert.mem_or_mem this with h | h
        exacts [⟨r, ⟨k, hk⟩, .inl rfl, h⟩, ⟨t - r, ⟨k, hk⟩, .inr rfl, h⟩]
      obtain ⟨q, -, hq, h⟩ := key
      obtain ⟨z, hz⟩ := mem_span_singleton.mp h
      have hzK : (θ : K) - q = p * z := by
        have := congrArg (algebraMap (𝓞 K) K) hz
        simpa using this
      have hzs : (t : K) - θ - q = p * s z := by
        have := congrArg s hzK
        simpa [hs] using this
      have int : IsIntegral ℤ ((z : K) + s z) :=
        z.isIntegral_coe.add (z.isIntegral_coe.map (s.toAlgHom.restrictScalars ℤ))
      have rat : (z : K) + s z = algebraMap ℚ K ((t - 2 * q) / p) := by
        rw [map_div₀]; simp only [map_sub, map_mul, map_intCast, map_ofNat, map_natCast]
        rw [eq_div_iff p0]; linear_combination -hzK - hzs
      rw [rat, isIntegral_algebraMap_iff] at int
      obtain ⟨j, hj⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
      have p0' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hj' : t - 2 * q = p * j := by
        have : (j : ℚ) = (t - 2 * q) / p := hj
        rw [eq_div_iff p0'] at this
        exact_mod_cast (by linarith : (t : ℚ) - 2 * q = p * j)
      apply hpD
      rw [hD]
      refine ⟨p * j ^ 2 - 4 * k, ?_⟩
      rcases hq with rfl | rfl
      · linear_combination (t - 2 * q + p * j) * hj' - 4 * hk
      · linear_combination (t - 2 * (t - r) + p * j) * hj' - 4 * hk
    · exact absurd ((value_eq_zero_iff h2 hp).mp v) hpD

/-- At the integers that are coprime to `D` the values are `1` and `-1`. -/
lemma unit_values {n : ℕ} (hn : 0 < n) (h : n.Coprime (discr K).natAbs) :
    chi K n = 1 ∨ chi K n = -1 := by
  obtain ⟨χ, hχ, -⟩ := (Quadratic.quadratic K h2).2.2.2.1
  have := χ.unit_norm_eq_one (ZMod.unitOfCoprime n h)
  rw [ZMod.coe_unitOfCoprime, hχ n hn, Complex.norm_intCast] at this
  have : |chi K n| = 1 := by exact_mod_cast this
  exact abs_eq (by norm_num) |>.mp this

end
end Arche.Lessons.DedekindZeta.SharedFields
