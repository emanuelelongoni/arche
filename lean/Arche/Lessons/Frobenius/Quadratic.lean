import Arche.Lessons.Frobenius.Reciprocity

/-! # Every quadratic field is cyclotomic -/

namespace Arche.Lessons.Frobenius.Quadratic

open NumberField Ideal Polynomial IntermediateField
open Arche.Lessons.Frobenius
open Arche.Lessons.Frobenius.Reciprocity (qstar)

/-- `q* ≡ 1` modulo `4`, and `q* = q` or `q* = -q`. -/
lemma star_mod {q : ℕ} (hq : q % 2 = 1) : qstar q % 4 = 1 ∧ (qstar q = q ∨ qstar q = -q) := by
  unfold qstar
  rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h | h
  · rw [(Nat.even_iff.mpr (by omega) : Even ((q - 1) / 2)).neg_one_pow]; omega
  · rw [(Nat.odd_iff.mpr (by omega) : Odd ((q - 1) / 2)).neg_one_pow]; omega

section roots
variable (E : IntermediateField ℚ ℂ) {n : ℕ} [NeZero n] {z : ℂ}

/-- The Gauss sum gives a square root of `q*` in each field with the `q`-th roots of unity. -/
lemma root_star (hz : IsPrimitiveRoot z n) (mem : z ∈ E) {q : ℕ} [hq : Fact q.Prime]
    (h2 : q ≠ 2) (hqn : q ∣ n) : ∃ y ∈ E, y ^ 2 = (qstar q : ℂ) := by
  obtain ⟨m, rfl⟩ := hqn
  have hw : IsPrimitiveRoot (z ^ m) q := hz.pow (NeZero.pos _) (mul_comm _ _)
  refine ⟨_, ?_, by
    simpa [qstar] using (Arche.Lessons.Reciprocity.GaussSums.gaussSquare h2 hw.pow_eq_one
      (hw.ne_one hq.out.one_lt)).2⟩
  exact sum_mem fun t _ => mul_mem (intCast_mem _ _) (pow_mem (pow_mem mem _) _)

/-- `i` is a fourth root of unity. -/
lemma root_neg_one (hz : IsPrimitiveRoot z n) (mem : z ∈ E) (h : 4 ∣ n) :
    ∃ y ∈ E, y ^ 2 = (-1 : ℂ) := by
  obtain ⟨m, rfl⟩ := h
  have hw : IsPrimitiveRoot (z ^ m) 4 := hz.pow (NeZero.pos _) (mul_comm _ _)
  refine ⟨_, pow_mem mem m, ?_⟩
  have h2 : IsPrimitiveRoot ((z ^ m) ^ 2) 2 := hw.pow (by norm_num) (by norm_num)
  exact h2.eq_neg_one_of_two_right

/-- `ζ₈ + ζ₈⁻¹` is a square root of `2`. -/
lemma root_two (hz : IsPrimitiveRoot z n) (mem : z ∈ E) (h : 8 ∣ n) :
    ∃ y ∈ E, y ^ 2 = (2 : ℂ) := by
  obtain ⟨m, rfl⟩ := h
  have hw : IsPrimitiveRoot (z ^ m) 8 := hz.pow (NeZero.pos _) (mul_comm _ _)
  have h2 : IsPrimitiveRoot ((z ^ m) ^ 4) 2 := hw.pow (by norm_num) (by norm_num)
  have h4 := h2.eq_neg_one_of_two_right
  have w0 := hw.ne_zero (by norm_num)
  refine ⟨_, add_mem (pow_mem mem m) (inv_mem (pow_mem mem m)), ?_⟩
  field_simp
  linear_combination h4

/-- The product of the `q*`. -/
lemma root_prod (hz : IsPrimitiveRoot z n) (mem : z ∈ E) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ q ≠ 2 ∧ q ∣ n) :
    ∃ y ∈ E, ∃ e : ℤ, y ^ 2 = (e : ℂ) ∧ e % 4 = 1 ∧
      (e = ((∏ q ∈ s, q : ℕ) : ℤ) ∨ e = -((∏ q ∈ s, q : ℕ) : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, 1, by simp⟩
  | insert q s hq ih =>
    obtain ⟨y, hy, e, h1, h2, h3⟩ := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
    obtain ⟨pr, odd, dvd⟩ := hs q (Finset.mem_insert_self _ _)
    have : Fact q.Prime := ⟨pr⟩
    obtain ⟨x, hx, hx2⟩ := root_star E hz mem odd dvd
    obtain ⟨m1, m2⟩ := star_mod (Nat.odd_iff.mp (pr.odd_of_ne_two odd))
    refine ⟨x * y, mul_mem hx hy, qstar q * e, by rw [mul_pow, hx2, h1]; push_cast; rfl, ?_, ?_⟩
    · rw [Int.mul_emod, m1, h2]; norm_num
    · rw [Finset.prod_insert hq]
      push_cast at h3 ⊢
      rcases m2 with m | m <;> rcases h3 with h | h <;> rw [m, h]
      · left; ring
      · right; ring
      · right; ring
      · left; ring

/-- The number `n` of the statement. -/
def level (d : ℤ) : ℕ := if d % 4 = 1 then d.natAbs else 4 * d.natAbs

/-- Step 1. A square root of `d` in the field. -/
theorem step1 {d : ℤ} (hd : Squarefree d) (hn : n = level d) (hz : IsPrimitiveRoot z n)
    (mem : z ∈ E) : ∃ y ∈ E, y ^ 2 = (d : ℂ) := by
  have sf : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hd
  have dn : d.natAbs ∣ n := by
    rw [hn, level]; split
    · exact dvd_rfl
    · exact dvd_mul_left _ _
  rcases Nat.even_or_odd d.natAbs with ev | odd
  · -- `d` is even: `d = ± 2 ∏ q*`, and `8 ∣ n`
    obtain ⟨m, hm⟩ := ev.two_dvd
    have m4 : d % 4 ≠ 1 := by omega
    rw [level, ite_eq_right m4] at hn
    have h8 : 8 ∣ n := ⟨m, by rw [hn, hm]; ring⟩
    have sfm : Squarefree m := sf.squarefree_of_dvd ⟨2, by rw [hm]; ring⟩
    have mo : m % 2 = 1 := by
      by_contra h
      obtain ⟨r, rfl⟩ : 2 ∣ m := by omega
      have := sf 2 ⟨r, by rw [hm]; ring⟩
      norm_num at this
    obtain ⟨y, hy, e, h1, -, h3⟩ := root_prod E hz mem m.primeFactors fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors hq, by
        rintro rfl; have := Nat.dvd_of_mem_primeFactors hq; omega,
        (Nat.dvd_of_mem_primeFactors hq).trans ((Dvd.intro_left 2 hm.symm).trans dn)⟩
    rw [Nat.prod_primeFactors_of_squarefree sfm] at h3
    obtain ⟨t, ht, ht2⟩ := root_two E hz mem h8
    obtain ⟨i, hi, hi2⟩ := root_neg_one E hz mem ((by norm_num : 4 ∣ 8).trans h8)
    rcases (by omega : d = 2 * e ∨ d = -(2 * e)) with h | h
    · exact ⟨t * y, mul_mem ht hy, by rw [mul_pow, ht2, h1, h]; push_cast; ring⟩
    · exact ⟨i * (t * y), mul_mem hi (mul_mem ht hy), by
        rw [mul_pow, mul_pow, hi2, ht2, h1, h]; push_cast; ring⟩
  · -- `d` is odd: `d = ± ∏ q*`, with the sign `+` exactly for `d ≡ 1` modulo `4`
    have do' := Nat.odd_iff.mp odd
    obtain ⟨y, hy, e, h1, h2, h3⟩ := root_prod E hz mem d.natAbs.primeFactors fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors hq, by
        rintro rfl; have := Nat.dvd_of_mem_primeFactors hq; omega,
        (Nat.dvd_of_mem_primeFactors hq).trans dn⟩
    rw [Nat.prod_primeFactors_of_squarefree sf] at h3
    by_cases m4 : d % 4 = 1
    · exact ⟨y, hy, by rw [h1, show e = d by omega]⟩
    · rw [level, ite_eq_right m4] at hn
      obtain ⟨i, hi, hi2⟩ := root_neg_one E hz mem ⟨_, hn⟩
      refine ⟨i * y, mul_mem hi hy, ?_⟩
      rw [mul_pow, hi2, h1, show d = -e by omega]
      push_cast; ring

end roots

section character
variable {L : Type*} [Field L] [NumberField L] {n : ℕ} [NeZero n]

/-- Step 2. `χ(a) = σ_a(√d) / √d` is a homomorphism, and `χ(p)` is the Legendre symbol. -/
theorem step2 [IsCyclotomicExtension {n} ℚ L] {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ n) {d : ℤ}
    (hd : d ≠ 0) {x : 𝓞 L} (hx : x ^ 2 = d) :
    ∃ χ : (ZMod n)ˣ →* ℤˣ,
      (∀ (a : (ZMod n)ˣ) (σ : Gal(L/ℚ)), σ • ζ = ζ ^ (a : ZMod n).val →
        σ • x = ((χ a : ℤ) : 𝓞 L) * x) ∧
      ∀ (p : ℕ) [Fact p.Prime] (h : p.Coprime n), p ≠ 2 → ¬ (p : ℤ) ∣ d →
        legendreSym p d = χ (ZMod.unitOfCoprime p h) := by
  classical
  have gal : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have x0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, Int.cast_eq_zero] at hx
    exact hd hx
  let ψ (σ : Gal(L/ℚ)) : ℤˣ := if σ • x = x then 1 else -1
  have hψ (σ : Gal(L/ℚ)) : σ • x = ((ψ σ : ℤ) : 𝓞 L) * x := by
    have sq : (σ • x) ^ 2 = x ^ 2 := by
      rw [← smul_pow', hx]
      exact map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) σ) d
    by_cases h : σ • x = x
    · simp [ψ, h]
    · rw [(sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left h]
      simp only [ψ, ite_eq_right h]
      simp
  have uniq (u v : ℤˣ) (h : ((u : ℤ) : 𝓞 L) * x = ((v : ℤ) : 𝓞 L) * x) : u = v := by
    have := mul_right_cancel₀ x0 h
    exact Units.ext (by exact_mod_cast this)
  let Ψ : Gal(L/ℚ) →* ℤˣ := MonoidHom.mk' ψ fun σ τ => by
    apply uniq
    rw [← hψ, mul_smul, hψ τ, smul_mul', hψ σ,
      show σ • ((ψ τ : ℤ) : 𝓞 L) = ((ψ τ : ℤ) : 𝓞 L) from
        map_intCast (MulSemiringAction.toRingHom _ (𝓞 L) σ) _]
    push_cast; ring
  let e := IsCyclotomicExtension.Rat.galEquivZMod n L
  have main (a : (ZMod n)ˣ) (σ : Gal(L/ℚ)) (h : σ • ζ = ζ ^ (a : ZMod n).val) :
      σ • x = (((Ψ.comp e.symm.toMonoidHom) a : ℤ) : 𝓞 L) * x := by
    have : σ = e.symm a := by
      apply Cyclotomic.ext_zeta hζ
      rw [h, IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq n L _ hζ.pow_eq_one]
      change _ = ζ ^ (e (e.symm a) : ZMod n).val
      rw [MulEquiv.apply_symm_apply]
    rw [this]
    exact hψ _
  refine ⟨Ψ.comp e.symm.toMonoidHom, main, fun p _ h h2 hpd => ?_⟩
  have hp : p.Prime := Fact.out
  obtain ⟨Q, _, hQ⟩ := Element.exists_prime L p
  obtain ⟨unr, fro⟩ := Cyclotomic.partA hζ ((Nat.Prime.coprime_iff_not_dvd hp).mp h) Q hQ
  obtain ⟨σ, hσ, -⟩ := (Element.partA Q hQ unr).1
  have s1 := main (ZMod.unitOfCoprime p h) σ (by
    rw [(fro σ).mp hσ, Cyclotomic.pow_eq_iff hζ, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact (Nat.mod_modEq p n).symm)
  have s2 := Shared.frob_sqrt h2 hx hpd Q hQ hσ
  exact_mod_cast mul_right_cancel₀ x0 (s2.symm.trans s1)

end character

/-- An element of `L` whose square is an integer is in the ring of integers. -/
lemma integral {L : Type*} [Field L] {y : L} {d : ℤ} (hy : y ^ 2 = d) :
    ∃ x : 𝓞 L, algebraMap (𝓞 L) L x = y ∧ x ^ 2 = d := by
  have int : IsIntegral ℤ y := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [hy]; exact isIntegral_algebraMap (R := ℤ) (x := d)
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 L, algebraMap (𝓞 L) L x = y := ⟨⟨y, int⟩, rfl⟩
  refine ⟨x, rfl, RingOfIntegers.coe_injective ?_⟩
  rw [map_pow, map_intCast]; exact hy

/-- nt.frobenius.quadratic.proof. Parts (a) and (b), with the consequence that whether `d` is a
square modulo `p` depends only on `p` modulo `n`. -/
theorem quadratic (d : ℤ) (hd : Squarefree d) :
    (∀ x : ℂ, x ^ 2 = d →
      ℚ⟮x⟯ ≤ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / (level d : ℕ))⟯) ∧
    (∃ χ : (ZMod (level d))ˣ →* ℤˣ, ∀ (p : ℕ) [Fact p.Prime] (h : p.Coprime (level d)), p ≠ 2 →
      legendreSym p d = χ (ZMod.unitOfCoprime p h)) ∧
    ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ 2 → q ≠ 2 → p.Coprime (level d) →
      p ≡ q [MOD level d] → (IsSquare (d : ZMod p) ↔ IsSquare (d : ZMod q)) := by
  have d0 : d ≠ 0 := hd.ne_zero
  have : NeZero (level d) := ⟨by unfold level; split <;> simp [d0]⟩
  have dn : d ∣ level d := by
    rw [← Int.natAbs_dvd]
    unfold level; split
    · exact dvd_rfl
    · push_cast; exact dvd_mul_left _ _
  have nd {p : ℕ} [hp : Fact p.Prime] (h : p.Coprime (level d)) : ¬ (p : ℤ) ∣ d := fun h' =>
    (Nat.Prime.coprime_iff_not_dvd hp.out).mp h (Int.natCast_dvd_natCast.mp (h'.trans dn))
  have hz := Complex.isPrimitiveRoot_exp (level d) (NeZero.ne _)
  obtain ⟨y, hy, hy2⟩ := step1 _ hd rfl hz (mem_adjoin_simple_self ℚ _)
  obtain ⟨_, _⟩ := Cyclotomic.complex (level d)
  obtain ⟨x, -, hx⟩ := integral (L := ℚ⟮Complex.exp (2 * Real.pi * Complex.I / (level d : ℕ))⟯)
    (y := ⟨y, hy⟩) (d := d) (Subtype.ext (by push_cast; exact hy2))
  obtain ⟨χ, -, hχ⟩ := step2
    (IsCyclotomicExtension.zeta_spec (level d) ℚ
      ℚ⟮Complex.exp (2 * Real.pi * Complex.I / (level d : ℕ))⟯).toInteger_isPrimitiveRoot d0 hx
  refine ⟨fun x hx => ?_, ⟨χ, fun p _ h h2 => hχ p h h2 (nd h)⟩, fun p q _ _ hp hq h c => ?_⟩
  · rw [adjoin_simple_le_iff]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hy2.symm) with rfl | rfl
    · exact hy
    · exact neg_mem hy
  · have h' : q.Coprime (level d) := by
      rw [Nat.Coprime, ← c.gcd_eq]; exact h
    have e : ZMod.unitOfCoprime p h = ZMod.unitOfCoprime q h' :=
      Units.ext (by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr c)
    have cast {p : ℕ} [Fact p.Prime] (h : p.Coprime (level d)) : (d : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact nd h
    rw [← legendreSym.eq_one_iff p (cast h), ← legendreSym.eq_one_iff q (cast h'),
      hχ p h hp (nd h), hχ q h' hq (nd h'), e]

end Arche.Lessons.Frobenius.Quadratic
