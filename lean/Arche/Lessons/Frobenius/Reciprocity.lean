import Arche.Lessons.Frobenius.Cyclotomic
import Arche.Lessons.Reciprocity.GaussSums
import Arche.Lessons.Reciprocity.MinusOne

/-! # Quadratic reciprocity: one prime, seen in two fields -/

namespace Arche.Lessons.Frobenius.Reciprocity

open NumberField Ideal Polynomial IntermediateField
open Arche.Lessons.Frobenius
open Arche.Lessons.Reciprocity (GaussSums.g GaussSums.gaussSquare MinusOne.byEuler)

variable {L : Type*} [Field L] [NumberField L] {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

/-- `q* = (-1) ^ ((q - 1) / 2) q`. -/
def qstar (q : ℕ) : ℤ := (-1) ^ ((q - 1) / 2) * q

/-- The Gauss sum `γ` as an element of the ring of integers. -/
noncomputable def γ (ζ : 𝓞 L) : 𝓞 L :=
  ∑ t : ZMod q, (quadraticChar (ZMod q) t : 𝓞 L) * ζ ^ t.val

omit [NumberField L] in
lemma coe_γ (ζ : 𝓞 L) : algebraMap (𝓞 L) L (γ (q := q) ζ) = GaussSums.g (p := q) (ζ : L) 1 := by
  simp [γ, GaussSums.g, map_sum]

/-- Step 1. `γ ^ 2 = q*`, and `σ_a γ = (a / q) γ`. -/
theorem step1 (h2 : q ≠ 2) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ q) :
    (γ (q := q) ζ) ^ 2 = (qstar q : 𝓞 L) ∧
    ∀ (σ : Gal(L/ℚ)) (a : ℕ), σ • ζ = ζ ^ a →
      σ • γ (q := q) ζ = (legendreSym q a : 𝓞 L) * γ (q := q) ζ := by
  have hz : IsPrimitiveRoot (ζ : L) q := hζ.map_of_injective RingOfIntegers.coe_injective
  obtain ⟨tw, sq⟩ := GaussSums.gaussSquare h2 hz.pow_eq_one (hz.ne_one hq.out.one_lt)
  refine ⟨?_, fun σ a ha => ?_⟩
  · apply RingOfIntegers.coe_injective
    rw [map_pow, coe_γ, sq]
    simp [qstar]
  · have act : σ • γ (q := q) ζ =
        ∑ t : ZMod q, (quadraticChar (ZMod q) t : 𝓞 L) * ζ ^ ((a : ZMod q) * t).val := by
      change MulSemiringAction.toRingHom _ (𝓞 L) σ (γ (q := q) ζ) = _
      rw [γ, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, map_intCast, map_pow]
      congr 1
      change (σ • ζ) ^ _ = _
      rw [ha, ← pow_mul, Cyclotomic.pow_eq_iff hζ, ← ZMod.natCast_eq_natCast_iff]
      simp
    apply RingOfIntegers.coe_injective
    rw [act, map_mul, coe_γ]
    have := tw a
    simp only [GaussSums.g, Int.cast_natCast] at this ⊢
    simpa [map_sum] using this

/-- Steps 2 and 3 in any field `ℚ(ζ)`: the two values of `Fr_p γ`. -/
theorem compare [IsCyclotomicExtension {q} ℚ L] (h2p : p ≠ 2) (h2q : q ≠ 2) (ne : p ≠ q) :
    legendreSym q p = legendreSym p (qstar q) := by
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {q} ℚ L
  obtain ⟨ζ, hζ⟩ : ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ q :=
    ⟨_, (IsCyclotomicExtension.zeta_spec q ℚ L).toInteger_isPrimitiveRoot⟩
  have hpq : ¬ p ∣ q := fun h => ne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  obtain ⟨Q, _, hQ⟩ := Element.exists_prime L p
  obtain ⟨unr, fro⟩ := Cyclotomic.partA hζ hpq Q hQ
  obtain ⟨σ, hσ, -⟩ := (Element.partA Q hQ unr).1
  obtain ⟨sq, act⟩ := step1 h2q hζ
  -- Step 2: `Fr_p = σ_p`
  have s2 : σ • γ (q := q) ζ = (legendreSym q p : 𝓞 L) * γ (q := q) ζ := act σ p ((fro σ).mp hσ)
  -- Step 3: `Fr_p γ ≡ γ ^ p` modulo `Q`
  have nd : ¬ (p : ℤ) ∣ qstar q := by
    rw [qstar, IsUnit.dvd_mul_left ((isUnit_one.neg).pow _), Int.natCast_dvd_natCast]
    exact hpq
  have s3 : σ • γ (q := q) ζ = (legendreSym p (qstar q) : 𝓞 L) * γ (q := q) ζ :=
    Shared.frob_sqrt h2p sq nd Q hQ hσ
  have γ0 : γ (q := q) ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, eq_comm, Int.cast_eq_zero] at sq
    exact nd (sq ▸ dvd_zero _)
  exact_mod_cast mul_right_cancel₀ γ0 (s2.symm.trans s3)

/-- nt.reciprocity.reciprocity.proof-by-frobenius. The Frobenius element of `p` in
`ℚ(exp (2πi/q))`, evaluated on the Gauss sum in two ways. -/
theorem reciprocity (h2p : p ≠ 2) (h2q : q ≠ 2) (ne : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by
  obtain ⟨_, _⟩ := Cyclotomic.complex q
  have h := compare (L := ℚ⟮Complex.exp (2 * Real.pi * Complex.I / q)⟯) h2p h2q ne
  have qn : ((q : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  -- Step 4
  have pow (k : ℕ) : legendreSym p ((-1) ^ k) = legendreSym p (-1) ^ k :=
    map_pow (legendreSym.hom p) (-1) k
  rw [h, qstar, legendreSym.mul, pow, (MinusOne.byEuler (hp.out.odd_of_ne_two h2p)).1, mul_assoc,
    ← sq, legendreSym.sq_one p qn, mul_one, ← pow_mul]

/-- The two cases (a) and (b) of the statement. -/
theorem squareCases (h2p : p ≠ 2) (h2q : q ≠ 2) (ne : p ≠ q) :
    ((p % 4 = 1 ∨ q % 4 = 1) → (IsSquare (p : ZMod q) ↔ IsSquare (q : ZMod p))) ∧
    ((p % 4 = 3 ∧ q % 4 = 3) → (IsSquare (p : ZMod q) ↔ ¬ IsSquare (q : ZMod p))) := by
  have h := reciprocity h2p h2q ne
  have pn : ((p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ne ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h).symm
  have qn : ((q : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have ea := legendreSym.eq_one_iff q pn
  have eb := legendreSym.eq_one_iff p qn
  rw [Int.cast_natCast] at ea eb
  rw [← ea, ← eb]
  constructor
  · intro c
    have ev : Even ((p - 1) / 2 * ((q - 1) / 2)) := by
      rw [Nat.even_mul]
      rcases c with c | c
      · left; rw [Nat.even_iff]; omega
      · right; rw [Nat.even_iff]; omega
    rw [ev.neg_one_pow] at h
    rcases legendreSym.eq_one_or_neg_one q pn with a | a <;>
      rcases legendreSym.eq_one_or_neg_one p qn with b | b <;> rw [a, b] at h ⊢ <;>
      first | norm_num at h ⊢ | norm_num at h
  · rintro ⟨c, d⟩
    have od : Odd ((p - 1) / 2 * ((q - 1) / 2)) := by
      rw [Nat.odd_mul, Nat.odd_iff, Nat.odd_iff]; omega
    rw [od.neg_one_pow] at h
    rcases legendreSym.eq_one_or_neg_one q pn with a | a <;>
      rcases legendreSym.eq_one_or_neg_one p qn with b | b <;> rw [a, b] at h ⊢ <;>
      first | norm_num at h ⊢ | norm_num at h

end Arche.Lessons.Frobenius.Reciprocity
