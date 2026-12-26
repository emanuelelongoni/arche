import Arche.Lessons.Next.N3Finite.Returning
import Mathlib.Algebra.CharP.CharAndCard

/-! The subfields of a finite field, found inside the field: each is the solution set of one
equation. -/

noncomputable section
namespace Arche.Lessons.Next.N3Finite.DivisorsInside

/-- `E_d = {x ∈ E : x^(p^d) = x}`. -/
def solutions (E : Type*) [Monoid E] (p d : ℕ) : Set E := {x : E | x ^ p ^ d = x}

variable {E : Type*} [Field E] [Finite E] {p n : ℕ}

lemma char_eq (hp : p.Prime) (hE : Nat.card E = p ^ n) : CharP E p := by
  let _ := Fintype.ofFinite E
  have := Fact.mk hp
  exact charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card, hE])

/-- fld.power.returning with `q = p` and `m = d`, over the prime field: for `d` dividing `n` the set
`E_d` is a subfield with `p^d` elements. This is Step 2. -/
lemma step2 (hp : p.Prime) (hE : Nat.card E = p ^ n) {d : ℕ} (hd : 1 ≤ d) (hn : d ∣ n) :
    ∃ S : Subfield E, (S : Set E) = solutions E p d ∧ Nat.card S = p ^ d := by
  have := char_eq hp hE
  have := Fact.mk hp
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  have h := (Returning.returning (F := ZMod p) (Nat.card_zmod p) hE hd).2.1
  rwa [Nat.gcd_eq_left hn] at h

/-- Step 1. A subfield has `p^d` elements for a positive divisor `d` of `n`, and it is `E_d`. -/
lemma step1 (hp : p.Prime) (hE : Nat.card E = p ^ n) (S : Subfield E) :
    ∃ d, 1 ≤ d ∧ d ∣ n ∧ Nat.card S = p ^ d ∧ (S : Set E) = solutions E p d := by
  have := char_eq hp hE
  let _ := Fintype.ofFinite S
  have : CharP S p := (algebraMap S E).charP (algebraMap S E).injective p
  -- the size is a power of `p` (fld.finite.prime-base)
  obtain ⟨d, -, hd⟩ := FiniteField.card S p
  have hS : Nat.card S = p ^ (d : ℕ) := by rw [Nat.card_eq_fintype_card, hd]
  -- `E` is a vector space over `S`
  have dim : p ^ n = (p ^ (d : ℕ)) ^ Module.finrank S E := by
    rw [← hE, ← hS]; exact Module.natCard_eq_pow_finrank
  have dn : (d : ℕ) ∣ n := by
    rw [← pow_mul] at dim
    exact ⟨_, Nat.pow_right_injective hp.two_le dim⟩
  have sub : (S : Set E) ⊆ solutions E p d := by
    intro x hx
    have h : (⟨x, hx⟩ : S) ^ p ^ (d : ℕ) = ⟨x, hx⟩ := by rw [← hd, FiniteField.pow_card]
    exact congrArg Subtype.val h
  refine ⟨d, d.pos, dn, hS, Set.eq_of_subset_of_ncard_le sub ?_⟩
  obtain ⟨T, hT, cT⟩ := step2 hp hE d.pos dn
  have cS : (S : Set E).ncard = p ^ (d : ℕ) := hS
  have cT' : (T : Set E).ncard = p ^ (d : ℕ) := cT
  rw [cS, ← hT, cT']

/-- A subfield with `p^d` elements is `E_d`. -/
lemma eq_solutions (hp : p.Prime) (hE : Nat.card E = p ^ n) {S : Subfield E} {d : ℕ}
    (hS : Nat.card S = p ^ d) : 1 ≤ d ∧ d ∣ n ∧ (S : Set E) = solutions E p d := by
  obtain ⟨e, he, en, cS, eq⟩ := step1 hp hE S
  obtain rfl : d = e := Nat.pow_right_injective hp.two_le (hS.symm.trans cS)
  exact ⟨he, en, eq⟩

/-- Step 3. `S` lies in `T` exactly if `a` divides `b`. -/
lemma step3 (hp : p.Prime) (hE : Nat.card E = p ^ n) {S T : Subfield E} {a b : ℕ}
    (hS : Nat.card S = p ^ a) (hT : Nat.card T = p ^ b) : S ≤ T ↔ a ∣ b := by
  constructor
  · intro h
    -- apply Step 1 to the subfield `S` of `T`
    have c : Nat.card (S.comap T.subtype) = p ^ a := by
      rw [← hS]
      exact Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, h x.2⟩, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    exact (eq_solutions hp hT c).2.1
  · intro h x hx
    have eS := (eq_solutions hp hE hS).2.2
    have eT := (eq_solutions hp hE hT).2.2
    have hx' : x ∈ solutions E p a := eS ▸ hx
    have : x ∈ solutions E p b := OrbitPolynomial.return_dvd (q := p) hx' h
    rwa [← eT] at this

/-- `fld.finite.divisors.proof-without-closure`. The field `E` has `p^n` elements, `p` is prime and
`n ≥ 1`. The first part is the additional information of this proof: a subfield is the solution set of
one equation. -/
theorem divisors (hp : p.Prime) (_hn : 1 ≤ n) (hE : Nat.card E = p ^ n) :
    (∀ S : Subfield E, ∃ d, 1 ≤ d ∧ d ∣ n ∧ Nat.card S = p ^ d ∧
      (S : Set E) = {x : E | x ^ p ^ d = x}) ∧
    Set.BijOn (fun S : Subfield E => Nat.card S) Set.univ {N | ∃ d, 1 ≤ d ∧ d ∣ n ∧ N = p ^ d} ∧
    (∀ a b : ℕ, p ^ a = p ^ b → a = b) ∧
    (∀ (S T : Subfield E) (a b : ℕ), 1 ≤ a → 1 ≤ b → Nat.card S = p ^ a → Nat.card T = p ^ b →
      (S ≤ T ↔ a ∣ b)) := by
  refine ⟨step1 hp hE, ⟨?_, ?_, ?_⟩, fun a b h => Nat.pow_right_injective hp.two_le h,
    fun S T a b _ _ hS hT => step3 hp hE hS hT⟩
  · intro S _
    obtain ⟨d, h1, h2, h3, -⟩ := step1 hp hE S
    exact ⟨d, h1, h2, h3⟩
  · intro S _ T _ h
    obtain ⟨d, -, -, h3, h4⟩ := step1 hp hE S
    have h' : Nat.card T = p ^ d := (show Nat.card S = Nat.card T from h).symm.trans h3
    exact SetLike.coe_injective (h4.trans (eq_solutions hp hE h').2.2.symm)
  · rintro _ ⟨d, h1, h2, rfl⟩
    obtain ⟨S, -, hS⟩ := step2 hp hE h1 h2
    exact ⟨S, trivial, hS⟩

end Arche.Lessons.Next.N3Finite.DivisorsInside
