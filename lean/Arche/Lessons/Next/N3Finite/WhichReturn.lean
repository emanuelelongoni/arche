import Arche.Lessons.Next.N3Finite.DivisorsInside

/-! Solutions of power equations and generators in a field with `4096` elements. -/

noncomputable section
namespace Arche.Lessons.Next.N3Finite.WhichReturn

open DivisorsInside

variable {K : Type*} [Field K] [Finite K]

/-! ### Step 1 -/

/-- fld.power.returning with `q = 2` and `n = 12`. -/
lemma count (hK : Nat.card K = 2 ^ 12) {m : ℕ} (hm : 1 ≤ m) :
    {x : K | x ^ 2 ^ m = x}.ncard = 2 ^ m.gcd 12 := by
  have := char_eq Nat.prime_two hK
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨S, hS, c⟩ := (Returning.returning (F := ZMod 2) (Nat.card_zmod 2) hK hm).2.1
  rw [← hS]; exact c

/-! ### Subfields and divisors of twelve (fld.finite.divisors) -/

lemma le_iff (hK : Nat.card K = 2 ^ 12) {S T : Subfield K} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hS : Nat.card S = 2 ^ a) (hT : Nat.card T = 2 ^ b) : S ≤ T ↔ a ∣ b :=
  (divisors Nat.prime_two (by norm_num) hK).2.2.2 S T a b ha hb hS hT

lemma size (hK : Nat.card K = 2 ^ 12) (S : Subfield K) :
    ∃ d, 1 ≤ d ∧ d ∣ 12 ∧ Nat.card S = 2 ^ d := by
  obtain ⟨d, h1, h2, h3, -⟩ := (divisors Nat.prime_two (by norm_num) hK).1 S
  exact ⟨d, h1, h2, h3⟩

lemma existsUnique (hK : Nat.card K = 2 ^ 12) {d : ℕ} (h1 : 1 ≤ d) (h : d ∣ 12) :
    ∃! S : Subfield K, Nat.card S = 2 ^ d := by
  have b := (divisors Nat.prime_two (by norm_num) hK).2.1
  obtain ⟨S, -, hS⟩ := b.surjOn ⟨d, h1, h, rfl⟩
  exact ⟨S, hS, fun T hT => b.injOn trivial trivial
    ((show Nat.card T = 2 ^ d from hT).trans (show Nat.card S = 2 ^ d from hS).symm)⟩

/-- The size of a union, from the size of the intersection. -/
lemma union_card {S T : Subfield K} {a b c : ℕ} (hS : Nat.card S = a) (hT : Nat.card T = b)
    (hI : Nat.card (S ⊓ T : Subfield K) = c) : ((S : Set K) ∪ T).ncard + c = a + b := by
  have h := Set.ncard_union_add_ncard_inter (S : Set K) T
  rw [← hS, ← hT, ← hI]
  exact h

/-! ### Step 2 -/

lemma step2 (hK : Nat.card K = 2 ^ 12) {S T : Subfield K} (hS : Nat.card S = 2 ^ 2)
    (hT : Nat.card T = 2 ^ 3) :
    ((S : Set K) ∪ T).ncard = 10 ∧ Nat.card (S ⊔ T : Subfield K) = 64 := by
  constructor
  · -- the intersection belongs to the divisor `1`
    obtain ⟨d, h1, -, hd⟩ := size hK (S ⊓ T)
    have d2 := (le_iff hK h1 (by norm_num) hd hS).mp inf_le_left
    have d3 := (le_iff hK h1 (by norm_num) hd hT).mp inf_le_right
    have e : d = 1 := Nat.dvd_one.mp (by simpa using Nat.dvd_gcd d2 d3)
    subst e
    have := union_card hS hT hd
    omega
  · -- a subfield contains both exactly if `2` and `3` divide `d`, and the smallest such `d` is `6`
    obtain ⟨d, h1, -, hd⟩ := size hK (S ⊔ T)
    have d2 := (le_iff hK (by norm_num) h1 hS hd).mp le_sup_left
    have d3 := (le_iff hK (by norm_num) h1 hT hd).mp le_sup_right
    obtain ⟨U, hU, -⟩ := existsUnique hK (d := 6) (by norm_num) (by norm_num)
    have le : S ⊔ T ≤ U := sup_le ((le_iff hK (by norm_num) (by norm_num) hS hU).mpr (by norm_num))
      ((le_iff hK (by norm_num) (by norm_num) hT hU).mpr (by norm_num))
    have d6 := (le_iff hK h1 (by norm_num) hd hU).mp le
    have e : d = 6 := Nat.dvd_antisymm d6
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) d2 d3)
    rw [hd, e]; norm_num

/-! ### Step 3 -/

/-- Each divisor `d < 12` of `12` divides `4` or `6`. -/
lemma small_divisor {d : ℕ} (h : d ∣ 12) (h' : d ≠ 12) : d ∣ 4 ∨ d ∣ 6 := by
  have : d ≤ 12 := Nat.le_of_dvd (by norm_num) h
  interval_cases d <;> revert h h' <;> decide

lemma step3 (hK : Nat.card K = 2 ^ 12) :
    {x : K | ∀ S : Subfield K, x ∈ S → S = ⊤}.ncard = 4020 := by
  obtain ⟨A, hA, -⟩ := existsUnique hK (d := 4) (by norm_num) (by norm_num)
  obtain ⟨B, hB, -⟩ := existsUnique hK (d := 6) (by norm_num) (by norm_num)
  obtain ⟨C, hC, -⟩ := existsUnique hK (d := 2) (by norm_num) (by norm_num)
  have top : Nat.card (⊤ : Subfield K) = 2 ^ 12 := by
    rw [← hK]; exact Nat.card_congr Subfield.topEquiv.toEquiv
  -- the elements of smaller subfields are those of `A` and `B`
  have eq : {x : K | ∀ S : Subfield K, x ∈ S → S = ⊤} = ((A : Set K) ∪ B)ᶜ := by
    ext x
    constructor
    · rintro h (hx | hx)
      · have e := h A hx
        rw [e, top] at hA; norm_num at hA
      · have e := h B hx
        rw [e, top] at hB; norm_num at hB
    · intro h S hx
      obtain ⟨d, h1, h12, hd⟩ := size hK S
      by_cases e : d = 12
      · subst e
        exact top_le_iff.mp ((le_iff hK (by norm_num) h1 top hd).mpr dvd_rfl)
      · exfalso
        rcases small_divisor h12 e with l | l
        · exact h (Or.inl ((le_iff hK h1 (by norm_num) hd hA).mpr l hx))
        · exact h (Or.inr ((le_iff hK h1 (by norm_num) hd hB).mpr l hx))
  -- these two meet in the subfield with `2²` elements
  have meet : Nat.card (A ⊓ B : Subfield K) = 2 ^ 2 := by
    obtain ⟨d, h1, -, hd⟩ := size hK (A ⊓ B)
    have d4 := (le_iff hK h1 (by norm_num) hd hA).mp inf_le_left
    have d6 := (le_iff hK h1 (by norm_num) hd hB).mp inf_le_right
    have c : C ≤ A ⊓ B := le_inf ((le_iff hK (by norm_num) (by norm_num) hC hA).mpr (by norm_num))
      ((le_iff hK (by norm_num) (by norm_num) hC hB).mpr (by norm_num))
    have e : d = 2 := Nat.dvd_antisymm (by simpa using Nat.dvd_gcd d4 d6)
      ((le_iff hK (by norm_num) h1 hC hd).mp c)
    rw [hd, e]
  have u := union_card hA hB meet
  have t := Set.ncard_add_ncard_compl ((A : Set K) ∪ B)
  rw [hK] at t
  rw [eq]
  omega

/-- `x.fld.power.which-return.solution`, for every field `K` with `4096` elements. -/
theorem which_return (hK : Nat.card K = 4096) :
    -- (a)
    ({x : K | x ^ 32 = x}.ncard = 2 ∧ {x : K | x ^ 256 = x}.ncard = 16 ∧
      {x : K | x ^ 512 = x}.ncard = 8) ∧
    -- (b)
    ((∃! S : Subfield K, Nat.card S = 4) ∧ (∃! T : Subfield K, Nat.card T = 8) ∧
      ∀ S T : Subfield K, Nat.card S = 4 → Nat.card T = 8 →
        ((S : Set K) ∪ T).ncard = 10 ∧
        ∃ U : Subfield K, IsLeast {U : Subfield K | S ≤ U ∧ T ≤ U} U ∧ Nat.card U = 64) ∧
    -- (c)
    {x : K | ∀ S : Subfield K, x ∈ S → S = ⊤}.ncard = 4020 := by
  have hK' : Nat.card K = 2 ^ 12 := by rw [hK]; norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, fun S T hS hT => ?_⟩, step3 hK'⟩
  · simpa using count hK' (m := 5) (by norm_num)
  · simpa using count hK' (m := 8) (by norm_num)
  · simpa using count hK' (m := 9) (by norm_num)
  · simpa using existsUnique hK' (d := 2) (by norm_num) (by norm_num)
  · simpa using existsUnique hK' (d := 3) (by norm_num) (by norm_num)
  · obtain ⟨h1, h2⟩ := step2 hK' (S := S) (T := T) (by rw [hS]; norm_num) (by rw [hT]; norm_num)
    exact ⟨h1, S ⊔ T, ⟨⟨le_sup_left, le_sup_right⟩, fun U hU => sup_le hU.1 hU.2⟩, h2⟩

end Arche.Lessons.Next.N3Finite.WhichReturn
