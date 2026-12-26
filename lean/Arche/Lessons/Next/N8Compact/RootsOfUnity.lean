import Arche.Lessons.Next.N8Compact.PrimesVote
import Mathlib.RingTheory.IntegralDomain

/-! Elements of finite order in ultraproducts of the fields with a prime number of elements. -/

namespace Arche.Lessons.Next.N8Compact.RootsOfUnity

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field PrimesVote

/-- Step 1. If for each `n ≥ 1` infinitely many prime numbers have the remainder `r` modulo `n`,
there is an ultrafilter without finite sets that contains all the sets `P_n` of these primes. -/
theorem all_remainders (r : ℤ)
    (h : ∀ n : ℕ, 1 ≤ n → {p : ℕ | p.Prime ∧ (p : ℤ) ≡ r [ZMOD n]}.Infinite) :
    ∃ U : Ultrafilter Nat.Primes, Free U ∧
      ∀ n : ℕ, 1 ≤ n → {p : Nat.Primes | ((p : ℕ) : ℤ) ≡ r [ZMOD n]} ∈ U := by
  classical
  let P (n : ℕ) : Set Nat.Primes := {p | ((p : ℕ) : ℤ) ≡ r [ZMOD n]}
  obtain ⟨U, hU, hP⟩ := exists_free {A | ∃ n, 1 ≤ n ∧ A = P n} (by
    intro T hT
    have hT' : ∀ A ∈ T, ∃ n, 1 ≤ n ∧ A = P n := fun A hA => hT hA
    choose! n hn hA using hT'
    -- the product of the numbers that occur
    have hm : 1 ≤ ∏ A ∈ T, n A := Finset.one_le_prod fun A hA => hn A hA
    refine (infinite_voters (h _ hm)).mono fun p hp A hAT => ?_
    rw [hA A hAT]
    exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem n hAT)) hp)
  exact ⟨U, hU, fun n hn => hP _ ⟨n, hn, rfl⟩⟩

/-- The power `x ^ n` as a term. -/
def power {α : Type} (x : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => power x n * x

/-- "There is an element `x` with `x ^ n = 1` and `x ^ k ≠ 1` for `1 ≤ k < n`." -/
noncomputable def hasOrder (n : ℕ) : Language.ring.Sentence :=
  Formula.iExs Unit (Term.equal (power (.var (.inr ())) n) 1 ⊓
    Formula.iInf fun k : Set.Ico 1 n => (Term.equal (power (.var (.inr ())) k) 1).not)

/-- "If `x ^ n = 1`, then `x ^ 2 = 1`, for all `x`." -/
noncomputable def onlyTwo (n : ℕ) : Language.ring.Sentence :=
  Formula.iAlls Unit ((Term.equal (power (.var (.inr ())) n) 1).imp
    (Term.equal (power (.var (.inr ())) 2) 1))

section
variable {K : Type} [Field K] [CompatibleRing K]

theorem realize_power {α : Type} (v : α → K) (t : Language.ring.Term α) (n : ℕ) :
    (power t n).realize v = t.realize v ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, realize_mul, ih, pow_succ]

theorem realize_hasOrder (n : ℕ) :
    K ⊨ hasOrder n ↔ ∃ x : K, x ^ n = 1 ∧ ∀ k, 1 ≤ k → k < n → x ^ k ≠ 1 := by
  rw [Sentence.Realize, hasOrder, Formula.realize_iExs]
  constructor
  · rintro ⟨x, h⟩
    refine ⟨x (), ?_⟩
    simpa [Formula.realize_iInf, realize_power] using h
  · rintro ⟨x, h⟩
    refine ⟨fun _ => x, ?_⟩
    simpa [Formula.realize_iInf, realize_power] using h

theorem realize_onlyTwo (n : ℕ) :
    K ⊨ onlyTwo n ↔ ∀ x : K, x ^ n = 1 → x ^ 2 = 1 := by
  rw [Sentence.Realize, onlyTwo, Formula.realize_iAlls]
  constructor
  · intro h x
    simpa [Formula.realize_imp, realize_power] using h fun _ => x
  · intro h x
    simpa [Formula.realize_imp, realize_power] using h (x ())
end

/-- Step 2: if `p` has the remainder `1` modulo `n`, the group of `𝔽_p` has an element of order
`n`, since it is cyclic of order `p - 1`. -/
theorem order_in_Fp {n : ℕ} (p : Nat.Primes)
    (hp : ((p : ℕ) : ℤ) ≡ 1 [ZMOD n]) : Fp p ⊨ hasOrder n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hd : n ∣ (p : ℕ) - 1 := by
    have := (Int.modEq_iff_dvd.mp hp.symm)
    have e : (((p : ℕ) - 1 : ℕ) : ℤ) = (p : ℕ) - 1 := by
      have := p.2.one_le
      push_cast [this]; ring
    exact Int.natCast_dvd_natCast.mp (e ▸ this)
  obtain ⟨m, hm⟩ := hd
  have hpos : 0 < (p : ℕ) - 1 := by have := p.2.two_le; omega
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have ho : orderOf (g ^ m) = n := by
    rw [orderOf_pow_of_dvd hm0 (by rw [hg, hm]; exact dvd_mul_left m n), hg, hm]
    exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)
  refine (realize_hasOrder n).mpr ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_, fun k h1 hk h => ?_⟩
  · have := pow_orderOf_eq_one (g ^ m)
    rw [ho] at this
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  · have h' : (g ^ m) ^ k = 1 := Units.ext (by simpa using h)
    have := Nat.le_of_dvd h1 (orderOf_dvd_of_pow_eq_one h')
    omega

/-- Step 3: if `p` has the remainder `-1` modulo `n`, then `x ^ n = 1` gives `x ^ 2 = 1` in
`𝔽_p`, since the order of `x` divides `n`, `p - 1` and `p + 1`. -/
theorem two_in_Fp {n : ℕ} (hn : 1 ≤ n) (p : Nat.Primes)
    (hp : ((p : ℕ) : ℤ) ≡ -1 [ZMOD n]) : Fp p ⊨ onlyTwo n := by
  refine (realize_onlyTwo n).mpr fun x hx => ?_
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hx
    exact zero_ne_one hx
  have h1 : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hx
  have h2 : orderOf x ∣ (p : ℕ) - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have h3 : (n : ℤ) ∣ (p : ℕ) + 1 := by
    have := Int.modEq_iff_dvd.mp hp.symm
    simpa using this
  have h3' : orderOf x ∣ (p : ℕ) + 1 := h1.trans (by exact_mod_cast h3)
  have h4 : orderOf x ∣ 2 := by
    have := (Nat.dvd_sub h3' h2)
    have e : (p : ℕ) + 1 - ((p : ℕ) - 1) = 2 := by have := p.2.one_le; omega
    rwa [e] at this
  exact orderOf_dvd_iff_pow_eq_one.mp h4

/-- `x.logic.compact.roots-of-unity.solution`. (a) There is an ultrafilter without finite sets such
that the multiplicative group of the ultraproduct `F` has elements of each order `n ≥ 1`. (b) There
is one such that `1` and `-1` are the only elements of finite order in this group. -/
theorem roots_of_unity :
    (∃ U : Ultrafilter Nat.Primes, Free U ∧
      ∀ n : ℕ, 1 ≤ n → ∃ x : (F U)ˣ, orderOf x = n) ∧
    (∃ U : Ultrafilter Nat.Primes, Free U ∧
      ∀ x : (F U)ˣ, IsOfFinOrder x ↔ x = 1 ∨ x = -1) := by
  constructor
  · obtain ⟨U, hU, hP⟩ := all_remainders 1 fun n hn => by
      refine (Nat.infinite_setOfPred_prime_modEq_one (k := n) (by omega)).mono fun p hp => ?_
      exact ⟨hp.1, by exact_mod_cast Int.natCast_modEq_iff.mpr hp.2⟩
    refine ⟨U, hU, fun n hn => ?_⟩
    have ht : F U ⊨ hasOrder n :=
      (vote U _).mpr (Filter.mem_of_superset (hP n hn) fun p hp => order_in_Fp p hp)
    obtain ⟨x, hx, hk⟩ := (realize_hasOrder n).mp ht
    refine ⟨Units.ofPowEqOne x n hx (by omega), ?_⟩
    rw [orderOf_eq_iff (by omega)]
    refine ⟨Units.ext (by simp), fun m hm h0 h => hk m h0 hm ?_⟩
    simpa using congrArg Units.val h
  · obtain ⟨U, hU, hP⟩ := all_remainders (-1) fun n hn => by
      have hc : (n - 1).Coprime n := by
        rw [Nat.coprime_self_sub_left hn]; exact Nat.coprime_one_left n
      refine (Nat.infinite_setOfPred_prime_and_modEq (q := n) (a := n - 1) (by omega) hc).mono ?_
      intro p hp
      refine ⟨hp.1, ?_⟩
      have h1 : (p : ℤ) ≡ ((n - 1 : ℕ) : ℤ) [ZMOD n] := Int.natCast_modEq_iff.mpr hp.2
      refine h1.trans (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
      push_cast [hn]; ring
    refine ⟨U, hU, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      have ht : F U ⊨ onlyTwo n :=
        (vote U _).mpr (Filter.mem_of_superset (hP n hn) fun p hp => two_in_Fp hn p hp)
      have h2 := (realize_onlyTwo n).mp ht x (by simpa using congrArg Units.val hxn)
      rcases sq_eq_one_iff.mp h2 with h | h
      · exact .inl (Units.ext h)
      · exact .inr (Units.ext h)
    · rintro (rfl | rfl)
      · exact IsOfFinOrder.one
      · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, by simp⟩

end Arche.Lessons.Next.N8Compact.RootsOfUnity
