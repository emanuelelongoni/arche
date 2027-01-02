import Arche.Lessons.FiniteEquations.Cubic

namespace Arche.Lessons.Astra.NtFiniteEquationsNumbers1.TwoIsACube

open Arche.Lessons.FiniteEquations
open Function

def Roots (p : ℕ) := {x : ZMod p // x ^ 3 = 2}

private lemma div_iff (p : ℕ) : (∃ x : ℤ, (p : ℤ) ∣ x ^ 3 - 2) ↔ Nonempty (Roots p) := by
  simp only [nonempty_subtype, Roots, ZMod.exists]
  simp_rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, sub_eq_zero]

variable (p : ℕ) [hp : Fact p.Prime]

private lemma card_at_three : Nat.card (Roots 3) = 1 := by
  have : Unique (Roots 3) := ⟨⟨⟨2, by decide⟩⟩, fun x ↦ Subtype.ext
    (by simpa only [ZMod.pow_card] using x.2)⟩
  exact Nat.card_unique

private lemma card_remainder_two (h : p % 3 = 2) : Nat.card (Roots p) = 1 := by
  have inj : Function.Injective fun x : ZMod p => x ^ 3 := by
    obtain ⟨m, hm⟩ : ∃ m, 3 * m + 1 = 2 * p := ⟨(2 * p - 1) / 3, by omega⟩
    have back (x : ZMod p) (hx : x ≠ 0) : (x ^ 3) ^ m = x := by
      apply mul_right_cancel₀ hx
      rw [← pow_mul, ← pow_succ, hm, mul_comm 2 p, pow_mul, ZMod.pow_card, sq]
    intro x y he
    change x ^ 3 = y ^ 3 at he
    by_cases hx : x = 0
    · rw [hx, zero_pow three_ne_zero] at he
      rw [hx, eq_comm, ← pow_eq_zero_iff three_ne_zero, ← he]
    · have hy : y ≠ 0 := fun hy => hx (by rwa [hy, zero_pow three_ne_zero, pow_eq_zero_iff three_ne_zero] at he)
      rw [← back x hx, he, back y hy]
  obtain ⟨x, hx⟩ := (Finite.injective_iff_bijective.mp inj).2 2
  have : Unique (Roots p) := ⟨⟨⟨x, hx⟩⟩, fun y ↦ Subtype.ext (inj (y.2.trans hx.symm))⟩
  exact Nat.card_unique

private lemma two_ne_zero (h : p % 3 = 1) : (2 : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
  have low := hp.out.two_le
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

private lemma card_remainder_one (h : p % 3 = 1) (r : Roots p) : Nat.card (Roots p) = 3 := by
  have nr : r.1 ≠ 0 := by
    intro hz
    exact two_ne_zero p h (by simpa [hz] using r.2.symm)
  let a := Units.mk0 r.1 nr
  let f : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 3
  let Fiber := f ⁻¹' ({f a} : Set (ZMod p)ˣ)
  let toFiber (x : Roots p) : Fiber := by
    have nx : x.1 ≠ 0 := by
      intro hz
      exact two_ne_zero p h (by simpa [hz] using x.2.symm)
    refine ⟨Units.mk0 x.1 nx, ?_⟩
    change f (Units.mk0 x.1 nx) ∈ ({f a} : Set (ZMod p)ˣ)
    exact Set.mem_singleton_iff.mpr (Units.ext (x.2.trans r.2.symm))
  let fromFiber (x : Fiber) : Roots p := by
    have hx : f x.1 = f a := Set.mem_singleton_iff.mp x.2
    exact ⟨↑x.1, (congrArg (fun u : (ZMod p)ˣ ↦ (u : ZMod p)) hx).trans r.2⟩
  let equiv : Roots p ≃ Fiber :=
    ⟨toFiber, fromFiber, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Units.ext rfl)⟩
  have key := Nat.card_congr (equiv.trans (f.fiberEquivKer a))
  have dc : 3 ∣ p - 1 := by omega
  rw [key, IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card,
    Nat.gcd_eq_right dc]

private lemma odd_count (h : p % 3 = 1) : Nonempty (Roots p) ↔ Cubic.N p % 2 = 1 := by
  classical
  let S := {z : ZMod p × ZMod p // z.1 ^ 3 + z.2 ^ 3 = 1}
  let swap (z : S) : S := ⟨z.1.swap, by simpa [add_comm] using z.2⟩
  have invol : swap^[2 ^ 1] = id := by
    funext x
    exact Subtype.ext rfl
  have par := Equiv.Perm.card_fixedPoints_modEq invol
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at par
  have e : swap.fixedPoints ≃ Roots p := by
    refine ⟨fun z ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
    · have hswap : swap z.1 = z.1 := z.2
      have hy : z.1.val.2 = z.1.val.1 := congrArg (fun z : S ↦ z.1.1) hswap
      have hz := z.1.property
      rw [hy, ← two_mul] at hz
      have u : z.1.val.1 ^ 3 = (2 : ZMod p)⁻¹ := by
        rw [← one_div]
        apply (eq_div_iff (two_ne_zero p h)).2
        simpa [mul_comm] using hz
      exact ⟨z.1.val.1⁻¹, by rw [inv_pow, u, inv_inv]⟩
    · have hh : (x.1⁻¹)^3 + (x.1⁻¹)^3 = 1 := by
        rw [← two_mul, inv_pow, x.2, mul_inv_cancel₀ (two_ne_zero p h)]
      exact ⟨⟨(x.1⁻¹, x.1⁻¹), hh⟩, Subtype.ext rfl⟩
    · intro z
      have hswap : swap z.1 = z.1 := z.2
      have hy : z.1.val.2 = z.1.val.1 := congrArg (fun z : S ↦ z.1.1) hswap
      exact Subtype.ext (Subtype.ext (Prod.ext (inv_inv _) ((inv_inv _).trans hy.symm)))
    · intro x
      exact Subtype.ext (inv_inv _)
  rw [Nat.card_congr e] at par
  change Cubic.N p % 2 = Nat.card (Roots p) % 2 at par
  constructor
  · intro nonempty
    obtain ⟨x⟩ := nonempty
    rw [par, card_remainder_one p h x]
  · intro hn
    by_contra ht
    have empty : IsEmpty (Roots p) := not_nonempty_iff.mp ht
    rw [Nat.card_eq_zero.mpr (.inl empty)] at par
    omega

private lemma form (h : p % 3 = 1) : Nonempty (Roots p) ↔ ∃ u v : ℤ, (p : ℤ) = u^2 + 27 * v^2 := by
  obtain ⟨A, B, rep, congruence, count⟩ := Cubic.exists_representation p h
  have odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have parity : Cubic.N p % 2 = 1 ↔ A % 2 = 0 := by omega
  rw [odd_count p h, parity]
  constructor
  · intro ae
    have aHalf : A = 2 * (A / 2) := by omega
    have aSq : A ^ 2 = 4 * (A / 2)^2 := by linear_combination (A + 2 * (A / 2)) * aHalf
    have bSq : B ^ 2 % 2 = 0 := by omega
    rw [pow_two, Int.mul_emod] at bSq
    have bHalf : B = 2 * (B / 2) := by
      by_contra notHalf
      have bOdd : B % 2 = 1 := by omega
      simp [bOdd] at bSq
    have bSq' : B ^ 2 = 4 * (B / 2)^2 := by linear_combination (B + 2 * (B / 2)) * bHalf
    refine ⟨A / 2, B / 2, ?_⟩
    omega
  · rintro ⟨u, v, huv⟩
    have hu : u % 3 ≠ 0 := by
      intro hu0
      have h2 : u ^ 2 % 3 = 0 := by rw [pow_two, Int.mul_emod, hu0]; decide
      omega
    have ex : ∃ C : ℤ, C ≡ 1 [ZMOD 3] ∧ C % 2 = 0 ∧ C ^ 2 = 4 * u ^ 2 := by
      by_cases h' : u % 3 = 1
      · exact ⟨-2 * u, by change (-2 * u) % 3 = 1; omega, by omega, by ring⟩
      · exact ⟨2 * u, by change (2 * u) % 3 = 1; omega, by omega, by ring⟩
    obtain ⟨C, hc, hce, hcSq⟩ := ex
    have rep' : 4 * (p : ℤ) = C^2 + 27 * (2 * v)^2 := by rw [hcSq]; linear_combination 4 * huv
    have eq := Cubic.determined p rep rep' congruence hc
    simpa [eq] using hce

/-- nt.finite-equations.two-is-a-cube.proof. Gauss's criterion and all the root counts. -/
theorem certificate :
    ((p ≡ 1 [MOD 3]) →
      ((∃ x : ℤ, (p : ℤ) ∣ x ^ 3 - 2) ↔ ∃ u v : ℤ, (p : ℤ) = u^2 + 27 * v^2) ∧
      (∀ x : ℤ, (p : ℤ) ∣ x ^ 3 - 2 → Nat.card (Roots p) = 3)) ∧
    (p = 3 ∨ p ≡ 2 [MOD 3] → Nat.card (Roots p) = 1) := by
  refine ⟨fun h ↦ ⟨(div_iff p).trans (form p h), ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨r⟩ := (div_iff p).mp ⟨x, hx⟩
    exact card_remainder_one p h r
  · rintro (rfl | h)
    · exact card_at_three
    · exact card_remainder_two p h

/-- The eight example primes in the statement, in their original order. -/
theorem examples :
    (∃ x : ℤ, (31 : ℤ) ∣ x ^ 3 - 2) ∧ (∃ x : ℤ, (43 : ℤ) ∣ x ^ 3 - 2) ∧
    (∃ x : ℤ, (109 : ℤ) ∣ x ^ 3 - 2) ∧ (∃ x : ℤ, (127 : ℤ) ∣ x ^ 3 - 2) ∧
    (¬ ∃ x : ℤ, (7 : ℤ) ∣ x ^ 3 - 2) ∧ (¬ ∃ x : ℤ, (13 : ℤ) ∣ x ^ 3 - 2) ∧
    (¬ ∃ x : ℤ, (19 : ℤ) ∣ x ^ 3 - 2) ∧ (¬ ∃ x : ℤ, (37 : ℤ) ∣ x ^ 3 - 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : Fact (Nat.Prime 31) := ⟨by decide⟩
    exact ((certificate 31).1 (by decide)).1.mpr ⟨2, 1, by norm_num⟩
  · have : Fact (Nat.Prime 43) := ⟨by decide⟩
    exact ((certificate 43).1 (by decide)).1.mpr ⟨4, 1, by norm_num⟩
  · have : Fact (Nat.Prime 109) := ⟨by decide⟩
    exact ((certificate 109).1 (by decide)).1.mpr ⟨1, 2, by norm_num⟩
  · have : Fact (Nat.Prime 127) := ⟨by decide⟩
    exact ((certificate 127).1 (by decide)).1.mpr ⟨10, 1, by norm_num⟩
  · apply mt (div_iff 7).mp
    rw [Roots, nonempty_subtype]
    change ¬ ∃ x : ZMod 7, x ^ 3 = 2
    decide
  · apply mt (div_iff 13).mp
    rw [Roots, nonempty_subtype]
    change ¬ ∃ x : ZMod 13, x ^ 3 = 2
    decide
  · apply mt (div_iff 19).mp
    rw [Roots, nonempty_subtype]
    change ¬ ∃ x : ZMod 19, x ^ 3 = 2
    decide
  · apply mt (div_iff 37).mp
    rw [Roots, nonempty_subtype]
    change ¬ ∃ x : ZMod 37, x ^ 3 = 2
    decide

end Arche.Lessons.Astra.NtFiniteEquationsNumbers1.TwoIsACube
