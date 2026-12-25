import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Two rules without an integer, and one that is not a rule

Certificate for `x.mod.scalars.halving.solution`.  The residue `r_n` of a rule is its value at `1` in
`ℤ/n`, and by naturality `t_A(a) = r_n a` whenever `n a = 0`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.Halving

/-- A class of abelian groups. -/
abbrev Class : Type 1 := ∀ (A : Type) [AddCommGroup A], Prop

/-- To each group of the class a map from the group to itself is assigned. -/
abbrev Maps (P : Class) : Type 1 := ∀ (A : Type) [AddCommGroup A], P A → A → A

/-- A rule on the class: the maps respect all homomorphisms between groups of the class. -/
def IsRule {P : Class} (t : Maps P) : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (hA : P A) (hB : P B) (f : A →+ B) (a : A),
    f (t A hA a) = t B hB (f a)

/-- The rule is multiplication by one integer. -/
def FromInteger {P : Class} (t : Maps P) : Prop :=
  ∃ N : ℤ, ∀ (A : Type) [AddCommGroup A] (hA : P A) (a : A), t A hA a = N • a

/-- The finite abelian groups of odd order. -/
def OddOrder : Class := fun A _ => Finite A ∧ Odd (Nat.card A)

/-- The finite abelian groups. -/
def Fin : Class := fun A _ => Finite A

theorem zmod_odd {n : ℕ} (hn : Odd n) : OddOrder (ZMod n) :=
  have : NeZero n := ⟨hn.pos.ne'⟩
  ⟨inferInstance, by rwa [Nat.card_zmod]⟩

theorem zmod_fin {n : ℕ} (hn : 1 ≤ n) : Fin (ZMod n) :=
  have : NeZero n := ⟨by omega⟩
  inferInstanceAs (Finite (ZMod n))

/-! ### Step 1: halving -/

section half

variable {A : Type*} [AddCommGroup A]

/-- If `n a = 0` with `n` odd, then `h = (n+1)/2 · a` has `2h = (n+1)a = a`. -/
theorem two_half {n : ℕ} (hn : Odd n) {a : A} (ha : n • a = 0) : 2 • (((n + 1) / 2) • a) = a := by
  rw [← mul_smul, Nat.mul_div_cancel' (hn.add_odd odd_one).two_dvd, add_smul, ha, zero_add,
    one_smul]

/-- If `2h = 2h'`, then `h - h' = (n+1)(h - h') = (n+1)/2 · 2(h - h') = 0`. -/
theorem half_unique {n : ℕ} (hn : Odd n) (hA : ∀ a : A, n • a = 0) {h h' : A}
    (e : 2 • h = 2 • h') : h = h' := by
  rw [← sub_eq_zero]
  calc h - h' = 2 • (((n + 1) / 2) • (h - h')) := (two_half hn (hA _)).symm
    _ = ((n + 1) / 2) • (2 • (h - h')) := smul_comm _ _ _
    _ = 0 := by rw [smul_sub 2, e, sub_self, smul_zero]

end half

/-- In a finite abelian group of odd order each element has exactly one half. -/
theorem exists_half (A : Type) [AddCommGroup A] (hA : OddOrder A) (a : A) : ∃! h : A, 2 • h = a :=
  have := hA.1
  ⟨_, two_half hA.2 card_nsmul_eq_zero', fun _ e =>
    half_unique hA.2 (fun _ => card_nsmul_eq_zero') (e.trans
      (two_half hA.2 card_nsmul_eq_zero').symm)⟩

/-- The half of `a`. -/
noncomputable def half : Maps OddOrder := fun A _ hA a => (exists_half A hA a).choose

theorem half_iff (A : Type) [AddCommGroup A] (hA : OddOrder A) (a h : A) :
    2 • h = a ↔ h = half A hA a := by
  have := (exists_half A hA a).choose_spec
  exact ⟨this.2 h, fun e => e ▸ this.1⟩

/-- `2 f(h) = f(a)`, so `f(h)` is the half of `f(a)`. -/
theorem half_rule : IsRule half := by
  intro A B _ _ hA hB f a
  rw [← half_iff, ← map_nsmul, (half_iff A hA a _).2 rfl]

theorem half_residue {n : ℕ} (hn : Odd n) :
    half (ZMod n) (zmod_odd hn) 1 = (((n + 1) / 2 : ℕ) : ZMod n) := by
  symm
  rw [← half_iff, ← nsmul_one ((n + 1) / 2)]
  exact two_half hn (by rw [nsmul_one, ZMod.natCast_self])

/-- `2N ≡ 1` modulo every odd `n` would give `2N - 1 = 0`, but `2N - 1` is odd. -/
theorem half_no_integer : ¬ FromInteger half := by
  rintro ⟨N, h⟩
  have dvd : ∀ n : ℕ, Odd n → (n : ℤ) ∣ 2 * N - 1 := fun n hn => by
    have := (half_iff _ (zmod_odd hn) 1 _).2 (h (ZMod n) (zmod_odd hn) 1).symm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero, ← this, zsmul_one, nsmul_eq_mul, Nat.cast_ofNat]
  have zero := Int.eq_zero_of_abs_lt_dvd (dvd (2 * (2 * N - 1).natAbs + 1) ⟨_, rfl⟩) (by
    rw [Int.abs_eq_natAbs]; omega)
  omega

/-! ### Step 2: the odd part -/

section odd

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The order of `b` is a power of `2`. -/
def TwoPart (b : A) : Prop := ∃ k : ℕ, addOrderOf b = 2 ^ k

theorem twoPart_iff {b : A} : TwoPart b ↔ ∃ k : ℕ, 2 ^ k • b = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk ▸ addOrderOf_nsmul_eq_zero b⟩
  · rintro ⟨k, hk⟩
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (addOrderOf_dvd_of_nsmul_eq_zero hk)
    exact ⟨j, hj⟩

theorem oddOrder_iff {c : A} : Odd (addOrderOf c) ↔ ∃ m : ℕ, Odd m ∧ m • c = 0 := by
  constructor
  · exact fun h => ⟨_, h, addOrderOf_nsmul_eq_zero c⟩
  · rintro ⟨m, hm, hc⟩
    exact hm.of_dvd_nat (addOrderOf_dvd_of_nsmul_eq_zero hc)

/-- A homomorphism sends an element whose order is a power of `2` to one of this kind. -/
theorem TwoPart.map (f : A →+ B) {b : A} (h : TwoPart b) : TwoPart (f b) := by
  obtain ⟨k, hk⟩ := twoPart_iff.1 h
  exact twoPart_iff.2 ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- A homomorphism sends an element of odd order to one of odd order. -/
theorem odd_map (f : A →+ B) {c : A} (h : Odd (addOrderOf c)) : Odd (addOrderOf (f c)) := by
  obtain ⟨m, hm, hc⟩ := oddOrder_iff.1 h
  exact oddOrder_iff.2 ⟨m, hm, by rw [← map_nsmul, hc, map_zero]⟩

/-- An element killed by a power of `2` and by an odd number is `0`. -/
theorem zero_of_both {x : A} {k m : ℕ} (hm : Odd m) (h1 : 2 ^ k • x = 0) (h2 : m • x = 0) :
    x = 0 := by
  have co : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.2 hm).pow_left k
  have := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2)
  rw [co.gcd_eq_one, Nat.dvd_one] at this
  exact AddMonoid.addOrderOf_eq_one_iff.1 this

/-- `a = b + c` with `b` of `2`-power order and `c` of odd order. -/
def Splits (a b c : A) : Prop := a = b + c ∧ TwoPart b ∧ Odd (addOrderOf c)

theorem splits_unique {a b c b' c' : A} (h : Splits a b c) (h' : Splits a b' c') :
    b = b' ∧ c = c' := by
  obtain ⟨e, hb, hc⟩ := h
  obtain ⟨e', hb', hc'⟩ := h'
  obtain ⟨i, hi⟩ := twoPart_iff.1 hb
  obtain ⟨j, hj⟩ := twoPart_iff.1 hb'
  obtain ⟨m, hm, hmc⟩ := oddOrder_iff.1 hc
  obtain ⟨l, hl, hlc⟩ := oddOrder_iff.1 hc'
  have d : c' - c = b - b' := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm c' b', ← e', e]
  have z : b - b' = 0 := by
    refine zero_of_both (k := i + j) (hm.mul hl) ?_ ?_
    · rw [smul_sub, pow_add, mul_smul, mul_smul, hj, smul_comm, hi, smul_zero, smul_zero, sub_zero]
    · rw [← d, smul_sub, mul_smul, mul_smul, hlc, smul_comm, hmc, smul_zero, smul_zero, sub_zero]
  exact ⟨sub_eq_zero.1 z, (sub_eq_zero.1 (d.trans z)).symm⟩

/-- The decomposition exists in a finite group (the problem takes this as known). -/
theorem splits_exists [Finite A] (a : A) : ∃ b c : A, Splits a b c := by
  obtain ⟨k, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := A)).ne'
  have kill : (2 ^ k * m) • a = 0 := by rw [← e]; exact card_nsmul_eq_zero'
  have co : IsCoprime ((2 ^ k : ℕ) : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_left.2 hm).pow_left k)
  obtain ⟨u, v, huv⟩ := co
  refine ⟨v • m • a, u • 2 ^ k • a, ?_, twoPart_iff.2 ⟨k, ?_⟩, oddOrder_iff.2 ⟨m, hm, ?_⟩⟩
  · rw [← natCast_zsmul a m, ← natCast_zsmul a (2 ^ k), ← mul_smul, ← mul_smul, ← add_smul,
      add_comm, huv, one_smul]
  · rw [smul_comm, ← mul_smul (2 ^ k) m a, kill, smul_zero]
  · rw [smul_comm, ← mul_smul m (2 ^ k) a, mul_comm, kill, smul_zero]

end odd

/-- The odd part `c` of `a = b + c`. -/
noncomputable def oddPart : Maps Fin := fun A _ hA a =>
  have : Finite A := hA
  (splits_exists a).choose_spec.choose

theorem oddPart_iff (A : Type) [AddCommGroup A] (hA : Fin A) (a c : A) :
    (∃ b, Splits a b c) ↔ c = oddPart A hA a := by
  have : Finite A := hA
  have key : Splits a _ (oddPart A hA a) := (splits_exists a).choose_spec.choose_spec
  exact ⟨fun ⟨b, h⟩ => (splits_unique h key).2, fun e => ⟨_, e ▸ key⟩⟩

/-- `f(a) = f(b) + f(c)` is the decomposition of `f(a)`. -/
theorem oddPart_rule : IsRule oddPart := by
  intro A B _ _ hA hB f a
  obtain ⟨b, e, hb, hc⟩ := (oddPart_iff A hA a _).2 rfl
  rw [← oddPart_iff]
  exact ⟨f b, by rw [← map_add, ← e], hb.map f, odd_map f hc⟩

/-- In `ℤ/12` we have `1 = 9 + 4`, where `9` has the order `4` and `4` has the order `3`. -/
theorem orders : (1 : ZMod 12) = 9 + 4 ∧ addOrderOf (9 : ZMod 12) = 4 ∧
    addOrderOf (4 : ZMod 12) = 3 := by
  refine ⟨by decide, ?_, addOrderOf_eq_prime (hp := ⟨Nat.prime_three⟩) (by decide) (by decide)⟩
  exact addOrderOf_eq_prime_pow (p := 2) (n := 1) (hp := ⟨Nat.prime_two⟩) (by decide) (by decide)

theorem oddPart_twelve : oddPart (ZMod 12) (zmod_fin (by norm_num)) 1 = 4 := by
  symm
  rw [← oddPart_iff]
  exact ⟨9, orders.1, ⟨2, by rw [orders.2.1]; norm_num⟩, by rw [orders.2.2]; decide⟩

theorem oddPart_three : oddPart (ZMod 3) (zmod_fin (by norm_num)) 1 = 1 := by
  symm
  rw [← oddPart_iff]
  exact ⟨0, by decide, ⟨0, by simp⟩, oddOrder_iff.2 ⟨3, by decide, by decide⟩⟩

theorem oddPart_two_pow (k : ℕ) :
    oddPart (ZMod (2 ^ k)) (zmod_fin (Nat.one_le_two_pow)) 1 = 0 := by
  symm
  rw [← oddPart_iff]
  refine ⟨1, by rw [add_zero], twoPart_iff.2 ⟨k, ?_⟩, by simp⟩
  rw [nsmul_one, ZMod.natCast_self]

/-- `N ≡ 0` modulo every power of `2` gives `N = 0`; but `r₃ = 1`. -/
theorem oddPart_no_integer : ¬ FromInteger oddPart := by
  rintro ⟨N, h⟩
  have dvd : ∀ k : ℕ, ((2 ^ k : ℕ) : ℤ) ∣ N := fun k => by
    have := h (ZMod (2 ^ k)) (zmod_fin Nat.one_le_two_pow) 1
    rw [oddPart_two_pow, zsmul_one] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this.symm
  have zero : N = 0 := Int.eq_zero_of_abs_lt_dvd (dvd N.natAbs) (by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_two_pow_self (n := N.natAbs))
  have := h (ZMod 3) (zmod_fin (by norm_num)) 1
  rw [oddPart_three, zero, zero_smul] at this
  exact absurd this (by decide)

/-! ### The residue determines the rule -/

/-- By naturality along `ℤ/n → A`, `1 ↦ a`: if `n a = 0` and `t(1) = k` in `ℤ/n`, then
`t_A(a) = k a`. -/
theorem of_residue {P : Class} {t : Maps P} (ht : IsRule t) {n k : ℕ} (hn : P (ZMod n))
    (hk : t (ZMod n) hn 1 = (k : ZMod n)) (A : Type) [AddCommGroup A] (hA : P A) (a : A)
    (ha : n • a = 0) : t A hA a = k • a := by
  let f : ZMod n →+ A := ZMod.lift n ⟨(zmultiplesHom A) a, by simpa using ha⟩
  have f1 : f 1 = a := by
    have := ZMod.lift_coe n ⟨(zmultiplesHom A) a, by simpa using ha⟩ 1
    simpa using this
  have := ht (ZMod n) A hn hA f 1
  rw [f1, hk, ← nsmul_one k, map_nsmul, f1] at this
  exact this.symm

/-! ### Step 3: not a rule -/

open Classical in
/-- `s_A(a) = a` if `a` has odd order, and `0` otherwise. -/
noncomputable def third : Maps Fin := fun _ _ _ a => if Odd (addOrderOf a) then a else 0

/-- Take `f : ℤ/6 → ℤ/3` and `a = 1`. -/
theorem third_not_rule : ¬ IsRule third := by
  intro h
  let f : ZMod 6 →+ ZMod 3 := (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)).toAddMonoidHom
  have f1 : f 1 = 1 := map_one (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3))
  have key := h (ZMod 6) (ZMod 3) (zmod_fin (by norm_num)) (zmod_fin (by norm_num)) f 1
  have o6 : ¬ Odd (addOrderOf (1 : ZMod 6)) := by rw [ZMod.addOrderOf_one]; decide
  have o3 : Odd (addOrderOf (1 : ZMod 3)) := by rw [ZMod.addOrderOf_one]; decide
  rw [f1, third, third, ite_eq_right o6, ite_eq_left o3, map_zero] at key
  exact absurd key (by decide)

/-- **`x.mod.scalars.halving.solution`.**
(a) In a finite abelian group of odd order each element has exactly one half; halving is a rule on
these groups with the residue `(n+1)/2` modulo each odd `n`, and does not come from an integer.
(b) In a finite abelian group each `a` is in exactly one way `b + c` with `b` of `2`-power order and
`c` of odd order; `a ↦ c` is a rule with `r₁₂ = 4` and does not come from an integer.
(c) The third recipe is not a rule. -/
theorem halving :
    ((∀ (A : Type) [AddCommGroup A], OddOrder A → ∀ a : A, ∃! h : A, 2 • h = a) ∧
      ∃ t : Maps OddOrder,
        (∀ (A : Type) [AddCommGroup A] (hA : OddOrder A) (a h : A), 2 • h = a ↔ h = t A hA a) ∧
        IsRule t ∧
        (∀ (n : ℕ) (hn : Odd n), t (ZMod n) (zmod_odd hn) 1 = (((n + 1) / 2 : ℕ) : ZMod n)) ∧
        (∀ n : ℕ, Odd n → ∀ (A : Type) [AddCommGroup A] (hA : OddOrder A) (a : A), n • a = 0 →
          t A hA a = ((n + 1) / 2) • a) ∧
        ¬ FromInteger t) ∧
    ((∀ (A : Type) [AddCommGroup A], Fin A → ∀ a : A, ∃! x : A × A, Splits a x.1 x.2) ∧
      ∃ t : Maps Fin,
        (∀ (A : Type) [AddCommGroup A] (hA : Fin A) (a c : A),
          (∃ b, Splits a b c) ↔ c = t A hA a) ∧
        IsRule t ∧
        t (ZMod 12) (zmod_fin (by norm_num)) 1 = 4 ∧
        (∀ (A : Type) [AddCommGroup A] (hA : Fin A) (a : A), 12 • a = 0 → t A hA a = 4 • a) ∧
        ¬ FromInteger t) ∧
    ¬ IsRule third := by
  refine ⟨⟨exists_half, half, half_iff, half_rule, fun n hn => half_residue hn, ?_,
    half_no_integer⟩, ⟨?_, oddPart, oddPart_iff, oddPart_rule, oddPart_twelve, ?_,
    oddPart_no_integer⟩, third_not_rule⟩
  · intro n hn A _ hA a ha
    exact of_residue half_rule (zmod_odd hn) (half_residue hn) A hA a ha
  · intro A _ hA a
    have : Finite A := hA
    obtain ⟨b, c, h⟩ := splits_exists a
    exact ⟨(b, c), h, fun y hy => Prod.ext (splits_unique hy h).1 (splits_unique hy h).2⟩
  · intro A _ hA a ha
    exact of_residue oddPart_rule (zmod_fin (by norm_num)) (by rw [oddPart_twelve]; rfl) A hA a ha

end Arche.Lessons.Next.N9Scalars.Halving
