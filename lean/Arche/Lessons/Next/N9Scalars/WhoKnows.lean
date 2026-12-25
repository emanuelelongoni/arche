import Arche.Lessons.Next.N9Scalars.OneModule
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Lemmas

/-!
# Two groups that know the integers, and two that take more

Certificate for `x.mod.scalars.who-knows.solution`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.WhoKnows

/-- `Z(M)`: the additive maps that commute with every additive map `M → M`. -/
def Z (M : Type*) [AddCommGroup M] : Set (M →+ M) := {t | ∀ (f : M →+ M) (x : M), t (f x) = f (t x)}

/-- Multiplications by integers always belong to `Z(M)`. -/
theorem integer_mem {M : Type*} [AddCommGroup M] (t : M →+ M) (N : ℤ) (h : ∀ x, t x = N • x) :
    t ∈ Z M := fun f x => by rw [h, h, map_zsmul]

/-! ### Step 1 -/

section partA

variable {m n : ℕ}

theorem kills (h : m ∣ n) (x : ZMod m × ZMod n) : n • x = 0 := by
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff n m).2 h, zero_mul, Prod.fst_zero]
  · rw [Prod.smul_snd, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Prod.snd_zero]

/-- The group is a module over `ℤ/n`, and the projection to `ℤ/n` has the value `1` at `(0,1)`. -/
theorem part_a (hn : 1 ≤ n) (h : m ∣ n) (t : ZMod m × ZMod n →+ ZMod m × ZMod n)
    (ht : t ∈ Z (ZMod m × ZMod n)) : ∃! k : ℕ, k < n ∧ ∀ x, t x = k • x := by
  have : NeZero n := ⟨by omega⟩
  let _ : Module (ZMod n) (ZMod m × ZMod n) := AddCommGroup.zmodModule (kills h)
  obtain ⟨r, hr, uniq⟩ := OneModule.zmod_value (AddMonoidHom.snd (ZMod m) (ZMod n)) (0, 1) rfl t ht
  refine ⟨r.val, ⟨ZMod.val_lt r, fun x => ?_⟩, ?_⟩
  · rw [hr x, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val]
  · rintro k ⟨hk, e⟩
    rw [← uniq (k : ZMod n) fun x => by rw [e x, Nat.cast_smul_eq_nsmul], ZMod.val_cast_of_lt hk]

/-- Multiplication by `k`, as an element of `Z(M)`. -/
def mulBy (M : Type*) [AddCommGroup M] (k : ℕ) : Z M :=
  ⟨DistribSMul.toAddMonoidHom M k, integer_mem _ (k : ℤ) fun x => by rw [natCast_zsmul]; rfl⟩

/-- The multiplications by `0, 1, …, n - 1` are all of `Z(M)`, one for each number. -/
noncomputable def equivA (hn : 1 ≤ n) (h : m ∣ n) : Z (ZMod m × ZMod n) ≃ Fin n where
  toFun t := ⟨(part_a hn h t.1 t.2).choose, (part_a hn h t.1 t.2).choose_spec.1.1⟩
  invFun k := mulBy _ k
  left_inv t := by
    refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
    exact ((part_a hn h t.1 t.2).choose_spec.1.2 x).symm
  right_inv k := by
    refine Fin.ext ?_
    exact ((part_a hn h _ (mulBy (ZMod m × ZMod n) k).2).choose_spec.2 k ⟨k.2, fun x => rfl⟩).symm

end partA

/-! ### Step 3: the rational numbers whose denominators are powers of `2` -/

/-- The numbers `a / 2ᵏ`. -/
def D : Subring ℚ where
  carrier := {x | ∃ (a : ℤ) (k : ℕ), x = a / 2 ^ k}
  mul_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    exact ⟨a * b, k + l, by push_cast; rw [pow_add, div_mul_div_comm]⟩
  one_mem' := ⟨1, 0, by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    exact ⟨a * 2 ^ l + b * 2 ^ k, k + l, by push_cast; rw [pow_add]; field_simp⟩
  zero_mem' := ⟨0, 0, by norm_num⟩
  neg_mem' := by
    rintro _ ⟨a, k, rfl⟩
    exact ⟨-a, k, by push_cast; ring⟩

/-- They are the rational numbers whose denominators are powers of `2`. -/
theorem mem_D (x : ℚ) : x ∈ D ↔ ∃ k : ℕ, x.den = 2 ^ k := by
  constructor
  · rintro ⟨a, k, rfl⟩
    have h : (((a : ℚ) / ((2 ^ k : ℕ) : ℤ)).den : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by
      have := Rat.den_dvd a ((2 ^ k : ℕ) : ℤ)
      rwa [Rat.divInt_eq_div] at this
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Int.natCast_dvd_natCast.1 h)
    refine ⟨j, ?_⟩
    rw [← hj]
    push_cast
    rfl
  · rintro ⟨k, hk⟩
    refine ⟨x.num, k, ?_⟩
    conv_lhs => rw [← Rat.num_div_den x, hk]
    push_cast
    rfl

/-- For `x = a/2ᵏ` and `c = f(1)`: `2ᵏ f(x) = f(a) = a c`, so `f(x) = c x`. -/
theorem additive_D (f : D →+ D) (x : D) : f x = f 1 * x := by
  obtain ⟨x, a, k, hx⟩ := x
  set y : D := ⟨x, a, k, hx⟩
  have hy : (2 ^ k : ℕ) • y = a • (1 : D) := by
    refine Subtype.ext ?_
    push_cast [y, hx]
    simp
    field_simp
  have key : (2 ^ k : ℕ) • f y = a • f 1 := by rw [← map_nsmul, hy, map_zsmul]
  have pos : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hq : (2 : ℚ) ^ k * (f y : ℚ) = a * (f 1 : ℚ) := by
    have := congrArg Subtype.val key
    push_cast at this
    simpa [nsmul_eq_mul, zsmul_eq_mul] using this
  refine Subtype.ext ?_
  change (f y : ℚ) = (f 1 : ℚ) * x
  rw [hx]
  field_simp
  linarith

theorem half_mem : (1 / 2 : ℚ) ∈ D := ⟨1, 1, by norm_num⟩

/-- Halving is not multiplication by an integer. -/
theorem half_not_integer : ¬ ∃ N : ℤ, ∀ x : D, AddMonoidHom.mulLeft ⟨1 / 2, half_mem⟩ x = N • x := by
  rintro ⟨N, h⟩
  have h1 := congrArg Subtype.val (h 1)
  simp at h1
  have h2 : (1 : ℚ) = 2 * N := by linarith
  have h3 : (1 : ℤ) = 2 * N := by exact_mod_cast h2
  omega

/-! ### Step 4: the direct sum of all `ℤ/p` -/

/-- The direct sum of the groups `ℤ/p`, one for each prime number `p`. -/
abbrev S : Type := Π₀ p : Nat.Primes, ZMod p

/-- The summand `ℤ/p` is the set of all elements that `p` kills. -/
theorem summand (p : Nat.Primes) (x : S) :
    (p : ℕ) • x = 0 ↔ ∃ a : ZMod p, x = DFinsupp.single p a := by
  constructor
  · intro h
    refine ⟨x p, DFinsupp.ext fun q => ?_⟩
    by_cases e : q = p
    · subst e; rw [DFinsupp.single_eq_same]
    · rw [DFinsupp.single_eq_of_ne e]
      have : Fact (Nat.Prime q) := ⟨q.2⟩
      have hq : ((p : ℕ) : ZMod q) * x q = 0 := by
        have := DFunLike.congr_fun h q
        rwa [DFinsupp.smul_apply, nsmul_eq_mul] at this
      refine (mul_eq_zero.1 hq).resolve_left fun z => e (Subtype.ext ?_)
      exact (Nat.prime_dvd_prime_iff_eq q.2 p.2).1 ((ZMod.natCast_eq_zero_iff _ _).1 z)
  · rintro ⟨a, rfl⟩
    rw [← DFinsupp.single_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, DFinsupp.single_zero]

/-- The map that multiplies the summand `ℤ/p` by `r_p`. -/
def scale (r : ∀ p : Nat.Primes, ZMod p) : S →+ S :=
  DFinsupp.mapRange.addMonoidHom fun p => AddMonoidHom.mulLeft (r p)

theorem scale_apply (r : ∀ p : Nat.Primes, ZMod p) (x : S) (p : Nat.Primes) :
    scale r x p = r p * x p := rfl

/-- Every additive map sends each summand to itself and multiplies it by a residue. -/
theorem additive_S (f : S →+ S) : ∃ r : ∀ p : Nat.Primes, ZMod p, f = scale r := by
  have key : ∀ p : Nat.Primes, ∃ r : ZMod p,
      f (DFinsupp.single p (1 : ZMod p)) = DFinsupp.single p r :=
    fun p => (summand p _).1 (by rw [← map_nsmul, (summand p _).2 ⟨1, rfl⟩, map_zero])
  choose r hr using key
  refine ⟨r, DFinsupp.addHom_ext fun p a => ?_⟩
  have ha : (DFinsupp.single p a : S) = (a.cast : ℤ) • (DFinsupp.single p (1 : ZMod p) : S) := by
    rw [← DFinsupp.single_smul, zsmul_one, ZMod.intCast_zmod_cast]
  have hs : scale r (DFinsupp.single p (1 : ZMod p)) = DFinsupp.single p (r p) := by
    rw [scale, DFinsupp.mapRange.addMonoidHom_apply, DFinsupp.mapRange_single]
    simp
  rw [ha, map_zsmul, map_zsmul, hr, hs]

theorem scale_mem (r : ∀ p : Nat.Primes, ZMod p) : scale r ∈ Z S := by
  intro f x
  obtain ⟨s, rfl⟩ := additive_S f
  exact DFinsupp.ext fun p => mul_left_comm _ _ _

/-- The prime number `2`. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- `r₂ = 0` and `r_p = 1` for `p ≠ 2`. -/
def zeroOne (p : Nat.Primes) : ZMod p := if p = two then 0 else 1

/-- `N - 1` would be divisible by all odd prime numbers, so `N = 1`; but `1` is not `0` on `ℤ/2`. -/
theorem zeroOne_not_integer : ¬ ∃ N : ℤ, ∀ x : S, scale zeroOne x = N • x := by
  rintro ⟨N, h⟩
  have at_one : ∀ p : Nat.Primes, zeroOne p = (N : ZMod p) := fun p => by
    have := DFunLike.congr_fun (h (DFinsupp.single p (1 : ZMod p))) p
    rw [scale_apply, DFinsupp.smul_apply, DFinsupp.single_eq_same, mul_one, zsmul_one] at this
    exact this
  have dvd : ∀ p : Nat.Primes, p ≠ two → ((p : ℕ) : ℤ) ∣ N - 1 := fun p hp => by
    have := at_one p
    rw [zeroOne, ite_eq_right hp] at this
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← this, sub_self]
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes ((N - 1).natAbs + 3)
  have ne : (⟨p, prime⟩ : Nat.Primes) ≠ two := fun e => by
    have : p = 2 := congrArg Subtype.val e
    omega
  have hd : (p : ℤ) ∣ N - 1 := dvd ⟨p, prime⟩ ne
  have zero := Int.eq_zero_of_abs_lt_dvd hd (by rw [Int.abs_eq_natAbs]; omega)
  have h2 := at_one two
  rw [zeroOne, ite_eq_left rfl, show N = 1 by omega, Int.cast_one] at h2
  exact absurd h2 (by decide : (0 : ZMod 2) ≠ 1)

/-- **`x.mod.scalars.who-knows.solution`.**  Multiplications by integers belong to `Z(M)`.
(a) For `M = ℤ/m ⊕ ℤ/n` with `m ∣ n` they are all of `Z(M)`, each is multiplication by exactly one of
`0, …, n - 1`, and `Z(M)` has `n` elements.  (b) For `M = ℤ ⊕ ℤ/2` they are all of `Z(M)`.
(c) For the rational numbers whose denominators are powers of `2`, `Z(M)` consists of the
multiplications by elements of `M`, as does the set of all additive maps, and halving is not
multiplication by an integer.  (d) For the direct sum of all `ℤ/p`, `Z(M)` consists of the maps that
multiply each `ℤ/p` by a residue `r_p`, for arbitrary residues, as does the set of all additive maps;
the family `r₂ = 0`, `r_p = 1` for `p ≠ 2` does not come from an integer. -/
theorem who_knows :
    (∀ (M : Type) [AddCommGroup M] (t : M →+ M) (N : ℤ), (∀ x, t x = N • x) → t ∈ Z M) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ∣ n →
      (∀ t ∈ Z (ZMod m × ZMod n), ∃! k : ℕ, k < n ∧ ∀ x, t x = k • x) ∧
      Nat.card (Z (ZMod m × ZMod n)) = n) ∧
    (∀ t : ℤ × ZMod 2 →+ ℤ × ZMod 2, t ∈ Z (ℤ × ZMod 2) ↔ ∃ N : ℤ, ∀ x, t x = N • x) ∧
    ((∀ x : ℚ, x ∈ D ↔ ∃ k : ℕ, x.den = 2 ^ k) ∧
      (∀ t : D →+ D, t ∈ Z D ↔ ∃ c : D, ∀ x, t x = c * x) ∧
      (∀ f : D →+ D, ∃ c : D, ∀ x, f x = c * x) ∧
      ∃ t ∈ Z D, (∀ x : D, (t x : ℚ) = x / 2) ∧ ¬ ∃ N : ℤ, ∀ x, t x = N • x) ∧
    ((∀ t : S →+ S, t ∈ Z S ↔ ∃ r : ∀ p : Nat.Primes, ZMod p, ∀ x p, t x p = r p * x p) ∧
      (∀ r : ∀ p : Nat.Primes, ZMod p, ∃ t ∈ Z S, ∀ x p, t x p = r p * x p) ∧
      (∀ f : S →+ S, ∃ r : ∀ p : Nat.Primes, ZMod p, ∀ x p, f x p = r p * x p) ∧
      ∃ t ∈ Z S, (∀ x p, t x p = if p = two then 0 else x p) ∧ ¬ ∃ N : ℤ, ∀ x, t x = N • x) := by
  have memD : ∀ t : D →+ D, t ∈ Z D := fun t f x => by
    rw [additive_D t (f x), additive_D f x, additive_D f (t x), additive_D t x]; ring
  have memS : ∀ t : S →+ S, t ∈ Z S := fun t => by
    obtain ⟨r, rfl⟩ := additive_S t; exact scale_mem r
  have formS : ∀ f : S →+ S, ∃ r : ∀ p : Nat.Primes, ZMod p, ∀ x p, f x p = r p * x p := fun f => by
    obtain ⟨r, rfl⟩ := additive_S f; exact ⟨r, scale_apply r⟩
  refine ⟨fun M _ => integer_mem, fun m n _ hn h => ⟨part_a hn h, ?_⟩, fun t => ⟨fun ht => ?_, ?_⟩,
    ⟨mem_D, fun t => ⟨fun _ => ⟨_, additive_D t⟩, fun _ => memD t⟩, fun f => ⟨_, additive_D f⟩,
      AddMonoidHom.mulLeft ⟨1 / 2, half_mem⟩, memD _, fun x => ?_, half_not_integer⟩,
    ⟨fun t => ⟨fun _ => formS t, fun _ => memS t⟩, fun r => ⟨_, scale_mem r, scale_apply r⟩, formS,
      _, scale_mem zeroOne, fun x p => ?_, zeroOne_not_integer⟩⟩
  · rw [Nat.card_congr (equivA hn h), Nat.card_fin]
  · -- Step 2: the projection to `ℤ` has the value `1` at `(1,0)`
    exact (OneModule.int_value (AddMonoidHom.fst ℤ (ZMod 2)) (1, 0) rfl t ht).exists
  · rintro ⟨N, hN⟩
    exact integer_mem t N hN
  · simp; ring
  · rw [scale_apply, zeroOne]
    split_ifs <;> simp

end Arche.Lessons.Next.N9Scalars.WhoKnows
